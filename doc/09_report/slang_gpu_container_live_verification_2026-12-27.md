# `slang` GPU & Container Live Verification Report (`release/1.0.0`)

**Date:** 2026-12-27  
**Lane 1 (Unification & Rename PRs):** [`ormastes/slang#3`](https://github.com/ormastes/slang/pull/3), [`ormastes/simply#46`](https://github.com/ormastes/simply/pull/46), [`ormastes/simple#21488`](https://github.com/ormastes/simple/pull/21488)  
**Base commit for Lane 2:** `e06d535ef14` (`origin/release/1.0.0`)

---

## 1. Environment & Real Model Provenance

- **Host GPU:** NVIDIA Quadro P2000 (5120 MiB VRAM, Driver `580.196.07`, CUDA `13.0`, `/usr/lib/x86_64-linux-gnu/libcuda.so.1`, `/usr/local/cuda/lib64/libnvrtc.so.12.9.86`)
- **Podman:** `podman version 5.7.0` rootless (`crun`), local image `docker.io/library/busybox:1.36`
- **Simple Pure Container mechanism:** `linux-landlock+cgroup2`
- **Runtime:** `src/compiler_rust/target/release/simple` (`SIMPLE_LIB=src`, `SIMPLE_EXECUTION_MODE=interpret`)
- **Model:** `Xenova/llama2.c-stories15M` (HuggingFace `LlamaForCausalLM`, downloaded to `/tmp/slang_real_models/llama2c-stories15M/` and removed after verification):
  - `config.json`: `595` bytes, `sha256=20e21467e9774b66d793f802cfc777e5c3b0eb3e2989183f6771c4a06fd10402`
  - `tokenizer.json`: `1,842,767` bytes, `sha256=6d5e0f8575e3bba8e9dad476cf67b7f4b77c4a4b7b749331dc89c9b1c53b642b`
  - `model.safetensors`: `60,772,968` bytes, `sha256=b05d853da20dfc009d6d2905f1fc6281c7b5f1b83baa21e41e9383c9ea7098df`

---

## 2. Fixes Landed in Lane 2

1. **Cross-thread CUDA primary-context binding** (`src/lib/gc_async_mut/gpu/cuda/cuda_compute.spl`):
   - `engine_preload` opens CUDA on the main thread, while `SimpleHttpServer` runs each incoming connection on a spawned worker thread where the thread-local CUDA context starts `NULL`, causing `cuModuleLoadData failed rc=201` (`CUDA_ERROR_INVALID_CONTEXT`).
   - Retained `f_setctx` on `CudaDevice` and added `_cuda_ensure_ctx(dev)`, called at the entry of `cuda_buffer_alloc`, `cuda_buffer_free`, `cuda_buffer_upload_bytes`, `cuda_buffer_download_bytes`, `cuda_sync`, `cuda_kernel`, `cuda_launch`, and before teardown in `cuda_close`.
2. **Optional `/dev/*` device passthrough in Podman sessions** (`src/lib/nogc_sync_mut/container_session/podman_session_v1.spl` + `test/01_unit/lib/nogc_sync_mut/container_session/podman_session_v1_spec.spl`):
   - Added `devices: [text] = []` to `PodmanSessionSpecV1`.
   - Added `_podman_device_valid_v1(path)` enforcing `/dev/` prefix, non-empty subpath, no `..`, and no `--volume` separators.
   - Emits `--device <path>` flags in `podman_session_run_argv_v1`.

---

## 3. Live `llama2c-stories15M` Results Across Host GPU, Simple Pure Container, and Podman

| Runtime Environment | Mode / Isolation | Port | Startup | `GET /health` | `GET /v1/models` | `POST /v1/completions` (`"Once upon a time"`) | SSE Stream | `nvidia-smi` VRAM | Cleanup / Residue |
|---|---|---:|---:|---:|---:|---|---|---:|---|
| **Host GPU** | `SLANG_GPU=cuda` | `18731` | `14,056 ms` | `200` (`32 ms`) | `200` (`226 ms`) | `200` (`7,124 ms`, `max_tokens=20`): `", there was a little girl named Lily. She loved to play outside in the sunshine"` | `200` (`5,733 ms`, `data: [DONE]`) | `122 MiB` | Stopped cleanly |
| **Simple Pure Container** (`pure_runtime_v1`) | `identity="restricted"` (`linux-landlock+cgroup2`) + `SLANG_GPU=cuda` | `18732` | — | — | — | Failed closed honestly: `CUDA: cuInit failed rc=304` (Landlock restricts writes to `0700` owner-only dirs, blocking `O_RDWR` on `/dev/nvidia*`) | — | — | Confirms write confinement |
| **Simple Pure Container** (`pure_runtime_v1`) | `identity="inherit"` (`linux-landlock+cgroup2`, cgroup v2) + `SLANG_GPU=cuda` | `18734` | `16,564 ms` | `200` (`27 ms`) | `200` (`259 ms`) | `200` (`6,473 ms`, `max_tokens=16`): `", there was a little girl named Lily. She loved to play outside in"` | `200` (`5,761 ms`, `data: [DONE]`) | `122 MiB` | `status=exited`, `journal=destroyed`, `view_residue=0`, `attempt_residue=0` |
| **Podman-Backed Container** (`podman_session_v1`) | `busybox:1.36` + `/lib/ld-linux-x86-64.so.2` override + ro hostlib/hostusrlib/cuda + `--device /dev/nvidia*` | `18733` | `14,057 ms` | `200` (`32 ms`) | `200` (`245 ms`) | `200` (`6,531 ms`, `max_tokens=16`): `", there was a little girl named Lily. She loved to play outside in"` | `200` (`5,882 ms`, `data: [DONE]`) | `122 MiB` | `PODMAN_RESIDUE_COUNT=0` |

*Note on `identity="restricted"` + `SLANG_GPU=cpu` (port `18732`):* started cleanly (`PURE_CTR_MECHANISM linux-landlock+cgroup2`, `PURE_CTR_STARTED journal=running`), cancelled after GPU container proofs passed to avoid waiting on the slow seed-interpreter CPU forward pass (~0.023 tok/s for 15M params).

---

## 4. Spec Verdicts

- `test/03_system/lib/slang/feature/slang_pure_cuda_ops_spec.spl`: `outcome=OK declared>=11 executed=11 passed=11 failed=0 skipped=0 blocked=0 dropped=0`
- `test/01_unit/lib/nogc_sync_mut/container_session/podman_session_v1_spec.spl`: `outcome=OK declared>=20 executed=20 passed=20 failed=0 skipped=0 blocked=0 dropped=0`
- `test/01_unit/app/slang_server/slang_server_hardening_spec.spl`: `outcome=OK declared>=4 executed=4 passed=4 failed=0 skipped=0 blocked=0 dropped=0`
