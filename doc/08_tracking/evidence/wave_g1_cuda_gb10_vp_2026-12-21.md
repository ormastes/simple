# Wave G Lane G1 — Live NVIDIA GB10 CUDA + Supervised Builder Peak-RSS (2026-12-21)

- **Lane:** Wave G Lane G1 (`g1-cuda-gb10-vp`)
- **Branch:** `work/rel100-carbon-wave-g1-cuda-gb10-vp-20261221`
- **Base commit (`G_BASE`):** `c23de26135515b4a9963467718abc1f849deb40d`
- **Host:** `linux_aarch64` (NVIDIA GB10, PCI `0000000F:01:00.0`, Driver `580.173.02`, CUDA `13.0`, `GPU Recovery Action: None`)
- **Tip Rust Seed (`<tip-seed>`):** SHA-256 `a9bafa3a887e5b404833def296a388fc7d18c2f382d51c12838879195aca476c`
- **Cargo execution:** Phase 0 serial results recorded below; no `cargo` commands executed inside Lane G1.

## Host GPU & Memory Snapshot (Read-Only)

- `nvidia-smi -q`:
  - `Product Name: NVIDIA GB10`, `Product Architecture: Blackwell`, `Driver Version: 580.173.02`, `CUDA Version: 13.0`
  - `GPU Recovery Action: None` (healthy; NOT `GPU requires reset`)
  - `FB Memory Usage: N/A` (unified memory), `Xorg` (18 MiB) and `gnome-shell` (6 MiB) running
- Python `ctypes` probe of `libcuda.so.1`:
  - `cuInit(0) = 0`
  - `cuDeviceGetCount = 0 (count = 1)`
  - `cuDeviceGet(0) = 0 (dev = 0)`
  - `cuDeviceGetAttribute(75 = CC_MAJOR) = 0 (major = 12)`
  - `cuCtxCreate_v2 = 0`
  - `cuMemGetInfo_v2 = 0 (free=12.88GB, total=130.66GB)`
  - `cuMemAlloc_v2(32) = 0`
- Host memory at verification time:
  - `Mem: 121Gi total, 87Gi used, 12Gi free, 46Gi shared, 68Gi buff/cache, 33Gi available`
  - `Swap: 15Gi total, 15Gi used, 232Ki free`
  - `/dev/shm: 61G total, 57G used, 4.4G avail (93%)`

## Phase 0 Serial Cargo Test Result (at `G_BASE`)

| Crate / Target | Filter | Result | Time | RC |
|---|---|---|---|---|
| `simple-runtime` `--lib` | `cuda` | **9 passed; 9 failed** | `0.26s` | `101` |

- **Passing (9):** `ctx_destroy_refuses_failed_create_status`, `cuda_external_interop_struct_layouts`, `cuda_uuid_identity_is_stable_nonzero_and_distinct`, `test_cuda_error_display`, `probe_keeps_distinct_worker_for_retry_and_clears_token_only_on_cleanup`, `raw_cuda_mapping_owner_fails_closed`, `test_device_count`, `provider_probe_aliases_match_public_cuda_probes`, `test_invalid_ptx_is_rejected_when_cuda_is_available`.
- **Failing (9 — all returned `-2`):**
  - `test_raw_sffi_f64_slice_kernels_when_cuda_is_available` (`values allocation failed: -2`)
  - `test_raw_sffi_f64_minmax_kernels_when_cuda_is_available` (`device allocation failed: -2`)
  - `test_raw_sffi_f64_sum_kernel_when_cuda_is_available` (`device allocation failed: -2`)
  - `test_raw_sffi_f64_scalar_div_kernel_when_cuda_is_available` (`values allocation failed: -2`)
  - `test_raw_sffi_f64_sum_axis_kernels_when_cuda_is_available` (`values allocation failed: -2`)
  - `test_raw_sffi_invalid_ptx_is_rejected_when_cuda_is_available` (`expected invalid PTX/image/source error, got -2`)
  - `test_cuda_sffi_dlopen_dispatch_without_cuda_feature` (`expected major compute capability attr > 0, got -2`)
  - `test_raw_sffi_f64_binary_kernel_when_cuda_is_available` (`left device allocation failed: -2`)
  - `test_raw_sffi_can_load_and_launch_noop_kernel_when_cuda_is_available` (`expected CUDA context, got -2`)

## Root Cause of `-2` in `cuda_runtime.rs`

- In `src/compiler_rust/runtime/src/cuda_runtime.rs:3273`, **`-2` is `CUDA_ERROR_OUT_OF_MEMORY`** (negated `CUresult = 2`, `CudaError::OutOfMemory = 2`).
- Every failing `rt_cuda_*` call hits `cuCtxCreate_v2`:
  - `rt_cuda_device_get_attribute` (line 3086), `rt_cuda_mem_alloc` (line 2015), and `rt_cuda_module_load_data` (line 2717) call `ensure_default_context_current()` -> `get_or_create_default_context()` -> `cuCtxCreate_v2(&mut context, 0, handle)` (line 1347).
  - `rt_cuda_ctx_create` (line 1957) calls `cuCtxCreate_v2` directly.
- Thus the Phase 0 failures are **GB10 unified-memory `CUDA_ERROR_OUT_OF_MEMORY` (`-2`) during context creation**, NOT a `GPU requires reset` fault (`cuInit(0)=100`) as previously recorded on the Thor host.

## Disposition Summary

| Bug ID | Sev | Prior Status | Final Status | Disposition | Summary |
|---|---|---|---|---|---|
| `cuda_runtime_not_cuda_stubs_no_dlopen_2026_11_26` | P2 | `verification_pending` | **`verification_pending`** (refreshed) | held | Phase 0 `simple-runtime --lib cuda` 9/18 PASS, 9/18 FAIL with `-2` (`CUDA_ERROR_OUT_OF_MEMORY`); live `gpu_constraint_solver_cuda_live_spec.spl` 0/1 FAIL (`expected false to equal true`). |
| `simple_audio_cuda_q15_intermittent_device_failure_2026_11_26` | P2 | `verification_pending` | **`closed`** | `fixed` | `libsimple_audio_cuda.so` built cleanly via `CC=clang-23 scripts/build/build_simple_audio_cuda_sffi.shs` (out-of-tree temp dir); **10/10 consecutive live GB10 CUDA runs PASS** (`simple_audio_cuda_q15_env_spec.spl`, exact device readback parity) + `simple_audio_cuda_q15_packed_bounds_spec.spl` **3/3 PASS** (CU-015 satisfied). |
| `supervised_builder_unwired_and_no_peak_rss_2026-08-17` | P2 | `verification_pending` | **`verification_pending`** (refreshed) | held | Gap 1 remains unwired (`build_supervised()` has 0 callers in `src/`); `supervised_build_peak_rss_spec.spl` (`@tag:in-development`) fails 1/2 (`GNU Awk 5.2.1` shared-string allocation + Linux `wait4` inherited parent interpreter `hiwater_rss ~164748 KiB > 150 MiB`). |

---

## Detailed Verification Evidence

### 1. `cuda_runtime_not_cuda_stubs_no_dlopen_2026_11_26` (HELD `verification_pending`)

- **Phase 0 Cargo:** `cargo test -p simple-runtime --lib cuda` -> **9 passed; 9 failed** (`0.26s`, `RC=101`, empty `artifact_digest`). All 9 failures returned `-2` (`CUDA_ERROR_OUT_OF_MEMORY`).
- **Live specs on `<tip-seed>` (`SIMPLE_LIB=src SIMPLE_CUDA_TEST=1`):**
  - `test/01_unit/lib/gpu/cuda_io_sffi_extern_abi_spec.spl`: `outcome=OK executed=6 passed=6 failed=0` (`RC=0`)
  - `test/01_unit/lib/gpu/cuda_host_mapped/cuda_host_mapped_externs_spec.spl`: `outcome=OK executed=7 passed=7 failed=0` (`RC=0`)
  - `test/02_integration/gpu/cuda_host_mapped/cuda_resident_live_watchdog_gate_spec.spl`: `outcome=OK executed=3 passed=3 failed=0` (`RC=0`)
  - `test/02_integration/gpu/gpu_constraint_solver_cuda_live_spec.spl`: `outcome=ERROR executed=1 passed=0 failed=1` (`RC=1`, `expected false to equal true` on all 7 assertions)
- **Blocker added:** `blk_gb10_cuda_oom_and_solver_20261221` (historical `blk_thor_gpu_reset_20261219` preserved). Also corrected stale `.md` header status line (`FIXED (2026-12-09 GB10)` -> `VERIFICATION PENDING (P2)`).

### 2. `simple_audio_cuda_q15_intermittent_device_failure_2026_11_26` (CLOSED P2)

- **Classification:** `environment_specific` / `reviewed` (`runtime.abi_sffi`, `verification`).
- **Build:** `env SIMPLE_AUDIO_CUDA_OUT_DIR=<tmp-dir> CC=clang-23 sh scripts/build/build_simple_audio_cuda_sffi.shs` succeeded cleanly (all 13 SFFI symbols verified; temp dir removed afterward so repo stays clean).
- **Live specs on `<tip-seed>` (`SIMPLE_LIB=src SIMPLE_CUDA_TEST=1 LD_LIBRARY_PATH=<tmp-dir>`):**
  - `test/03_system/io_audio/simple_audio_cuda_q15_env_spec.spl`: **10/10 consecutive live runs PASS** (`runs convolution on CUDA and proves device readback parity`, `outcome=OK executed=1 passed=1 failed=0 skipped=0`, `RC=0` on every run 1–10; zero `env_skip`).
  - `test/01_unit/lib/gc_async_mut/engine/audio/simple_audio_cuda_q15_packed_bounds_spec.spl`: `outcome=OK executed=3 passed=3 failed=0 skipped=0` (`RC=0`).
- **CU-015:** Two distinct existing passing `_spec.spl` files (`simple_audio_cuda_q15_env_spec.spl` and `simple_audio_cuda_q15_packed_bounds_spec.spl`).
- **Historical `blk_thor_gpu_reset_20261219`:** preserved in `bug_blockers` as historical Thor-host record; live GB10 verification passes cleanly with `GPU Recovery Action: None`.

### 3. `supervised_builder_unwired_and_no_peak_rss_2026-08-17` (HELD `verification_pending`)

- **Front-end wiring check (Gap 1):** `grep -rn "build_supervised" src/compiler/80.driver/ src/app/` returns **0 callers** (only definition and comments inside `src/compiler/80.driver/driver_build/parallel.spl`).
- **Live specs on `<tip-seed>` (`SIMPLE_LIB=src`):**
  - `test/01_unit/lib/nogc_sync_mut/io/process_child_peak_rss_spec.spl`: `outcome=OK executed=2 passed=2 failed=0` (`RC=0`)
  - `test/01_unit/compiler/driver/supervised_build_outcome_class_guard_spec.spl`: `outcome=OK executed=5 passed=5 failed=0` (`RC=0`; logged `rss_kb=143400` on `b.spl`)
  - `test/01_unit/compiler/driver/supervised_build_survives_worker_death_spec.spl`: `outcome=OK executed=4 passed=4 failed=0` (`RC=0`; logged `rss_kb=164748` for all 4 non-timeout children, `rss_kb=0` for timeout-killed `slow.spl`)
  - `test/01_unit/compiler/driver/supervised_build_peak_rss_spec.spl` (`@tag:in-development`): `outcome=ERROR executed=2 passed=1 failed=1` (`RC=1`). Example 1 ("records a 200 MB unit in [180 MB, 400 MB) and a light unit below 150 MB") **FAIL** (`expected false to equal true`). Example 2 ("reports -1 for a path that was never recorded") **PASS**.
- **Peak-RSS diagnosis:**
  1. Host `awk` is `GNU Awk 5.2.1`. `supervised_build_peak_rss_spec.spl`'s `alloc_body` assigns `a[i] = s` using one shared `sprintf("%1000000s", "x")` string, which GNU Awk 5.2.1 shares across slots (standalone Python `os.wait4` measured `ru_maxrss_kib=10460` for BOTH `mb=1` and `mb=200`). In contrast, `process_child_peak_rss_spec.spl` builds distinct strings `sprintf("%1000000s", i)`.
  2. Under `build_supervised()` spawned from `<tip-seed>`, `child_peak_rss::reap` calls `wait4(2)` on a child forked from the ~160 MiB interpreter, so every non-timeout child reports `ru_maxrss ~= 164748 KiB` (~160.9 MiB > `150 MiB` upper bound for the light unit).
- **Disposition:** Held `verification_pending` — neither half (front-end wiring nor `supervised_build_peak_rss_spec.spl`) passes cleanly at `G_BASE`.
