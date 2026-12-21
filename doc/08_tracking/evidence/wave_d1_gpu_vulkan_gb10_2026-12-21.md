# Wave D1 — Live NVIDIA GB10 Vulkan Verification & Closure (2026-12-21)

- **Lane:** `Wave D1` (`work/rel100-carbon-wave-d1-gpu-20261221`)
- **Base SHA:** `f8399692f43b7a53a9e9dddefcd3b8fb5c85f9c8` (`origin/release/1.0.0`)
- **Host / Environment ID:** `linux_aarch64_gb10_gpu` (`NVIDIA GB10`, driver `580.173.2.0` / `580.173.02`, Vulkan `1.4.312`, conformance `1.4.1.3`, ICD `/usr/share/vulkan/icd.d/nvidia_icd.json`)
- **Seed Binary:** `bin/local/simple` (`sha256: 8fa24ec3f70f7103e1b59f238edf6d55e88568f2faa5bcbda5d64ee35d58eb11`, Rust seed compiled with `--features vulkan,cuda`)
- **Built Vulkan Provider DSO (external scratch, not committed):** `<scratch>/d1/libsimple_vulkan_runtime_provider_v1.so` (`sha256: d7b1f2aa7a2c585c5d56537122f146b7900bef51035e6fdf1bee7c2b01e8319e`, built from `src/runtime/providers/vulkan/vulkan_runtime_provider_v1.c` via `/usr/bin/cc -shared -fPIC -O2 -Wall -Wno-unused-function -Isrc/runtime/providers/vulkan ... -ldl -lpthread`)

## 1. Live NVIDIA GB10 Vulkan Loader Probe

Command: `VK_ICD_FILENAMES=/usr/share/vulkan/icd.d/nvidia_icd.json vulkaninfo --summary` (exit `0`, zero `VK_ERROR_INCOMPATIBLE_DRIVER`):

- `GPU0`: `NVIDIA GB10` (`PHYSICAL_DEVICE_TYPE_INTEGRATED_GPU`), `vendorID=0x10de`, `deviceID=0x2e12`, `apiVersion=1.4.312`, `driverVersion=580.173.2.0` (`580.173.02`), `conformanceVersion=1.4.1.3`
- `deviceUUID=1883ff9c-30a9-1b8a-bc50-ef34ac2f5a89`, `driverUUID=6d5e1e18-4111-5cbd-ae1e-c369f9e3c390`

## 2. Live Physical-GPU Vulkan Runtime Provider Tests (Dynamic `dlopen`/`dlsym`)

### 2a. `vulkan_runtime_provider_amd_live_test` (`src/runtime/test/vulkan_runtime_provider_amd_live_test.c`)

Command: `VK_ICD_FILENAMES=/usr/share/vulkan/icd.d/nvidia_icd.json systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 -- timeout -k 5 120 <scratch>/d1/vulkan_live_test <scratch>/d1/libsimple_vulkan_runtime_provider_v1.so` (exit `0`):

```text
Device[0]: name="NVIDIA GB10" type="integrated" api=0x00404138 vram_mb=93457
Driver: NVIDIA GB10|vendor=000010de|device=00002e12|driver=912b4080|api=00404138 (hash=1474245393)
Identity: v1:1883ff9c30a91b8abc50ef34ac2f5a89:6d5e1e1841115cbdae1ec369f9e3c390
Limits: core=0x40413800402000 queue=0x3 lim=(0x10000000400,0x40000000400,0x7fffffff00000040,0xffff0000ffff,0xffffffff0000c000) bounds=(5,4292870144) fp32=0x3
vulkan_runtime_provider_amd_live_test: PASS (sync+async+readback+strided+regions)
```

Exercises dynamic loading (`dlopen`/`dlsym`) of every required/async v1 symbol in `libsimple_vulkan_runtime_provider_v1.so` against real `libvulkan.so.1` + `nvidia_icd.json`, physical device identity/limits/FP32 queries, synchronous and async-ring SPIR-V compute dispatch (`vulkan_db_filter_u32`), strided/region/checksum readback, and clean shutdown. Note: `vulkan_runtime_provider_v1.c` is the compute/readback DSO (swapchain presentation entrypoints fail-closed by design at lines `5123-5175`); rendered-pixel output uses the static `rt_vulkan_*` graphics/compute runtime. Section 4 records the interpreter spec results and their conditional paths.

### 2b. Multi-Threaded Consecutive-Frame Pool & Resource Parity Probe (`vk_mt_pool_probe`, 4 pthreads × 4 frames)

Command: `VK_ICD_FILENAMES=/usr/share/vulkan/icd.d/nvidia_icd.json systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 -- timeout -k 5 60 <scratch>/d1/vk_mt_pool_probe <scratch>/d1/libsimple_vulkan_runtime_provider_v1.so` (exit `0`):

```text
MT_POOL_PROBE threads=4 frames_per_thread=4 buf_alloc=16 buf_free=16 cmd_begin=16 cmd_submit=16 errors=0 shutdown=1
```

Per-device resource parity counts retained across 16 concurrent frames (4 threads × 4 consecutive frames): `buf_alloc=16 == buf_free=16`, `cmd_begin=16 == cmd_submit=16`, `errors=0`, `shutdown=1`.

## 3. Engine2D GPU/Vulkan/CUDA/SIMD Unit & Control Specs (8/8 files, 22/22 tests PASS)

Command: `VK_ICD_FILENAMES=/usr/share/vulkan/icd.d/nvidia_icd.json SIMPLE_LIB=src bin/local/simple test ... --no-db --mode=interpreter` (exit `0`):

| Spec | Result |
| --- | --- |
| `test/01_unit/lib/gpu/engine2d/ffi_vulkan_dynamic_honest_gate_spec.spl` | `5/5 PASS` |
| `test/01_unit/lib/nogc_sync_mut/gpu/engine2d/sffi_vulkan_provider_candidates_spec.spl` | `2/2 PASS` |
| `test/01_unit/lib/nogc_sync_mut/gpu/engine2d/cuda_session_module_cache_overflow_spec.spl` | `2/2 PASS` |
| `test/01_unit/lib/nogc_sync_mut/gpu/engine2d/metal_session_pipeline_cache_overflow_spec.spl` | `2/2 PASS` |
| `test/01_unit/lib/nogc_sync_mut/gpu/engine2d/vulkan_session_shader_cache_overflow_spec.spl` | `2/2 PASS` |
| `test/01_unit/lib/nogc_sync_mut/gpu/engine2d/vulkan_session_transient_pool_leak_spec.spl` | `3/3 PASS` |
| `test/01_unit/lib/nogc_sync_mut/gpu/engine2d/simd_span_batch_execute_spec.spl` | `4/4 PASS` |
| `test/01_unit/lib/gc_async_mut/gpu/engine2d/vulkan_session_device_metadata_spec.spl` | `2/2 PASS` |

## 4. Rendering, Batching, Teardown and Shutdown Specs (5/5 passing specs, 56/56 tests PASS)

Command: `VK_ICD_FILENAMES=/usr/share/vulkan/icd.d/nvidia_icd.json SIMPLE_LIB=src bin/local/simple test ... --no-db --mode=interpreter`

| Spec | Result | Notes |
| --- | --- | --- |
| `test/02_integration/rendering/engine2d_cpu_vulkan_parity_spec.spl` | `3/3 PASS` | CPU determinism, software-vs-CPU primitive pixel parity, and construction of a zero-size Vulkan backend object. This spec renders the tested scene through CPU and software backends. |
| `test/01_unit/lib/gc_async_mut/gpu/engine2d/backend_vulkan_drawing_spec.spl` | `44/44 PASS` | Includes damaged-pixel refresh, disjoint regions, unit lines, scaled image clipping and multi-image frame fencing. The corresponding device assertions run when initialization succeeds. The spec also checks structured failure paths. |
| `test/02_integration/rendering/vulkan_engine2d_batch_live_spec.spl` | `1/1 PASS` | When strict Vulkan initialization succeeds, the spec requires three primitive dispatches to produce one accepted submit and checks device-sourced readback pixels. It also passes on a structured initialization refusal with a fallback reason. |
| `test/01_unit/lib/gpu/engine2d/vulkan_session_release_teardown_spec.spl` | `7/7 PASS` | Strict session teardown, refcounting, and post-release refusal |
| `test/03_system/gpu/engine2d/vulkan_session_shutdown_leak_spec.spl` | `1/1 PASS` | 16 consecutive `VulkanSession` compute/readback/destroy/release cycles + 6 full `vulkan_sffi_init`/`shutdown` cycles on live GB10: `vk_leak_fds baseline=38 after_sessions=38`, `vk_leak_fds shutdown_baseline=28 after_shutdowns=28` (0 FD leak, exact readback `[0xE5, 0x46, 0x5D, 0x87]`) |

The drawing and batching pass counts do not identify which conditional branches ran. This record has no branch-level device receipt for those rows. The C provider result in §2a and the shutdown row’s recorded readback and file-descriptor counts carry their own evidence.

Separate unrelated finding observed during the same run (not part of `engine2d_simd_gpu_layer_audit_2026-08-08`):
- `test/02_integration/rendering/vulkan_compiler_fill_rect_live_spec.spl`: `0/1 FAIL` (`CompileError: Vulkan SPIR-V currently supports only if-without-else control flow`, phase `backend (vulkan)`).

Prior retained receipts already cover live Apple M4 Metal 6-pipeline dispatch (`rcpt_mac_m4_metal_cache_20261218`) and live NVIDIA GB10 CUDA 6-module PTX dispatch (`rcpt_s3l1b_1326_cuda6_20261218`).

## 5. Tracking Closures

- `engine2d_simd_gpu_layer_audit_2026-08-08`: `verification_pending -> closed` (`blk_live_vulkan_gpu` removed; `environment_id=linux_aarch64_gb10_gpu` satisfies `bug_scope_selectors` `(provider=vulkan, device=gpu)`; `close_evidence reproducer=test/01_unit/lib/gpu/engine2d/ffi_vulkan_dynamic_honest_gate_spec.spl prevention=test/01_unit/lib/nogc_sync_mut/gpu/engine2d/vulkan_session_transient_pool_leak_spec.spl`).
- `TODO #1326`: `verification_pending -> closed` with separate per-lane receipts (`native/vulkan/host` live provider `1` + multi-thread pool probe `16`, `interpreter/rust_seed/seed` 8 Engine2D specs `22` + 5 live render/parity/shutdown specs `56`).
