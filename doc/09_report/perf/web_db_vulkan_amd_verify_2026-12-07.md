# Phase 2 Web & DB GPU (Vulkan) Verification on Physical AMD Radeon(TM) 8065S Graphics

- Date: 2026-12-07
- Branch: `work/rel100-web-db-vulkan-amd-20261207` (base `release/1.0.0`)
- Hardware: AMD Ryzen + `AMD Radeon(TM) 8065S Graphics` (`integrated`, Vulkan API `0x0040415d` / Vulkan 1.4.349, 131072 MB device-local heap)
- Runtime policy: **Pure-C zero-SDK Vulkan runtime provider** (`src/runtime/providers/vulkan/vulkan_runtime_provider_v1.{h,c}`), zero edits to `src/compiler_rust/**`, zero Cargo rebuilds.

## 1. Root Causes & Implementation

1. **Pure-C Zero-SDK Vulkan Provider (`src/runtime/providers/vulkan/vulkan_runtime_provider_v1.{h,c}`)**
   - Built into `build/providers/libsimple_vulkan_runtime_provider_v1.dll` (+ `.sha256`) by `scripts/bootstrap/build-vulkan-runtime-provider.shs` with `clang -std=c11 -O2 -Wall -Wextra -Werror`.
   - Lazily loads `vulkan-1.dll` (`LoadLibraryExA(..., LOAD_LIBRARY_SEARCH_SYSTEM32)` on Windows; `dlopen` on Linux/macOS) with zero SDK headers, zero constructors, zero TLS, and `CRITICAL_SECTION`/`pthread_mutex_t` locking.
   - Exports all symbols required by `src/runtime/runtime_dynload.c` (`simple_vulkan_required[]`, `simple_vulkan_async_v1[]`) plus `rt_simple_gpu_provider_abi_version`, `rt_simple_gpu_provider_backend_bits`, `rt_vulkan_get_device`, `rt_vulkan_selected_device_index`, `rt_vulkan_selected_device_identity_v1`, `rt_vulkan_selected_device_core_api_versions_v1`, `rt_vulkan_selected_device_compute_queue_v1`, `rt_vulkan_selected_device_compute_limits_v1`, `rt_vulkan_selected_device_resource_bounds_v1`, `rt_vulkan_selected_device_fp32_controls_v1`, `rt_vulkan_async_session_static_origin_v1`, `rt_vulkan_submit_and_wait`, and raw/strided/region/u32-checksum readback entry points.
   - Parses SPIR-V `OpDecorate ... DescriptorSet/Binding` so descriptor set layouts bind any compute shader's SSBOs cleanly, and uses persistently mapped `HOST_VISIBLE | HOST_COHERENT` (preferring `DEVICE_LOCAL | HOST_VISIBLE | HOST_COHERENT`) buffers.
   - Ensures physical device enumeration (`ensure_instance_and_devices_locked`) on `rt_vulkan_provider_device_count`, `rt_vulkan_select_device`, and `rt_vulkan_device_*` metadata queries even before `rt_vulkan_init()`.

2. **Simple SFFI Unified Routing**
   - `src/lib/nogc_sync_mut/gpu/engine2d/sffi_vulkan.spl`: lazily admits `SIMPLE_VULKAN_PROVIDER_PATH` or `build/providers/libsimple_vulkan_runtime_provider_v1.<ext>` via `spl_dlopen` + `spl_dlsym` + `spl_wffi_call_i64` / `spl_wffi_call_i64_with_bytes` + `_vk_read_cstr`, driving both `vulkan_sffi_*` and `VulkanFfi.Static` through the unified pure-C Vulkan provider while preserving `VulkanFfi.Dynamic` rejection counters and `rt_vulkan_*` fallbacks when the provider DSO is absent.
   - `src/lib/nogc_sync_mut/io/vulkan_sffi.spl`: routes Tier-2 `vulkan_*` compute/device/buffer wrappers through `sffi_vulkan.spl` when `vulkan_sffi_provider_loaded()` is true.
   - `src/lib/nogc_sync_mut/gpu/engine2d/vulkan_word_io.spl`: routes `vulkan_compile_words`, `vulkan_upload_words_at`, `vulkan_push_words`, `vulkan_read_words_at` through `vulkan_sffi_*_raw`.

3. **Portable Directory Creation in Web Vulkan Readback Spec**
   - `test/02_integration/rendering/web_vulkan_production_readback_spec.spl`: replaced `/bin/mkdir -p` (`rt_process_run`) with stdlib `dir_create_all(WEB_VULKAN_ARTIFACT_DIR)` so artifact retention succeeds on Windows and POSIX.

## 2. Observed Physical Hardware Identity

Observed directly from `build/vulkan_runtime_provider_amd_live_test.exe` against `AMD Radeon(TM) 8065S Graphics`:

- Device: `AMD Radeon(TM) 8065S Graphics` (`type="integrated"`, `api=0x0040415d`, `vram_mb=131072`)
- Driver identity: `AMD Radeon(TM) 8065S Graphics|vendor=00001002|device=00001586|driver=0080018b|api=0040415d` (`hash=1743663796`)
- Selected device identity v1: `v1:00000000950000000000000000000000:414d442d57494e2d4452560000000000`
- Packed limits/capabilities: `core=0x40415d00402000 queue=0x2 lim=(0x10000000400,0x40000000400,0xffffffff00000400,0xffff0000ffff,0xffffffff00008000) bounds=(5,2147483648) fp32=0x3`

## 3. Verification Results

### 3.1 C Provider & `runtime_dynload.c` Admission Tests

| Check | Command | Result |
|---|---|---|
| Provider DSO build | `sh.exe scripts/bootstrap/build-vulkan-runtime-provider.shs build/providers` | `EXIT 0` (`build/providers/libsimple_vulkan_runtime_provider_v1.dll`) |
| Live C provider test (sync + async ring + checksum + strided + regions) | `clang -std=c11 -O2 -Wall -Wextra -Werror src/runtime/test/vulkan_runtime_provider_amd_live_test.c -o build/vulkan_runtime_provider_amd_live_test.exe && .\build\vulkan_runtime_provider_amd_live_test.exe` | `PASS` (`DIRECT_C_EXIT=0`) |
| `runtime_dynload.c` admission test (`SIMPLE_VULKAN_PROVIDER_PATH` set) | `clang -std=gnu11 -O2 -Wall -Wextra -Werror -DTEST_DYNLOAD_HOST "-Wl,--gc-sections" src/runtime/test/vulkan_runtime_provider_amd_live_test.c build/dynload-test/runtime_dynload.o -lws2_32 -lbcrypt -ladvapi32 -o build/dynload-test/dynload_admit.exe` | `PASS (devices=1)` (`DYNLOAD_C_EXIT=0`) |

### 3.2 Live Simple Specs (`--mode=interpreter`, `SIMPLE_LIB=C:\dev\wt-rel100-phase2-vulkan\src`, prebuilt bootstrap binary)

| Spec | Result | Key Observed Evidence |
|---|---|---|
| `test\03_system\feature\processing\vulkan_db_filter_u32_live_spec.spl` | **PASS** (`2 total, 2 passed, 0 failed`) | `outcome=OK` on physical `AMD Radeon(TM) 8065S Graphics` |
| `test\03_system\feature\processing\vulkan_ring_db_filter_u32_live_spec.spl` | **PASS** (`2 total, 2 passed, 0 failed`) | `outcome=OK` bounded async ring DB filter live |
| `test\02_integration\rendering\web_vulkan_production_readback_spec.spl` | **PASS** (`1 total, 1 passed, 0 failed`) | `web_vulkan_backend_handle=19`, `web_vulkan_device_identity=1`, `web_vulkan_readback_source=device_readback`, `web_vulkan_cpu_checksum=165749239384930584`, `web_vulkan_gpu_checksum=165749239384930584` (0 mismatches) |
| `test\01_unit\lib\gc_async_mut\gpu\engine2d\vulkan_compute_oracle_spec.spl` | **PASS** (`13 total, 13 passed, 0 failed`) | `outcome=OK` |
| `test\02_integration\gpu\engine2d_web_gpu_offload_spec.spl` | **PASS** (`9 total, 9 passed, 0 failed`) | `outcome=OK` |
| `test\01_unit\runtime\vulkan_compute_descriptor_provider_contract_spec.spl` | **PASS** (`1 total, 1 passed, 0 failed`) | `outcome=OK` |
| `test\01_unit\os\compositor\vulkan_compositor_backend_spec.spl` | `26 passed, 3 failed` (Windows `/dev/null` POSIX-only cases) | All `VulkanFfi.Dynamic` honesty-gate & rejection-count assertions (`rejected_op_count`, `last_rejection`, sabotage checks) passed; only the 3 `/dev/null` character-device assertions failed on Windows (`no_drm_render_node:/dev/null:qemu_only`) |
| `test\05_perf\qualification\server_db_3tier_gpu_simd_spec.spl` | `2 passed, 1 failed` (CUDA absent on AMD Windows host) | HTTP vector parser + PureDatabase OLTP WAL persistence passed; CUDA u32 tier failed as expected with `Err: cuda-init-failed` |
