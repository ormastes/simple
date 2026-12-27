# Simple Web to Simple 2D Strict Two-Layer Architecture

**Date:** 2026-12-27  
**Branch:** `work/rel100-simple-web-only-2d-layering` (base `402e3e0c164` on `release/1.0.0`)  
**Status:** Enforced Architecture Contract  
**Guard:** `scripts/audit/simple-web-2d-layer-guard.shs`  
**Facade Owner:** `src/lib/gc_async_mut/gpu/engine2d/web_facade.spl`

> [!IMPORTANT]
> **Architectural Mandate:** *Simple Web depends ONLY on Simple 2D; Simple 2D depends on `{vulkan, metal, cpu, simd}`.*  
> No module in Simple Web (`browser_engine`, `app/browser`, or `os/compositor/simple_web_*`) may import a concrete GPU backend, GPU session, resident device buffer helper, or GPU SFFI module directly.

---

## 1. Strict 2-Layer Architecture

The browser/web rendering stack is partitioned into two strict horizontal layers separated by a single backend-agnostic Simple 2D boundary (`Engine2D` + `web_facade.spl`):

```mermaid
flowchart TD
    subgraph L1["Layer 1 - Simple Web (Backend-Agnostic Consumers)"]
        BE["Browser Engine (src/lib/gc_async_mut/gpu/browser_engine/**)"]
        AB["Browser App & Shell (src/app/browser/**)"]
        CW["Compositor Web Adapters (src/os/compositor/simple_web_*)"]
    end

    subgraph L2["Layer 2 - Simple 2D (src/lib/gc_async_mut/gpu/engine2d/**)"]
        WF["Web 2D Facade (engine2d/web_facade.spl)"]
        E2D["Engine2D Dispatch & Types (engine.spl, backend.spl, draw_ir_adv.spl, color.spl)"]

        subgraph CORE["Core Supported Backend Set (WEB_2D_CORE_BACKENDS)"]
            VK["Vulkan Backend (backend_vulkan*, vulkan_session, sffi_vulkan)"]
            MTL["Metal Backend (backend_metal*, metal_session, metal_resident_2d, sffi_metal)"]
            CPU["CPU / Software Backend (backend_software, backend_cpu, backend_emu)"]
            SIMD["SIMD Backend (cpu_simd, simd_kernels, simd_native_rows)"]
        end

        subgraph OPT["Non-Core Legacy / Optional Backends (Out of Default Web Scope)"]
            NC["Explicit Opt-In Only (cuda, cuda_vulkan, directx, opencl, opengl, rocm, intel, webgpu, qualcomm)"]
        end
    end

    AB --> BE
    AB --> WF
    AB --> E2D
    CW --> BE
    CW --> E2D
    BE --> WF
    BE --> E2D

    WF --> E2D
    WF --> VK
    WF --> MTL
    WF --> CPU
    WF --> SIMD

    E2D --> VK
    E2D --> MTL
    E2D --> CPU
    E2D --> SIMD
    E2D -. "Explicit opt-in only (SIMPLE_2D_BACKEND)" .-> NC
```

### 1.1 Layer 1 — Simple Web (`browser_engine`, `app/browser`, `os/compositor/simple_web_*`)

**Owned Trees:**
- `src/lib/gc_async_mut/gpu/browser_engine/**` — HTML/CSS/DOM/layout/paint pipeline, Draw IR emission, script/canvas bridge, GPU web layout/text coordinators, and batch render job runner.
- `src/app/browser/**` — Interactive browser shell, tabs/navigation, live runtime coordinator, damage grid, render lane selector, and benchmark/qualification drivers.
- `src/os/compositor/simple_web_*` — Hosted and freestanding SimpleOS/QEMU compositor adapters for Simple Web client surfaces (`simple_web_window_renderer.spl`, `simple_web_qemu_controls.spl`, `simple_web_qemu_panel.spl`).

**Permitted Rendering Dependencies (Allow-by-Architecture):**
- Simple 2D public & facade modules:
  - `std.gc_async_mut.gpu.engine2d.web_facade` (canonical Simple Web -> Simple 2D bridge)
  - `std.gc_async_mut.gpu.engine2d.engine` (`Engine2D`, SFNT metric/raster helpers)
  - `std.gc_async_mut.gpu.engine2d.backend` (`Engine2DReadback`, `ReadbackSource`, `engine2d_readback`)
  - `std.gc_async_mut.gpu.engine2d.{color, types, draw_ir_adv, backend_probe, auto_lane, helpers_availability, font_owner}`
  - Pure CPU/SIMD 2D pixel/coverage helpers inside Layer 2 (`css_opacity_group`, `css_affine_resample`, `gradient_tiles`, `draw_ir_box_effects_cpu`, `helpers.*`, `backend_emu` stateless math/gradient routines, `simd_kernels`, `simd_native_rows`, `simd_span_routes`)
- Shared pure contracts and protocols:
  - `std.common.ui.*` / `common.ui.*` (`DrawIrComposition`, `WebRenderArtifact`, `UiAccessSnapshot`, `FrameClock`)
  - `std.common.web.*`, `std.common.render_scene.*`, `std.common.structural.*`, `std.common.sdn.*`

**Forbidden Direct Dependencies (Zero Exceptions):**
- Concrete GPU backends: `backend_vulkan*`, `backend_metal*`, `backend_cuda*`, `backend_directx*`, `backend_opencl*`, `backend_opengl*`, `backend_rocm*`, `backend_intel*`, `backend_webgpu*`, `backend_qualcomm*`
- GPU sessions & resident device state: `vulkan_session`, `vulkan_resident_2d`, `metal_session`, `metal_resident_2d`, `cuda_session`, `directx_session`, `directx_resident_2d`, `opencl_session`, `rocm_session`
- Raw GPU SFFI & device FFI layers: `sffi_vulkan`, `sffi_metal`, `sffi_cuda`, `sffi_directx`, `sffi_opencl`, `sffi_rocm`, `sffi_intel`, `std.gc_async_mut.gpu_ffi`, `std.gc_async_mut.cuda`, `std.gc_async_mut.gpu.device`
- Direct inspection of concrete `Engine2D` backend slots (`engine.vulkan_backend`, `engine.metal_backend`, `engine.cuda_backend`, `engine.cuda_vulkan_backend`, `engine.directx_backend`) from Layer 1 files.

### 1.2 Layer 2 — Simple 2D (`src/lib/gc_async_mut/gpu/engine2d/**`)

Layer 2 is the sole owner of GPU/CPU 2D dispatch, shader/kernel compilation, device residency, fence/quarantine lifecycle, and SFFI calls.

**Core Supported 4-Backend Contract (`ENGINE2D_CORE_BACKENDS` / `WEB_2D_CORE_BACKENDS`):**

| Core Key | Accepted Aliases | Execution Surface | Role in Simple 2D |
|---|---|---|---|
| `vulkan` | `"vulkan"` | Vulkan Compute + SPIR-V shaders (`backend_vulkan*`, `sffi_vulkan`) | Portable hardware GPU 2D & web Draw IR backend across Linux/Windows/Android |
| `metal` | `"metal"` | Apple Metal + MSL kernels (`backend_metal*`, `metal_resident_2d`, `sffi_metal`) | Native hardware GPU 2D & compute sublane backend on macOS/iOS |
| `cpu` | `"cpu"`, `"software"` | Pure-Simple tiled software rasterizer (`backend_software`, `backend_cpu`, `backend_emu`) | Deterministic reference oracle and universal fail-closed fallback |
| `simd` | `"simd"`, `"cpu_simd"`, `"simd_cpu"`, `"cpu-simd"` | Architecture-vectorized row/span kernels (`simd_kernels`, `simd_native_rows`, `simd_span_routes`) | High-throughput host CPU vector lane without GPU driver preconditions |

**Backend-Agnostic Facade Surface (`src/lib/gc_async_mut/gpu/engine2d/web_facade.spl`):**
- **Core Backend Identity & Admission:** `WEB_2D_CORE_BACKENDS`, `web_2d_core_backends()`, `web_2d_canonical_backend_name()`, `web_2d_is_core_backend()`
- **Engine Lifecycle & Frame Upload:** `web_engine2d_create()`, `web_engine2d_upload_pixels()`
- **Draw/Readback Census & Timing:** `web_2d_draw_census_line()`, `web_2d_draw_census_reset()`, `web_2d_readback_census_line()`, `web_2d_readback_census_reset()`, `web_2d_timing_table()`, `web_2d_timing_reset()`
- **Device Identity, Surface Provenance & Delivery Telemetry:** `Web2DDeliveryTelemetry`, `web_2d_delivery_telemetry()`, `web_2d_owner_surface_and_device()`, `web_2d_device_identity()`, `web_2d_selected_device_type()`, `web_2d_selected_device_driver_identity()`, `web_2d_accepted_compute_submit_count()`, `web_2d_last_error()`
- **Line-Break & Structural Layout Compute Sublane Hooks:** `web_2d_metal_*` interim sublane wrappers (consolidating `backend_metal_runtime_ops`, `metal_resident_2d`, `metal_session`, and `sffi_metal` behind `web_facade.spl` on the path to unified backend-agnostic `web_2d_line_break_*` / `web_2d_layout_execute_*` ports).

---

## 2. Exact Violation Inventory (Baseline `402e3e0c164`)

### 2.1 Direct Concrete GPU Backend & SFFI Import Violations in Simple Web

Every direct import edge from Layer 1 into concrete GPU backends, sessions, resident helpers, or SFFI modules audited at base commit `402e3e0c164`:

| File Path | Line(s) | Forbidden Import | Symbol(s) Used & Call Sites | Target Simple 2D Facade Replacement |
|---|---|---|---|---|
| `src/lib/gc_async_mut/gpu/browser_engine/browser_renderer.spl` | `4` | `use std.gc_async_mut.gpu.engine2d.backend_vulkan.{VulkanBackend}` | `VulkanBackend.create()` (line `421` in `browser_upload_vulkan_pixels`) | `std.gc_async_mut.gpu.engine2d.web_facade.{web_engine2d_upload_pixels}` |
| `src/lib/gc_async_mut/gpu/browser_engine/simple_web_layout_engine2d_fast.spl` | `59` | `use std.gc_async_mut.gpu_ffi.{cuda_device_identity}` | `cuda_device_identity(cuda.session.device)` (lines `314`, `368`) | `std.gc_async_mut.gpu.engine2d.web_facade.{web_2d_owner_surface_and_device, web_2d_device_identity}` |
| `src/lib/gc_async_mut/gpu/browser_engine/simple_web_layout_engine2d_fast.spl` | `68` | `use std.gc_async_mut.gpu.engine2d.backend_cuda_vulkan.{CudaVulkanBackend}` | `CudaVulkanBackend` parameter type in `_web_fast_cuda_vulkan_owner_surface` (line `384`) | `std.gc_async_mut.gpu.engine2d.web_facade.{web_2d_owner_surface_and_device}` (moves `_web_2d_cuda_vulkan_owner_surface` into Layer 2) |
| `src/lib/gc_async_mut/gpu/browser_engine/simple_web_layout_engine2d_fast.spl` | `69` | `use std.gc_async_mut.gpu.engine2d.backend_vulkan.{vulkan_draw_census_line, vulkan_draw_census_reset, vulkan_readback_census_line, vulkan_readback_census_reset, vulkan_timing_table, vulkan_timing_reset}` | `vulkan_draw_census_line`, `vulkan_readback_census_line` (lines `2313`, `2314`); `vulkan_draw_census_reset`, `vulkan_readback_census_reset`, `vulkan_timing_reset` (lines `2385`–`2387`); `vulkan_timing_table` (line `2394`) | `std.gc_async_mut.gpu.engine2d.web_facade.{web_2d_draw_census_line, web_2d_draw_census_reset, web_2d_readback_census_line, web_2d_readback_census_reset, web_2d_timing_table, web_2d_timing_reset}` |
| `src/lib/gc_async_mut/gpu/browser_engine/render_jobs.spl` | `25`–`27` | `use std.nogc_sync_mut.gpu.engine2d.sffi_vulkan.{vulkan_sffi_selected_device_type, vulkan_sffi_selected_device_driver_identity, vulkan_sffi_accepted_compute_submit_count, vulkan_sffi_last_error}` | `vulkan_sffi_selected_device_type()` (`190`), `vulkan_sffi_selected_device_driver_identity()` (`194`), `vulkan_sffi_accepted_compute_submit_count()` (`198`), `vulkan_sffi_last_error()` (`202`) | `std.gc_async_mut.gpu.engine2d.web_facade.{web_2d_selected_device_type, web_2d_selected_device_driver_identity, web_2d_accepted_compute_submit_count, web_2d_last_error}` (eliminates `unsafe(capabilities: [ffi])` in Layer 1) |
| `src/lib/gc_async_mut/gpu/browser_engine/gpu_web/layout/metal_execution_port.spl` | `63`–`67` | `use std.gc_async_mut.gpu.engine2d.backend_metal_runtime_ops.{metal_buffer_download_ptr, metal_buffer_upload_ptr, metal_set_bytes_ptr}` | `metal_buffer_download_ptr`, `metal_buffer_upload_ptr`, `metal_set_bytes_ptr` | `std.gc_async_mut.gpu.engine2d.web_facade.{web_2d_metal_buffer_download_ptr, web_2d_metal_buffer_upload_ptr, web_2d_metal_set_bytes_ptr}` -> unified Layer 2 layout compute port |
| `src/lib/gc_async_mut/gpu/browser_engine/gpu_web/layout/metal_execution_port.spl` | `68`–`76` | `use std.gc_async_mut.gpu.engine2d.metal_resident_2d.{metal_encode_finish_and_destroy, metal_raw_alloc, metal_raw_free, metal_raw_read_i32, metal_raw_write_i32, metal_raw_write_u32s, metal_wait_or_quarantine}` | All 7 `metal_*` resident host/device staging & quarantine helpers | `std.gc_async_mut.gpu.engine2d.web_facade.{web_2d_metal_encode_finish_and_destroy, web_2d_metal_raw_alloc, web_2d_metal_raw_free, web_2d_metal_raw_read_i32, web_2d_metal_raw_write_i32, web_2d_metal_raw_write_u32s, web_2d_metal_wait_or_quarantine}` |
| `src/lib/gc_async_mut/gpu/browser_engine/gpu_web/layout/metal_execution_port.spl` | `77` | `use std.gc_async_mut.gpu.engine2d.metal_session.{MetalSession}` | `MetalSession` | `std.gc_async_mut.gpu.engine2d.web_facade.{MetalSession}` (interim re-export) -> opaque Layer 2 compute session |
| `src/lib/gc_async_mut/gpu/browser_engine/gpu_web/layout/metal_execution_port.spl` | `78`–`92` | `use std.nogc_sync_mut.gpu.engine2d.sffi_metal.{metal_sublane_alloc_buffer, metal_sublane_commit_command_buffer, metal_sublane_compile_shader, metal_sublane_create_command_buffer, metal_sublane_create_compute_encoder, metal_sublane_create_compute_pipeline, metal_sublane_destroy_pipeline, metal_sublane_destroy_shader, metal_sublane_dispatch_compute, metal_sublane_free_buffer, metal_sublane_is_available, metal_sublane_release_uncommitted_submission, metal_sublane_set_buffer}` | All 13 `metal_sublane_*` SFFI symbols | `std.gc_async_mut.gpu.engine2d.web_facade.{web_2d_metal_alloc_buffer, web_2d_metal_commit_command_buffer, web_2d_metal_compile_shader, web_2d_metal_create_command_buffer, web_2d_metal_create_compute_encoder, web_2d_metal_create_compute_pipeline, web_2d_metal_destroy_pipeline, web_2d_metal_destroy_shader, web_2d_metal_dispatch_compute, web_2d_metal_free_buffer, web_2d_metal_is_available, web_2d_metal_release_uncommitted_submission, web_2d_metal_set_buffer}` |
| `src/lib/gc_async_mut/gpu/browser_engine/gpu_web/text/metal_line_break.spl` | `45`–`49` | `use std.gc_async_mut.gpu.engine2d.backend_metal_runtime_ops.{metal_buffer_download_ptr, metal_buffer_upload_ptr, metal_set_bytes_ptr}` | `metal_buffer_download_ptr`, `metal_buffer_upload_ptr`, `metal_set_bytes_ptr` | `std.gc_async_mut.gpu.engine2d.web_facade.{web_2d_metal_buffer_download_ptr, web_2d_metal_buffer_upload_ptr, web_2d_metal_set_bytes_ptr}` -> unified Layer 2 line-break port |
| `src/lib/gc_async_mut/gpu/browser_engine/gpu_web/text/metal_line_break.spl` | `50`–`58` | `use std.gc_async_mut.gpu.engine2d.metal_resident_2d.{metal_encode_finish_and_destroy, metal_raw_alloc, metal_raw_free, metal_raw_read_i32, metal_raw_write_i32, metal_raw_write_u32s, metal_wait_or_quarantine}` | All 7 `metal_*` resident host/device staging & quarantine helpers | `std.gc_async_mut.gpu.engine2d.web_facade.{web_2d_metal_*}` |
| `src/lib/gc_async_mut/gpu/browser_engine/gpu_web/text/metal_line_break.spl` | `59` | `use std.gc_async_mut.gpu.engine2d.metal_session.{MetalSession}` | `MetalSession` | `std.gc_async_mut.gpu.engine2d.web_facade.{MetalSession}` |
| `src/lib/gc_async_mut/gpu/browser_engine/gpu_web/text/metal_line_break.spl` | `60`–`75` | `use std.nogc_sync_mut.gpu.engine2d.sffi_metal.{metal_sublane_alloc_buffer, ..., metal_sublane_destroy_command_buffer, ..., metal_sublane_set_buffer}` | All 14 `metal_sublane_*` SFFI symbols | `std.gc_async_mut.gpu.engine2d.web_facade.{web_2d_metal_*, web_2d_metal_destroy_command_buffer}` |
| `src/lib/gc_async_mut/gpu/browser_engine/gpu_web/layout/manager.spl` | `64` | `use std.gc_async_mut.gpu.engine2d.metal_resident_2d.{engine2d_metal_is_available}` | `engine2d_metal_is_available()` (line `90` in `web_layout_manager_should_use_metal`) | `std.gc_async_mut.gpu.engine2d.web_facade.{web_2d_metal_is_available}` (or `Engine2D.probe_backend("metal")`) |

### 2.2 Non-Core Legacy `gpu_web` Compute Ports & Secondary Layering Couplings

Our full-tree audit of `browser_engine/**` and `app/browser/**` also identified non-core CUDA/DirectX session imports in `gpu_web/**` plus concrete backend field-reach and Vulkan-named telemetry couplings:

| File Path | Line(s) | Coupling / Non-Core Import | Symbols Used | Target Remediation Path |
|---|---|---|---|---|
| `src/lib/gc_async_mut/gpu/browser_engine/gpu_web/layout/manager.spl` | `62`–`63` | `use std.gc_async_mut.gpu.device.{GpuBackend, detect_backends}` and `use std.gc_async_mut.gpu.engine2d.directx_resident_2d.{engine2d_directx_is_available}` | `GpuBackend.Cuda`, `detect_backends()` (`77`–`81`), `engine2d_directx_is_available()` (`100`) | Route availability strictly through `web_facade` (`web_2d_is_core_backend`, `Engine2D.probe_backend`); retire non-core CUDA/DirectX priority overrides from default Simple Web layout routing |
| `src/lib/gc_async_mut/gpu/browser_engine/gpu_web/layout/cuda_execution_port.spl` | `25`–`28` | `use std.gc_async_mut.cuda.{CUDA_SUCCESS, cuda_memcpy_dtoh, cuda_memcpy_htod}` and `use std.gc_async_mut.gpu.engine2d.cuda_session.{CudaSession}` | `CUDA_SUCCESS`, `cuda_memcpy_dtoh`, `cuda_memcpy_htod`, `CudaSession` | Non-core (`cuda` is outside `{vulkan, metal, cpu, simd}`); quarantine out of Simple Web or relocate optional compute port inside `engine2d` |
| `src/lib/gc_async_mut/gpu/browser_engine/gpu_web/text/cuda_line_break.spl` | `9`–`12` | `use std.gc_async_mut.cuda.{CUDA_SUCCESS, cuda_memcpy_dtoh, cuda_memcpy_htod}` and `use std.gc_async_mut.gpu.engine2d.cuda_session.{CudaSession}` | `CUDA_SUCCESS`, `cuda_memcpy_dtoh`, `cuda_memcpy_htod`, `CudaSession` | Non-core; quarantine out of Simple Web or relocate inside `engine2d` |
| `src/lib/gc_async_mut/gpu/browser_engine/gpu_web/layout/directx_execution_port.spl` | `63`–`82` | `use std.gc_async_mut.gpu.engine2d.directx_session.{...}` and `use std.nogc_sync_mut.gpu.engine2d.sffi_directx.{...}` | `DirectXSession`, `directx_shared_session_*`, 13 `dx_sffi_*` calls | Non-core (`directx` is outside `{vulkan, metal, cpu, simd}`); quarantine out of Simple Web or encapsulate behind Layer 2 optional port |
| `src/lib/gc_async_mut/gpu/browser_engine/gpu_web/text/directx_line_break.spl` | `44`–`62` | `use std.gc_async_mut.gpu.engine2d.directx_session.{...}` and `use std.nogc_sync_mut.gpu.engine2d.sffi_directx.{...}` | `DirectXSession`, `directx_shared_session_*`, 12 `dx_sffi_*` calls | Non-core; quarantine out of Simple Web or encapsulate behind Layer 2 optional port |
| `src/lib/gc_async_mut/gpu/browser_engine/simple_web_layout_engine2d_fast.spl` | `254`–`271`, `302`–`335`, `362`–`377`, `2320`–`2379` | Direct field reads on `engine.{vulkan,metal,cuda,cuda_vulkan,directx}_backend` | `d_framebuffer`, `device_identity`, `initialized`, `cpu_fallback_used`, dispatch/readback counters | Replace with `web_2d_owner_surface_and_device(engine, backend)` and backend-agnostic health/census queries in `web_facade.spl` |
| `src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_engine2d_presenter.spl` | `540`–`562` | Direct field reads on `engine.{vulkan,metal,directx,cuda_vulkan,cuda}_backend` in `_web_presenter_engine_healthy` | `initialized`, `completion_unknown`, `cpu_fallback_used`, `d_framebuffer` | Delegate health check to `Engine2D` / `web_facade.spl` (`web_2d_engine_is_healthy`) |
| `src/app/browser/vulkan_delivery_telemetry.spl` (imported by `live_runtime_coordinator.spl:34`, `interactive_shell.spl:67`) | `34`, `67` | Pure-Simple module (zero GPU/SFFI imports), but bakes Vulkan-specific naming (`VulkanFrameTelemetryRecord`, `VulkanSurfaceRecoveryMachine`) into Layer 1 app state | `DirtyTileDamageGrid`, `VulkanFrameTelemetryRecord`, `VulkanSurfaceRecoveryMachine`, `VulkanFrameAdmitResult` | Pair pure tile/budget math with backend-agnostic `Web2DDeliveryTelemetry` (`web_2d_delivery_telemetry`) from `engine2d/web_facade.spl` and alias/rename app records to backend-neutral 2D delivery names |

### 2.3 Audited Clean Layer 1 Subtrees

- `src/os/compositor/simple_web_qemu_controls.spl` — **0 violations** (imports only `common.ui.*` and `os.compositor.ps2_wm_key_decode`).
- `src/os/compositor/simple_web_qemu_panel.spl` — **0 violations** (pure freestanding Simple module).
- `src/os/compositor/simple_web_window_renderer.spl` — **0 violations** (consumes only `Engine2dDrawIrAdvResult` from `std.gc_async_mut.gpu.engine2d.draw_ir_adv`, `web_render_pixel_backend`, and `common.ui.*`).

---

## 3. Policy for Non-Core Backends in `engine2d/engine.spl`

`src/lib/gc_async_mut/gpu/engine2d/engine.spl` currently contains dispatch arms and typed fields for several legacy, experimental, or platform-specific backends outside the core 4-backend set.

### 3.1 Backend Classification Matrix

| Backend Key(s) | Classification | Default Auto-Probe / Simple Web Status | Policy |
|---|---|---|---|
| `vulkan`, `metal`, `cpu` (`software`), `simd` (`cpu_simd`) | **Core Supported Set** (`ENGINE2D_CORE_BACKENDS`) | **Admitted & Primary** | Canonical Simple 2D target set; required to maintain full parity, readback provenance, and CI guard coverage. |
| `cuda`, `cuda_vulkan` | **Non-Core Optional / Legacy Compute** | **Excluded from Core & Simple Web Default** | Out-of-scope for default 2D/Web dispatch (measured slower or bimodal vs `vulkan`/`software` in `auto_lane.spl`). Retained in `engine2d` only for explicit opt-in (`SIMPLE_2D_BACKEND=cuda`) and standalone GPU compute tests. |
| `directx` (`d3d11`, `dx11`, `dx12`, `directx-on-vulkan`) | **Non-Core Optional Host Backend** | **Excluded from Core Contract** | Optional Windows D3D11 / DXVK compatibility backend inside `engine2d`. Never imported directly by Simple Web; reachable only by explicit backend name string through `Engine2D.create_requested_backend`. |
| `rocm` (`hip`), `opencl`, `opengl`, `intel`, `webgpu`, `qualcomm` | **Non-Core Experimental / Legacy Backends** | **Excluded from Core & Simple Web** | Experimental or proof-only backends inside `engine2d`. Must not appear in Simple Web imports, default browser lane selection, or `WEB_2D_CORE_BACKENDS`. Note: `browser_engine/webgpu_*` implements the *W3C client JS `navigator.gpu` DOM API* over Simple's software/2D executor, NOT `engine2d/backend_webgpu.spl`. |
| `baremetal`, `virtio_gpu` | **SimpleOS / Freestanding Display Surfaces** | **Kernel/Compositor Surface Only** | Freestanding OS framebuffer targets (`BaremetalBackend`, `VirtioGpuBackend`) used by SimpleOS boot/WM presenters; hosted GPU probes fail closed on baremetal via `engine2d_baremetal_hardware_refusal`. |

### 3.2 Safe Migration Path (Zero Breakage for Unrelated Targets)

1. **Pin Core Set in Layer 2:** `ENGINE2D_CORE_BACKENDS = ["vulkan", "metal", "cpu", "simd"]` in `engine2d/engine.spl` and `WEB_2D_CORE_BACKENDS` in `engine2d/web_facade.spl` define the authoritative core contract. Unpinned requests (`""` or `"auto"`) select exclusively from measured core lanes (`software`/`cpu` or `vulkan`/`metal`), never `cuda`, `cuda_vulkan`, `rocm`, `opencl`, or other non-core backends.
2. **Preserve Explicit Opt-In Inside `engine2d` Only:** Non-core `backend_*.spl` modules remain compiled inside `src/lib/gc_async_mut/gpu/engine2d/` so standalone non-web GPU specs, hardware bring-up harnesses, and explicit `SIMPLE_2D_BACKEND=<backend>` overrides continue to compile and pass without regression.
3. **Quarantine Non-Core `gpu_web` Compute Ports:** Default `WebLayoutManager` and `simple_web_render_session.spl` must not auto-probe `GpuBackend.Cuda` or `directx_resident_2d`. The remaining `cuda_execution_port.spl`, `cuda_line_break.spl`, `directx_execution_port.spl`, and `directx_line_break.spl` files in `browser_engine/gpu_web/` must either move behind Layer 2 (`engine2d`) optional compute adapters or be retired once unified Vulkan/Metal/SIMD layout & line-break ports in `web_facade.spl` supersede them.
4. **Ratchet Guard Coverage:** As each non-core session/SFFI edge in `gpu_web/` is severed, add its token (`cuda_session`, `directx_session`, `directx_resident_2d`, `sffi_directx`, `gc_async_mut\.cuda`, `gpu\.device`) to `FORBIDDEN_RE` in `scripts/audit/simple-web-2d-layer-guard.shs` so the boundary only tightens over time.

---

## 4. Automated Guard Contract (`scripts/audit/simple-web-2d-layer-guard.shs`)

The layering boundary is enforced fail-closed by `scripts/audit/simple-web-2d-layer-guard.shs` (pure POSIX `/bin/sh` + `awk`).

### 4.1 CLI Modes & Exit Codes

```sh
sh scripts/audit/simple-web-2d-layer-guard.shs --selftest
sh scripts/audit/simple-web-2d-layer-guard.shs --working
sh scripts/audit/simple-web-2d-layer-guard.shs --staged
sh scripts/audit/simple-web-2d-layer-guard.shs --repo      # alias: --all (default)
```

| Exit Code | Status | Meaning |
|---|---|---|
| `0` | `PASS` | Zero forbidden GPU backend/SFFI imports in scanned Simple Web files, and `engine2d/web_facade.spl` defines all 4 core backends (`vulkan`, `metal`, `cpu`, `simd`). |
| `1` | `FAIL` | One or more `CONCRETE_GPU_BACKEND_IMPORT` hits in Layer 1, or `MISSING_WEB_FACADE` / `MISSING_CORE_BACKENDS` / `INCOMPLETE_CORE_BACKENDS` in `web_facade.spl`. |
| `2` | `ERROR` | Fail-closed operational error: unknown CLI flag, missing `--root` or required Layer 1 directory (`browser_engine`, `app/browser`, `os/compositor`), `--working`/`--staged` run outside a Git worktree, or `0` `.spl` files discovered in `--repo` mode. |

### 4.2 Enforced Scan Scope & Grammar

1. **Layer 1 File Scope (`in_scan_scope`):**
   - `src/lib/gc_async_mut/gpu/browser_engine/**/*.spl`
   - `src/app/browser/**/*.spl`
   - `src/os/compositor/simple_web_*.spl`
2. **Import Statement Parser (`scan_file`):**
   - Strips `\r`, skips `#` line comments and multi-line `""" ... """` docstrings so historical prose/comments do not trigger false positives, strips trailing `# ...` inline comments on code lines, and matches every `use ...` or `export use ...` statement against `FORBIDDEN_RE`:
     ```text
     (backend_vulkan|backend_metal|backend_cuda|backend_directx|backend_opencl|backend_opengl|backend_rocm|backend_intel|backend_webgpu|backend_qualcomm|sffi_vulkan|sffi_metal|metal_session|metal_resident_2d|gpu_ffi)
     ```
   - Emits deterministic diagnostics in `<path>:<line>: CONCRETE_GPU_BACKEND_IMPORT: <statement>` format.
3. **Layer 2 Core Set Invariant (`check_web_facade`):**
   - Verifies `src/lib/gc_async_mut/gpu/engine2d/web_facade.spl` exists and declares `pub val WEB_2D_CORE_BACKENDS: [text] = ...` containing `"vulkan"`, `"metal"`, `"cpu"`, and `"simd"`.

### 4.3 Allowlist Rules (Explicit and Empty)

- **Allowlist Size:** **`0` entries (explicitly empty).**
- `scripts/audit/simple-web-2d-layer-guard.shs` defines **no path allowlist** and **no inline suppression pragma** for Simple Web -> concrete GPU backend imports.
- Any new GPU capability required by Simple Web MUST be exposed as a backend-agnostic function or struct in `src/lib/gc_async_mut/gpu/engine2d/web_facade.spl` (or `engine2d/{engine,backend}.spl`), backed by `{vulkan, metal, cpu, simd}` dispatch inside Layer 2.

---

## 5. Verification & Acceptance Criteria

A change touching the Simple Web -> Simple 2D boundary is complete only when all five acceptance gates pass:

1. **Layering Guard & POSIX Shell Verification:**
   - `sh -n scripts/audit/simple-web-2d-layer-guard.shs` exits `0` (strict POSIX `sh`, zero bashisms).
   - `sh scripts/audit/simple-web-2d-layer-guard.shs --selftest` exits `0` (all positive, negative, core-backend, and exit-2 fail-closed fixtures pass).
   - `sh scripts/audit/simple-web-2d-layer-guard.shs --working`, `--staged`, and `--repo` all exit `0` with `0` violations across the full Simple Web tree.
2. **Direct Runtime Env/Process Guard:**
   - `sh scripts/audit/direct-env-runtime-guard.shs --working` and `sh scripts/audit/direct-env-runtime-guard.shs --staged` exit `0` (no raw `rt_env_*` or `rt_process_*` calls introduced in `src/app` or `src/lib/gc_async_mut`).
3. **Carbon Versioned Library Packs (`config/build/carbon_lib_packs.sdn`) Minor-Version Bump Check:**
   - Adding or modifying public exports in `src/lib/gc_async_mut/gpu/engine2d/web_facade.spl` or `engine.spl` updates the public interface digest (`iface_digest`) of pack `simple_gc_async_mut` (and any touched lower pack in `config/build/carbon_lib_packs.sdn`).
   - Run `sh scripts/build/build-carbon-libs.shs --check-versions` (or the repository versioning local check) and bump `semver` minor + `abi_minor` on `simple_gc_async_mut` (e.g., `3.70.0` / `abi_minor=70` -> `3.71.0` / `abi_minor=71`) whenever `iface_digest` changes without breaking removals.
4. **`nogc_async_mut` Default Library Tier Alignment:**
   - New shared pure/value contracts, telemetry records, and runtime coordination helpers introduced alongside this boundary should prefer `src/lib/common` (pure immutable contracts) or `src/lib/nogc_async_mut` (the repository's default mutable async library tier) rather than growing unnecessary GC-coupled state.
   - Within the existing `src/lib/gc_async_mut/gpu/{browser_engine,engine2d}` namespaces, all raw `nogc_sync_mut` GPU SFFI bridges (`sffi_vulkan`, `sffi_metal`, etc.) remain strictly encapsulated inside Layer 2 (`engine2d`) and never leak across the Layer 1 boundary.
5. **Zero `E-OPTION-INTO-PLAIN` & Typecheck Regressions (Default `file -> obj` Build Mode):**
   - Pure-Simple typecheck (`bin/release/<triple>/simple check` on `src/lib/gc_async_mut/gpu/engine2d/web_facade.spl`, modified `browser_engine` modules, `src/app/browser`, and `src/os/compositor/simple_web_*`) passes with **zero `E-OPTION-INTO-PLAIN` diagnostics**.
   - Every `Option<T>` returned by backend probes, optional backend fields (`VulkanBackend?`, `MetalBackend?`, `BrowserErrorSurface?`), or `env_get` is explicitly unwrapped via `match`, `if val Some(...)`, or `??` before binding to a plain `T` variable, and all builds run strictly through default `file -> obj` (`simple_build_runner`) without phased debug flags.
