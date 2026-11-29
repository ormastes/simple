<!-- codex-design -->
# Detail Design: Pure-Simple 2D, DirectX, and Metal Rendering Backends

**Status:** Detailed implementation design (2026-11-29, base `release/1.0.0` at `4ce0b6b68d5`).  
**Architecture Authority:** `doc/04_architecture/ui/engine2d_metal_pure_simple_directx_architecture.md`.

---

## 1. Primitive-by-Primitive Parity & Gap Matrix

Legend: **GPU/SIMD** = native hardware or vectorized path, **SW-Scalar** = pure-Simple scalar path, **SW-Emu** = `backend_emu.spl` helper, **CPU-Fallback** = GPU backend falls back to CPU mirror (poisons GPU-only/native receipt), **Missing** = not implemented on that target.

| Primitive / Capability | Pure-Simple 2D (`SoftwareBackend` / `TinySoftware2D`) | Metal (`MetalBackend` + MSL) | DirectX (`DirectXBackend` + `runtime_directx_core.c`) | Target Closing Action |
|---|---|---|---|---|
| **Clear** | **SIMD/Span**: `_fill_span` (`Tiny`), `sw_fill_rect_rows` + `KERNEL_OP_FILL_CONST` (`Software`) | **GPU**: `kernel_clear` | **GPU (3-op only)**: `ClearRenderTargetView` (`RT_DX11_OP_CLEAR=1`) | Keep; move DX to persistent `DirectXSession` |
| **Filled Rect** | **SIMD/Span**: `fill_clipped` (`Tiny`), `sw_fill_rect_rows` (`Software`) | **GPU**: `kernel_draw_rect_filled` | **GPU (3-op only)**: `ClearView` (`RT_DX11_OP_RECT=2`) | Add HLSL `cs_draw_rect_filled` (supports alpha blend + clip) |
| **Rect Outline / Thick** | **Span**: 4 edges (`Tiny` `BORDER_RECT`), `draw_rect` / `emu_draw_rect_thick` (`Software`) | **GPU (1px)** / **CPU-Fallback (thick)**: `kernel_draw_rect_outline` / `draw_rect_thick` | **CPU-Fallback** (poisons receipt) | Add HLSL `cs_draw_rect_outline`; add `thickness` param to MSL & HLSL |
| **Rounded Rect Fill** | **SW-Emu**: `emu_draw_rounded_rect` (`Software`); **Missing** (`Tiny`) | **GPU**: `kernel_draw_rounded_rect` | **CPU-Fallback** (poisons receipt) | Add 8.8 AA SDF rounded-rect span emitter (PS2D) + HLSL `cs_draw_rounded_rect` |
| **Rounded Rect Outline** | **SW-Emu**: `emu_draw_rounded_rect_outline` (`Software`); **Missing** (`Tiny`) | **GPU**: `kernel_draw_rounded_rect_outline` | **CPU-Fallback** (poisons receipt) | Add HLSL `cs_draw_rounded_rect_outline` matching MSL SDF thickness |
| **Circle / Circle Thick** | **SW-Emu**: midpoint / AA (`Software`); **Missing** (`Tiny`) | **GPU (1px/fill)** / **CPU-Fallback (thick)** | **CPU-Fallback** (poisons receipt) | Add HLSL `cs_draw_circle` (filled + thick outline) & MSL thickness |
| **Line / Polyline / Bezier** | **SW-Scalar/Emu**: Bresenham + thick (`Software`); **Missing** (`Tiny`) | **GPU (line)** / **CPU-Fallback (polyline/bezier)** | **CPU-Fallback** (poisons receipt) | Add HLSL `cs_draw_line`; keep polyline/bezier tessellated via shared draw command batch |
| **Triangle Filled / Outline** | **SW-Scalar/Emu** (`Software`); **Missing** (`Tiny`) | **GPU (filled)** / **CPU-Fallback (outline)** | **CPU-Fallback** (poisons receipt) | Add HLSL `cs_draw_triangle_filled` |
| **Linear Gradient (V/H)** | **SW-Scalar**: per-row `lerp_color` (`Software`); **Missing** (`Tiny`) | **GPU (V)** / **CPU-Fallback (H)** (`draw_gradient_rect_h`) | **CPU-Fallback** (poisons receipt) | Add `dir` flag to MSL & HLSL `cs_draw_gradient_rect`; SIMD row lerp in PS2D |
| **Radial Gradient** | **SW-Emu**: `emu_draw_radial_gradient` (`Software`); **Missing** (`Tiny`) | **CPU-Fallback** (even in `gpu_only`) | **CPU-Fallback** (poisons receipt) | Add MSL & HLSL `cs_draw_radial_gradient` using `radial_gradient_device_tables` |
| **Image Blit (Opaque)** | **SIMD/Span**: `copy_span` / `BLIT_ARGB` | **GPU**: `kernel_blit_image` + `spl_gpu_transfer` | **GPU (3-op only)**: `UpdateSubresource` (`0xFF` alpha only) | Keep fast path; lift persistent staging buffer in `DirectXSession` |
| **Image Blend / Scaled / Transform** | **SIMD/Scalar**: `simd_isa_src_over_image`, `draw_image_scaled`, `emu_draw_image_transform` | **GPU (`draw_image_blend_checked`)** / **CPU-Fallback (`scaled`, `transform`)** | **CPU-Fallback** (poisons receipt) | Add HLSL `cs_composite_image`; add bilinear/nearest scaled + affine transform kernels in MSL & HLSL |
| **Text / Font Atlas** | **SW-Scalar**: 5x7 `draw_text` + `FontRenderer` (`Tiny` `GLYPH_MONO`) | **GPU**: `kernel_glyph_atlas_blit` + `kernel_font_atlas_composite_packed` (plus CPU-staged `draw_text_hires`) | **CPU-Fallback** (`TODO(P2,gpu)`) | Implement HLSL `FONT_ATLAS_COMPOSITE_HLSL` packed twin + `DirectXBackend.draw_font_batch`; SIMD `mask_src_over` in PS2D |
| **Box/Gaussian Blur (`draw_blur_rect`)** | **SW-Scalar**: separable bounded blur (`SoftwareBackend.draw_blur_rect`) | **CPU-Fallback** (`draw_blur_rect` reads back framebuffer!) | **CPU-Fallback** (poisons receipt) | Add 2-pass separable blur compute kernels in MSL & HLSL; reuse per-backend scratch arenas in PS2D |
| **Drop Shadow (`draw_shadow_rect`)** | **SW-Emu**: `emu_draw_shadow_rect` | **CPU-Fallback** (even in `gpu_only`) | **CPU-Fallback** (poisons receipt) | Compose rounded-rect SDF + separable blur in MSL & HLSL |
| **Clip Rect & Alpha Mask** | **SW-Scalar**: rect clip + `mask_buf` (`Software`); clip stack (`Tiny`) | **GPU (rect clip)** / **CPU-Fallback (`set_mask`)** | **CPU-Fallback** (poisons receipt) | Bind `ClipParams` cbuffer in all HLSL kernels; add 8-bit `mask_buf` SRV support to MSL & HLSL |
| **Liquid Glass Material (`draw_ir_apply_glass_material`)** | **SW-Scalar**: `draw_ir_glass_material.spl` (`cpu-scalar-glass-v1`) | **GPU**: `kernel_glass_snapshot` + `kernel_glass_material` (`gpu_only` only) | **Missing** (no `engine2d_glass_execution_directx` or HLSL kernel) | Add `cs_glass_snapshot` + `cs_glass_material` HLSL kernels + `engine2d_glass_execution_directx`; reuse arenas + SIMD spans in PS2D |
| **Window Swapchain Present** | **CPU Staging**: `GuiRenderer` / `window_winit` softbuffer staging | **CPU-Readback -> `winit_present_rgba` Staging** (no `CAMetalLayer`) | **Missing on Windows** (`dxvk` Linux stub only) | Add `CAMetalLayer` drawable blit (Metal) and `IDXGISwapChain1` + `DXGI_PRESENT` (DirectX) |
| **Async / Offscreen Readback** | **Direct**: `read_pixels_with_source` (`software`) | **GPU**: `metal_sffi_buffer_download` (`device_readback`) | **Sync Staging**: `rt_directx_execute_readback_checked` + `rt_directx_submission_*` | Add persistent offscreen `DirectXDrawIrRenderTarget` + non-blocking staging ring |

---

## 2. DirectX Backend Detail Design (Windows `gnu` & `msvc`)

### 2.1 Sibling-Cdylib + COM Boundary (`src/runtime/spl_directx/`)

To stay compatible with both `llvm-mingw` UCRT (`x86_64/aarch64-pc-windows-gnu`) and `msvc` without requiring MSVC-only C++ / WinRT headers, and without bloating the `P3` host compiler binary:

1. **Single Unambiguous Dynlib Boundary (`DynLib.load_checked` + `spl_wffi_call_i64`):**
   - Compile `src/runtime/spl_directx/spl_directx.c` as a pure C11 (`#define COBJMACROS`, `#define CINTERFACE`) sibling cdylib `build/sffi/spl_directx.dll` (and packaged for `P4a`/`P4b` under `lib/simple/<triple>/spl_directx.dll` with `<artifact>.lib.sdn` sidecar metadata, matching `doc/05_design/compiler/lib_dylib_versioning.md` and `backend_dynamic_plugin_build_groups.md`).
   - Load `spl_directx.dll` exclusively via `DynLib.load_checked` + cached `spl_wffi_call_i64` (the same sibling-cdylib pattern used by `GuiRenderer` in `gui_renderer.spl`). We deliberately do **not** route DirectX compute/swapchain operations through `SimpleGpuProviderAbiV1` (`src/runtime/simple_gpu_provider_abi_v1.h`, fixed 120-byte struct lacking shader-compile, compute-dispatch, and `HWND` swapchain slots).
   - Load Windows system DLLs dynamically inside `spl_dx_init()` via `LoadLibraryW` + `GetProcAddress`:
     - `d3d11.dll` (`D3D11CreateDevice`) — Tier-1 baseline on Windows 10/11 & Wine/DXVK.
     - `dxgi.dll` (`CreateDXGIFactory1` / `CreateDXGIFactory2`) — adapter LUID enumeration, WARP/Basic rejection (`VendorId == 0x1414 && (DeviceId == 0x008c || DeviceId == 0x008d)`), and `CreateSwapChainForHwnd`.
     - `d3dcompiler_47.dll` (`D3DCompile`) — runtime HLSL CS 5.0 compilation with SHA-256 memory/disk bytecode cache (mirroring `metal_sffi_compile_shader`).
     - Optional `d3d12.dll` (`D3D12CreateDevice`) + `d2d1.dll` — probed opportunistically for future D3D12/Direct2D paths without making D3D12 mandatory for baseline startup.
   - Preserve `src/runtime/runtime_directx_core.c` (`rt_directx_execute_readback_checked`, `rt_directx_submission_*`) so existing seed/selfcheck contracts (`directx_core_replay_selfcheck.c`, `directx_submission_twins.rs`) stay green while `DirectXBackend` migrates onto `spl_directx.dll`.

2. **Persistent `DirectXSession` C-ABI Surface (`spl_directx.h`):**
   - **Session/Device:** `spl_dx_init()`, `spl_dx_adapter_count()`, `spl_dx_create_device(adapter_idx) -> handle`, `spl_dx_device_identity(dev) -> i64` (FNV-1a-64 of `VendorId/DeviceId/SubSysId/Revision/AdapterLuid`), `spl_dx_destroy_device(dev)`, `spl_dx_last_error() -> ptr`.
   - **Resources & Buffers:** `spl_dx_alloc_rw_buffer(dev, byte_len) -> buf_handle` (`D3D11_BIND_UNORDERED_ACCESS | D3D11_BIND_SHADER_RESOURCE`), `spl_dx_upload_buffer(dev, buf, host_ptr, byte_len)`, `spl_dx_download_buffer(dev, buf, host_ptr, byte_len)`, `spl_dx_free_buffer(buf)`.
   - **Shaders & Pipelines:** `spl_dx_compile_cs(dev, hlsl_ptr, hlsl_len, entry_ptr) -> cs_handle`, `spl_dx_destroy_cs(cs)`, `spl_dx_dispatch_cs(dev, cs, buf0, buf1, buf2, buf3, cbuf_ptr, cbuf_len, gx, gy, gz)`.
   - **Command Batching & Fences:** `spl_dx_begin_batch(dev) -> batch`, `spl_dx_batch_dispatch(batch, ...)`, `spl_dx_submit_batch(batch) -> submission_id`, `spl_dx_poll_submission(submission_id) -> phase` (integrated with `DirectXSubmissionReceipt`), `spl_dx_wait_submission(submission_id)`, `spl_dx_retire_submission(submission_id)`.
   - **DXGI Swapchain (`HWND`):** `spl_dx_create_swapchain_hwnd(dev, hwnd, w, h) -> sc_handle`, `spl_dx_resize_swapchain(sc, w, h)`, `spl_dx_present_buffer(sc, buf, w, h, vsync) -> status`, `spl_dx_destroy_swapchain(sc)`.

### 2.2 HLSL Compute Kernels (`backend_directx_hlsl.spl`)

Mirror `src/lib/gc_async_mut/gpu/engine2d/backend_metal_msl.spl` 1:1 in HLSL Compute Shader 5.0 (`[numthreads(8, 8, 1)]` / `[numthreads(64, 1, 1)]`) operating on `RWStructuredBuffer<uint> fb : register(u0)` (packed ARGB8888) and identical `cbuffer` layouts + `blend_rule` (Chrome 159 straight-alpha integer formula):

- **Core Kernels:** `cs_clear`, `cs_draw_rect_filled`, `cs_draw_rect_outline`, `cs_draw_line`, `cs_draw_circle`, `cs_draw_rounded_rect`, `cs_draw_rounded_rect_outline`, `cs_draw_triangle_filled`, `cs_draw_gradient_rect` (both vertical & horizontal), `cs_draw_radial_gradient`, `cs_blit_image`, `cs_composite_image`, `cs_image_scaled_affine`.
- **Blur & Glass Kernels:** `cs_blur_horizontal`, `cs_blur_vertical`, `cs_glass_snapshot`, `cs_glass_material` (using identical `_glass_clamp`, `_glass_radius`, `_glass_saturate`, `_glass_blend_over` integer arithmetic as `draw_ir_glass_material.spl` and `kernel_glass_material`).
- **Font Composite Kernel:** `FONT_ATLAS_COMPOSITE_HLSL` (`cs_font_atlas_composite_packed`) matching `font_atlas_composite_metal_packed_source()` so `DirectXBackend.draw_font_batch` executes packed glyph batches in **one GPU dispatch per frame** instead of poisoning native receipts.

### 2.3 Simple-Side DirectX Wiring

- **`src/lib/nogc_sync_mut/gpu/engine2d/backend_session.spl`:** Add `ComputeSessionKind.directx()` and `ComputeSessionKind.software()`.
- **`src/lib/gc_async_mut/gpu/engine2d/directx_session.spl`:** `DirectXSession` mirroring `MetalSession` (`create`, `init`, `retain`, `release`, `is_valid`, cached HLSL `cs_*` handles, `ref_count`, `generation`, `last_error`).
- **`src/lib/gc_async_mut/gpu/engine2d/backend_directx.spl`:** Replace the 3-op-only `native_words` recorder with `DirectXSession` + batch command buffer dispatch + persistent device `d_framebuffer` + `gpu_only` mode + `draw_font_batch` + `draw_ir_apply_glass_material_device`. Keep `SoftwareBackend` mirror ONLY when explicitly non-`gpu_only` or when an optional pipeline fails to compile (recording `cpu_composite_reason` honestly).
- **`src/lib/gc_async_mut/gpu/engine2d/draw_ir_target_directx.spl`:** `DirectXDrawIrRenderTarget with DrawIrRenderTarget` (mirrors `MetalDrawIrRenderTarget`).
- **`src/lib/gc_async_mut/gpu/engine2d/draw_ir_glass_material.spl`:** Add `engine2d_glass_execution_directx(backend_handle: i64, device_identity: i64) -> Engine2dGlassExecutionResult` (`execution_target: "directx-device-glass-v1"`).
- **`src/lib/gc_async_mut/gpu/engine2d/engine.spl`:** Add `directx_backend: DirectXBackend?` field and typed arms in `Engine2D.shutdown()`, `draw_ir_apply_glass_material`, `engine2d_shutdown_has_typed_route` (`"directx"`).

---

## 3. Metal Presentation & Extended Kernel Parity (macOS)

1. **`CAMetalLayer` Direct Presentation (`metal_sffi.spl` + `window_winit.spl` / `gui_renderer.spl`):**
   - Extend `metal_sffi.spl` + native runtime bridge with `rt_metal_attach_layer(device, ns_view_handle, w, h) -> layer_handle`, `rt_metal_resize_layer(layer, w, h)`, `rt_metal_present_buffer(layer, queue, d_framebuffer, w, h) -> bool`, `rt_metal_detach_layer(layer)`.
   - Inside `present_buffer`: obtain `nextDrawable`, encode a `MTLBlitCommandEncoder` (or fullscreen compute/fragment pass) copying `d_framebuffer` (`BGRA8Unorm` / `ARGB` swizzle) directly to `drawable.texture`, commit, and `presentDrawable`. Zero CPU readback on live GUI frames!
   - Wire `GuiRenderer.native_view_handle() -> i64` (resolving `rt_winit_window_surface_window`, which `src/lib/nogc_sync_mut/io/window_winit.spl:92` already exposes) so both `window_winit` callers (including `app.llm_caret.gui_metal`) and `GuiRenderer` consumers present directly without `_caret_metal_pack` or CPU staging copies.
2. **Close `gpu_only` Extended Primitive Fallbacks:**
   - Add MSL compute kernels for `kernel_draw_gradient_rect_h`, `kernel_draw_radial_gradient`, `kernel_draw_blur_h` / `kernel_draw_blur_v`, `kernel_draw_shadow_rect`, `kernel_draw_image_scaled_affine`, and 8-bit `mask_buf` binding so Liquid Glass UI frames never trigger `_begin_gpu_only_cpu_composite()` readback-and-reupload stalls.
3. **`MetalDrawIrRenderTarget` Completion:**
   - Implement `draw_ir_font_evidence()` returning `DrawIrTargetFontEvidence` from `MetalFontBackendState` receipts.
   - Route `draw_image_scaled_blend` through the new MSL scaled-composite kernel when `gpu_only` is active.

---

## 4. Pure-Simple 2D Optimization & Completeness Design

1. **`SoftwareDrawIrRenderTarget` (`src/lib/gc_async_mut/gpu/engine2d/draw_ir_target_software.spl`):**
   - Direct `DrawIrRenderTarget` adapter over `SoftwareBackend` + `FontRenderer` + `engine2d_draw_ir_glass_material_pixels()` (`engine2d_glass_execution_cpu()`), enabling headless/SimpleOS/`P3` callers to execute `DrawIrComposition` without instantiating GPU backend closures.
2. **Tile-Binned Batching & Zero-Allocation Frame Arenas:**
   - Extend `SoftwareBackend`'s `64x64` `TILE_SIZE` grid (`tiles_x * tiles_y`) from passive dirty tracking to an active **tile-binned command list** consuming `Prepared2DBatch` / `Prepared2DPlan` (`ui_scene_prepared2d.spl` + `ui_scene_prepared2d_build.spl`).
   - Only tiles intersecting `dirty_upload` / damaged bounds rasterize; untouched tiles keep cached pixels (`read_pixels_damaged` already supports partial reads).
   - Replace per-call `[0; span]` heap allocations in `SoftwareBackend.draw_blur_rect` (`hr`, `hg`, `hb`, `ha` scratch planes) and `draw_ir_glass_material.spl` (`_glass_horizontal_blur`) with reusable scratch arenas grown only when `span > capacity`.
3. **Fixed-Point AA Rounded-Rect & SDF Kernels:**
   - Add an 8.8 fixed-point scanline span emitter for `draw_rounded_rect` and `draw_rounded_rect_outline` in `SoftwareBackend` that emits contiguous interior spans via `KERNEL_OP_FILL_CONST` / `KERNEL_OP_SRC_OVER_CONST` and computes per-pixel alpha only on the 4 corner arcs (`radius * radius` bounding boxes), cutting rounded-rect rasterization cost while preserving bit-exactness with `scalar_oracle`.
4. **SIMD `mask_src_over` & Glyph-Atlas Blit (`simd_isa_provider.spl` + `runtime_simd_dispatch.c`):**
   - Implement `rt_engine2d_simd_mask_src_over_u32` (AVX2/SSE2/NEON) in `src/runtime/runtime_simd_dispatch.c` matching `oracle_modulate_alpha` + `oracle_src_over` bit-for-bit, wire it into `simd_isa_mask_src_over` (`simd_isa_provider.spl`), and reuse the already-present `_kernel_probe_mask_src_over_bucket` + `ensure_kernel_table()` honest timing gate in `backend_software.spl` (no edits needed in `backend_software.spl` for the probe itself).
   - Route `FontRenderer` (`src/lib/nogc_sync_mut/text_layout/font_renderer.spl`) glyph-atlas alpha blits and `SoftwareDrawIrRenderTarget` / `Engine2D` (`_draw_font_batch_cpu_suffix`) through `SpanOpBatch` (`KERNEL_OP_MASK_SRC_OVER`) so Pure-Simple text rendering gets vectorized throughput automatically.
5. **TinySoftware2D & SimpleOS Baremetal Parity:**
   - Add `TINY_DRAW_FILL_ROUNDED_RECT` and `TINY_DRAW_BLIT_ALPHA_ARGB` opcodes (gated by a new capability bit `TINY_2D_CAP_ALPHA_V2`) to `std.tiny.draw.opcode` / `TinySoftware2D` while preserving `TINY_2D_CAP_SOFTWARE_V1` bit-exactness for legacy tiny streams.
   - Ensure `BaremetalBackend` (`backend_baremetal.spl`) and `SoftwareDrawIrRenderTarget` share the same `scalar_oracle` / fixed-point span helpers so SimpleOS UI frames match desktop Pure-Simple 2D output pixel-for-pixel.
