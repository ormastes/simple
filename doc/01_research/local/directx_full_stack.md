# Local Research: DirectX Full Stack (2D, 3D, Web, Compute Offload, Unified Interfaces & Events)

**Date:** 2026-12-19
**Branch Baseline:** `origin/release/1.0.0` (`7ee31e64a12`)
**Host Hardware:** Windows x86_64, AMD Radeon(TM) 8065S Graphics (`d3d11.dll`, `d3d12.dll`, `dxgi.dll`, `d3dcompiler_47.dll`; no `dxc.exe`/`dxcompiler.dll`), llvm-mingw Clang 23.1.2 + xwin MSVC SDK 10.0.26100.

## 1. DirectX Runtime & SFFI Findings (`src/runtime/spl_directx/`, `src/runtime/runtime_directx_core.c`)
- Two disconnected D3D11 C implementations exist:
  1. `src/runtime/spl_directx/{spl_directx.h, spl_directx.c, spl_directx_linux_dxvk.c, spl_directx_selftest.c}` (42 `spl_dx_*` symbols in `spl_directx.dll`).
  2. `src/runtime/runtime_directx_core.c` (18 `rt_directx_*` symbols compiled into the core runtime with Rust twins in `src/compiler_rust/runtime/src/directx_submission_twins.rs`).
- Critical bugs identified:
  - `spl_dx_begin_batch(dev_h)` returns `1` on Windows (`dev->in_batch` unused) whereas `sffi_directx.spl:711-720` and `spl_directx_linux_dxvk.c` expect `dev_h`, causing `submit_batch` to fail on Windows (`"submit_batch: invalid device"`).
  - `runtime_directx_core.c` creates and destroys a throwaway `ID3D11Device` per `rt_directx_create_fence` / `rt_directx_create_timestamp_query` call; `sffi_directx.spl:1032-1049` routes `directx_*_fence` to `rt_directx_*_fence` instead of `dx_sffi_*_fence(dev)`.
  - `src/compiler_rust/compiler/src/codegen/runtime_symbols.rs` & `src/compiler_rust/runtime/src/runtime_sffi.rs` register only 2 of 18 `rt_directx_*` symbols.
  - `sffi_directx.spl:192` (`_DX_FP_LAST_ERROR`) resolves nonexistent `"spl_dx_last_error"` (actual export is `"spl_dx_last_error_into"`), and `_dx_lib_candidates()` lacks `SIMPLE_LIB` / executable-dir lookup.
  - `spl_directx_linux_dxvk.c` stubs compute compilation/dispatch and allocates `BUFFER_RAW` instead of `BUFFER_STRUCTURED`; lacks `spl_dx_load_cs_dxbc`.
  - DXGI swapchain functions (`spl_dx_create_swapchain_hwnd`, `resize`, `present_buffer`, `destroy`) have zero callers in Simple and lack `Present1` dirty rects & waitable swapchain latency objects.
  - Fences spin-poll `D3D11_QUERY_EVENT` with `Sleep(0)` instead of `ID3D11Device5`/`ID3D11Fence` OS waitable events when Feature Level 11.1+ is present.
  - `scripts/build/build_spl_directx.shs` looks for hardcoded `llvm-mingw-20260908` instead of auto-detecting `llvm-mingw-*` under `$HOME/.simple/toolchains/`.

## 2. DirectX 2D Findings (`src/lib/gc_async_mut/gpu/engine2d/`)
- `backend_probe.spl:185-295` omits `BACKEND_DIRECTX` completely (`StrictBackendFactory.create_backend("directx")` returns `Unavailable`).
- `auto_lane.spl:64-82,123-145` hardcodes `"vulkan"` despite `engine2d_auto_gpu_lane_for_platform("windows") == "directx"`.
- `engine.spl` probes 4 non-native lanes before `"directx"`, misroutes `draw_ir_composite_device_milli` to `draw_css_group_restore_device`, omits `clear(0x00000000u32)` in `create_shared_directx_offscreen`, and returns `false`/`None` for DirectX in `finalize_compute_frame_no_readback()`, `present_window_device()`, and `draw_ir_font_evidence()`.
- Top performance bottlenecks: eager 33.2 MB/4K `SoftwareBackend` mirror allocation, lack of translucent/rounded-rect batching and back-to-front early-out, `[numthreads(1,1,1)]` `cs_line`, triple-copy readback + exact-size staging cache + 64 KB upload ring, standalone font dispatches breaking packed-frame coalescing, mid-frame flushes + clip/mask bailouts in `draw_css_group_restore_device`/`shadow`/`glass`, 1-pass O(r^2) `cs_blur_rect`, linear image cache lookup, and missing HLSL shaders (outline glyph raster, resident 2D, `indexed_fill`, `image_transform`, `rect_blend_mode`, 5x7 font atlas).

## 3. DirectX 3D & 2D/3D Interface Consistency Findings
- Zero DirectX/HLSL support exists across `engine/render/` (Stack A) and `gpu/engine3d/` (Stack B).
- Leaf-name trait collisions:
  1. Both `src/lib/nogc_async_mut/engine/render/backend3d.spl` and `src/lib/gc_async_mut/gpu/engine3d/backend.spl` declare `trait RenderBackend3D` (~16 source files + 7 test files in Stack A vs ~25+ files in Stack B).
  2. Both `src/lib/nogc_sync_mut/gpu/engine2d/backend_session.spl` and `src/lib/gc_async_mut/gpu/engine2d/backend_session.spl` declare `trait ComputeSession` (Stack `gc` copy has 0 implementers).
- Tier & interface drift:
  - `nogc_async_mut/gpu/engine2d/backend.spl::RenderBackend` lacks 4 damage/region readback methods from `gc_async_mut`.
  - `gpu_lighting3d.spl` (`LIGHT_KIND_POINT=0, DIRECTIONAL=1`) is inverted vs `types3d.spl` (`LIGHT_DIRECTIONAL=0, POINT=1`).
  - Missing unified `common/gpu/backend_contract.spl`, missing `resize`/`flush`/`begin_frame`/`end_frame` lifecycle uniformity, missing `draw_indexed_instanced` / `read_pixels` / `destroy_*` on Stack A `RhiBackend3D`, `vulkan_backend3d.spl` tier inversion (`nogc_sync_mut`), `nogc_sync_mut/engine/render/gpu_bridge.spl` importing `gc_async_mut`, and copy-pasted `sffi_dispatch3d.spl`.

## 4. DirectX Simple Web Findings (`src/lib/gc_async_mut/gpu/browser_engine/`, `src/app/browser/`)
- `BrowserRenderer.create_with_backend` (`browser_renderer.spl:94-110`) rejects `"directx"`, breaking `browser_engine2d_bridge.spl` and `backend_screenshot_capture.spl` on Windows.
- `simple_web_html_engine2d_presenter.spl:529-581` omits `engine.directx_backend` health checks and unconditionally calls `vulkan_discard_stale_pending_compute()`.
- `simple_web_html_layout_renderer_paint_tiles_gpu.spl:204,402,535` hardcodes `engine.vulkan_cpu_fallback_reason()`.
- `draw_ir_adv.spl:4483-4557,5820-5869` gates pooled offscreen surfaces and zero-readback embedded composites to Vulkan/`cuda_vulkan` only.
- `gpu_web/layout/` (`manager.spl`) and `gpu_web/text/` lack `directx_execution_port.spl` and `directx_line_break.spl`; `src/lib/common/gpu/` lacks `directx_2d_web_gui_offload_contract.spl`; `src/app/browser/` (`interactive_shell.spl`, `render_lane.spl`, `agent_steps_runner.spl`) defaults `Auto` to Vulkan instead of platform GPU lane.

## 5. GPU Compute Offload & Unified Operation Interface Findings
- `spl_directx` supports only 1 UAV + 2 SRVs + `gz=1`; lacks `spl_dx_dispatch_compute`, `spl_dx_alloc_raw_buffer`, `spl_dx_load_cs_dxbc`, `spl_dx_uav_barrier`, `spl_dx_wait_idle`, `spl_dx_wait_fence_ns`, device info queries, and `SimpleGpuProviderAbiV1` (`SIMPLE_GPU_BACKEND_DIRECTX = 8u`).
- `src/app/gpu_lane/` has zero DirectX SVM-G files (`svmg_directx_kernel.hlsl`, `directx_lane_session.spl`, `directx_vm_executor.spl`).
- `gc_async_mut/gpu/directx/dx_compute.spl`, compiler portable/algorithm HLSL compute targets, and `src/runtime/providers/directx/lexical_directx_*` are absent.
- 7 backend enums lack `DirectX`; `Context.new` & `memory.spl` diverge between `nogc_sync_mut` and `nogc_async_mut`; `shader_cache.spl` hardcodes `/tmp`; `gpu_runnable_scan.spl` fails to whitelist `dx_sffi_*`, `directx_*`, `metal_*`.

## 6. Event Handling & Win32/DirectX Windowing Findings
- `spl_winit` (`src/runtime/spl_winit/src/lib.rs`) returns `0` for `HWND` on `RawWindowHandle::Win32`, eagerly attaches `softbuffer::Surface`, drops Ctrl/Alt/Meta modifiers, drops `Ime::Preedit`, loses wheel cursor coordinates, lacks resize/scale accessors, and sleeps `pump_once(1)` per poll call.
- `GuiRenderer` (`src/lib/nogc_sync_mut/ui/gui_renderer.spl`) strips non-ASCII UTF-8 bytes in `GUI_EVT_TEXT_INPUT`, truncates to 64 bytes, and lacks `"directx"` DXGI swapchain integration.
- `winit_sffi_thread.rs` lacks `with_any_thread(true)` on Windows; `rt_event_loop_poll` returns 0 on Windows; `hosted_win32.c` drops earlier messages and payloads; `window_sffi.spl` drops SDL2 `windowevent`/`textinput`; `model3d` has no interactive window loop; `ui.browser`/`ui.chromium`/`ui.web` have scancode, `(button - 1)`, and wheel-as-Focus bugs; `UISession._clipboard_paste_focused` replaces whole field text instead of inserting at caret; `common/ui/event.spl` recomputes layout on every pointer move and passes `[]` on pointer up.
