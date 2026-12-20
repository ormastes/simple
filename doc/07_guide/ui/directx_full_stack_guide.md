# DirectX Full-Stack Guide (2D, 3D, Web, Compute, Windowing & Events)

This guide covers using, debugging, and verifying Simple's DirectX 11/12 backend stack across Simple 2D, Simple 3D, Simple Web, GPU compute offload, DXGI swapchain presentation, and Windows event loops.

For non-Windows DXVK testing setup, see [directx_on_linux_setup.md](directx_on_linux_setup.md). For architecture and design details, see [directx_full_stack.md (architecture)](../../04_architecture/directx_full_stack.md) and [directx_full_stack.md (design)](../../05_design/directx_full_stack.md).

## 1. Architecture Overview

| Layer | Owner / Modules | Notes |
|---|---|---|
| **C Runtime (`spl_directx`)** | `src/runtime/directx*`, `src/lib/nogc_sync_mut/gpu/engine2d/sffi_directx.spl`, `sffi_directx3d.spl` | D3D11 compute + 3D (`spl_dx_*`, `spl_dx3d_*`), `d3dcompiler_47.dll` HLSL 5.0 |
| **Compute Offload Parity** | `SimpleGpuProviderAbiV1`, `gpu_lane`, portable/lexical compute | Same contract as Vulkan and Metal |
| **Simple 2D & Web** | `src/lib/gc_async_mut/gpu/engine2d/*directx*`, `src/lib/gc_async_mut/gpu/browser_engine/gpu_web/{layout,text}/` | HLSL CS 5.0 kernels, resident 2D, glyph outline rasterizer, line-break & layout offload |
| **Simple 3D** | Stack A `RhiBackend3D`, Stack B `RenderBackend3D` + `Engine3D` | HLSL 5.0 PBR/shadow/skybox/post-process, column-major instanced draws, per-draw transient CBs |
| **Windowing & Swapchain** | `src/runtime/spl_winit/src/lib.rs`, `src/lib/nogc_sync_mut/ui/gui_renderer.spl` | Win32 `HWND`/`HINSTANCE` (`kind=3`), AppKit `NSView` (`kind=4`), lazy `softbuffer`, pinned DXGI dirty-present |
| **Windows Event Loops** | `src/runtime/runtime_native.c`, `src/compiler_rust/compiler/src/interpreter_event_loop.rs`, `src/lib/nogc_async_mut/io/platform_event.spl` | `WSAPoll`-backed `rt_event_loop_*` for both native and interpreter builds |
| **Hosted Win32 Surface** | `src/runtime/hosted_win32.c`, `src/runtime/hosted/win32.rs`, `ormastes/simple-os` `compositor/hosted_backend_win32.spl` | Raw `HWND` getter + bounded 256-entry drop-oldest event ring (`WM_KEY*`, `WM_CHAR`, `WM_MOUSEWHEEL`, `WM_SIZE`, focus, close) |

## 2. Backend Selection

- **Simple 3D CLI:**
  ```text
  model3d render --backend directx ...
  ```
  Unknown backends fail fast with exit code `2`.
- **Simple Browser (`ormastes/simple-browser`):**
  - `--backend=directx|vulkan|cpu|auto` (`d3d11`, `d3d12`, `dx11`, `dx12` aliases accepted)
  - `SIMPLE_BROWSER_RENDER_LANE=directx|vulkan|live|blink`
  - `browser_render_lane_platform_default()` selects `directx` on Windows; `browser_render_lane_selected()` preserves the `"vulkan"` default when the env var is unset.
  - `Auto` in `interactive_shell.spl` tries `directx -> vulkan -> software` on Windows and preserves `cached_strip_backend` provenance.
- **Simple OS Hosted WM (`ormastes/simple-os`):**
  - `SIMPLE_GUI_BACKEND=directx` or `directx-window` selects `Engine2dCompositorBackend.create_named(w, h, "directx")` and logs the resolved `raster-backend=<name>`.

## 3. Provenance & WARP Filtering

- Only hardware adapters returning `source == "device_readback"` (or direct swapchain present) with matching pixel length may claim `backend == "directx"`.
- Software/WARP adapters (`""`, `"Microsoft Basic Render Driver"`, `"Microsoft Basic Display Adapter"`, anything containing `"warp"`, `"llvmpipe"`, `"lavapipe"`, `"swiftshader"`, `"cpu"`) are rejected by `browser_directx_is_hardware_device_name()` / `browser_vulkan_is_hardware_device_name()` and fail closed to `"software"` with a non-empty reason.
- On non-Windows hosts with DXVK (`"directx-software-emulation"`), `_create_shell_engine()` returns `eng.selected_backend_name` so software emulation is never mislabeled as native `"directx"`.

## 4. Event Handling & Wheel Sign Contract

- `spl_winit` and `winit_sffi` both:
  - Enable `with_any_thread(true)` on Linux (Wayland/X11) and Windows (`EventLoopBuilderExtWindows`).
  - Track per-window modifier bitmasks (`1=Shift, 2=Ctrl, 4=Alt, 8=Meta`) and clear them on `Focused(false)`.
  - Emit `EVENT_TEXT_INPUT = 11` (`winit_sffi` filters C0/DEL in Rust; `spl_winit` filters downstream in `gui_renderer.spl`) and `EVENT_IME_PREEDIT = 12`.
  - Report raw winit `+up` wheel delta via `rt_winit_event_wheel_y_milli`; `host_gui.spl` performs the single flip to canonical `+down`.
- `GuiRenderer` resolves optional `spl_winit` accessors via `DynLib` + `spl_wffi_call_i64` (zero unbacked `extern fn`s in `window_winit.spl`) and falls back to full-frame present on empty, unaligned, or `> 256` dirty rects.

## 5. Verification Commands (Windows)

```powershell
# Event loop WSAPoll selfcheck (two loops, tokens, mode-2 ready==2, deregister, empty wait)
gcc -O2 -Wall src/runtime/test/rt_event_loop_token_selfcheck.c -lws2_32 -o build/sffi/rt_event_loop_token_selfcheck.exe
.\build\sffi\rt_event_loop_token_selfcheck.exe

# Hosted Win32 bounded 256-entry event ring + raw HWND selfcheck
gcc -O2 -Wall src/runtime/hosted_win32.c src/runtime/test/hosted_win32_ring_selfcheck.c -luser32 -lgdi32 -o build/sffi/hosted_win32_ring_selfcheck.exe
.\build\sffi\hosted_win32_ring_selfcheck.exe

# Rust winit_sffi / interpreter_event_loop tests
cargo +stable-x86_64-pc-windows-gnu test --manifest-path src/compiler_rust/Cargo.toml -p simple-compiler --lib interpreter_event_loop
cargo +stable-x86_64-pc-windows-gnu test --manifest-path src/compiler_rust/Cargo.toml -p simple-compiler --lib winit_sffi
cargo +stable-x86_64-pc-windows-gnu test --manifest-path src/runtime/spl_winit/Cargo.toml
```

Hardware verification on AMD Radeon(TM) 8065S Graphics is recorded in [.spipe/directx_full_stack/state.md](../../../.spipe/directx_full_stack/state.md) and [directx_full_stack_spec.md](../../06_spec/03_system/lib/gpu/directx_full_stack_spec.md).
