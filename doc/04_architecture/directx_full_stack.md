# Architecture: DirectX Full Stack (`directx_full_stack`)

## 1. Shared Device & Swapchain Topology
`spl_directx.dll` owns the canonical `ID3D11Device` / `ID3D11DeviceContext` / `IDXGIFactory2` session handle (`dev_h`).
Both **DirectX 2D** (`DirectXBackend` / `DirectXSession`), **DirectX 3D** (`DirectXRenderBackend3D` / `DirectXBackend3D`), **DirectX Simple Web** (`BrowserRenderer` / `gpu_web`), and **DirectX Compute** (`dx_compute` / `gpu_lane`) share the same device handle:
- Eliminates redundant device creation and cross-device resource copies.
- Enables zero-copy DXGI `IDXGISwapChain1::Present1` composition where 3D viewports, Web DrawIR layers, and 2D UI overlays present through a single Win32 `HWND` returned by `spl_winit::rt_winit_window_surface_window`.

## 2. Unified Interface Layering (2D / 3D / Compute)
- `src/lib/common/gpu/backend_contract.spl`: Single source of truth for `GpuBackendKind`, `GpuTextureFormat`, `GpuShaderFormat`, `GpuBackendStatus`, `GpuReadbackResult`, and `argb_u32_to_rgba8` / `rgba8_to_argb_u32`.
- Trait disambiguation:
  - Stack A low-level 3D RHI (`src/lib/nogc_async_mut/engine/render/backend3d.spl`): `RhiBackend3D` (+ `draw_indexed_instanced`, `read_pixels`, `resize`, `flush`, `destroy_*`).
  - Stack B high-level 3D facade (`src/lib/gc_async_mut/gpu/engine3d/backend.spl`): `RenderBackend3D` (unchanged leaf name so no collision with Stack A).
  - 2D Session (`src/lib/nogc_sync_mut/gpu/engine2d/backend_session.spl`): canonical `ComputeSession` + `DirectXSession`; `gc_async_mut/gpu/engine2d/backend_session.spl` re-exports instead of duplicating `trait ComputeSession`.
  - 2D RenderBackend (`nogc_async_mut` synced with `gc_async_mut` + `resize`/`flush`/`begin_frame`/`end_frame`).
- Tier purity: `nogc_sync_mut` never imports `gc_async_mut`; `vulkan_backend3d.spl` lives under `nogc_async_mut`; `sffi_dispatch3d` delegates to shared `sffi_dispatch`.

## 3. Event Pipeline Architecture
```
Win32 OS / Winit / IOCP WSAPoll
   -> spl_winit (non-blocking pump_once(0), full mods, Ime::Preedit/Commit, Win32 HWND, lazy softbuffer)
   -> GuiRenderer / winit_sffi / HostedWin32Backend
   -> HostInputEvent (canonical button 0/1/2, wheel +down, UTF-8 text, resize, DPI, focus)
   -> Engine2D/Engine3D InputManager + ui.{browser,chromium,web} bridges + UISession caret/clipboard
```
