# Detail Design: DirectX Full Stack (`directx_full_stack`)

## 1. C ABI Extensions (`src/runtime/spl_directx/spl_directx.h` & `spl_directx.c`)
- **Batch Fix:** `spl_dx_begin_batch(dev_h)` validates `dev_h`, sets `dev->in_batch = 1`, returns `dev_h`. `spl_dx_submit_batch(dev_h)` validates `dev_h` cleanly.
- **Metadata & Waitable Fence:** `spl_dx_device_name_into`, `spl_dx_driver_identity_into`, `spl_dx_device_memory_bytes`, `spl_dx_device_feature_level`, `spl_dx_wait_idle`, `spl_dx_wait_fence_ns`. Uses `ID3D11Device5::CreateFence` + `SetEventOnCompletion` + `WaitForSingleObject` on FL 11.1+ with `D3D11_QUERY_EVENT` fallback.
- **Generic Compute & DXBC:** `spl_dx_alloc_raw_buffer`, `spl_dx_load_cs_dxbc`, `spl_dx_dispatch_compute(dev, cs, uav_ptr, uav_count, srv_ptr, srv_count, cbuf_ptr, cbuf_bytes, gx, gy, gz)` (up to 8 UAVs, 16 SRVs, 3D threadgroups), `spl_dx_uav_barrier`.
- **Transfer & Present:** `>=` bucket staging cache, 4 MB upload ring + `spl_dx_reset_frame_ring`, `spl_dx_download_region_u32`, `spl_dx_present_buffer_dirty` (`IDXGISwapChain1::Present1`).
- **3D C ABI (`spl_dx3d_*`):** Typed VB/IB/CB buffers, Texture2D/Cube/Depth/HDR/MSAA + Samplers, VS/PS 5.0 compilation + InputLayout + Raster/Depth/Blend pipeline objects, RenderTarget FBOs, packed `spl_dx3d_execute_command_stream` (opcodes 1..14 including `DRAW_INDEXED_INSTANCED`), `spl_dx3d_readback_texture`, `spl_dx3d_present_texture`.
- **Provider ABI:** `simple_gpu_provider_v1_entry` returning `SIMPLE_GPU_BACKEND_DIRECTX = 8u`.

## 2. HLSL 5.0 Shader Layout (`backend_directx_hlsl.spl` & `backend_directx3d_hlsl.spl`)
- **2D Slots:** Reconcile `DX_HLSL_RASTER_SLOT_COUNT` to cover all 2D slots including `cs_rect_batch` (back-to-front + translucent), `cs_line` (`[numthreads(64,1,1)]`), 2-pass separable `groupshared` `cs_blur_rect`, analytical shadow, mask-aware `cs_css_group_restore`/`cs_glass_material`, `cs_pack_region`, `indexed_fill`, `image_transform`, `rect_blend_mode`, `draw_rounded_rect_outline`, 5x7 font atlas, curve-coverage glyph outline raster, and resident 2D FNV-1a verification.
- **3D Shaders:** PBR Metallic-Roughness (canonical `LIGHT_KIND_DIRECTIONAL=0, POINT=1, SPOT=2`), Shadow Depth + PCF, Skybox Cubemap, HDR Bloom + ACES + FXAA, Instanced vertex transform (`SV_InstanceID`).

## 3. Web Compute & Windowing Layouts
- **`gpu_web` Layout:** 52B box input / 20B box output / 28B overflow output HLSL CS 5.0 kernels (`directx_execution_port.spl`, `directx_line_break.spl`).
- **`spl_winit` Win32:** `Win32` (`kind=3`) -> `HWND`/`HINSTANCE`; `AppKit` (`kind=4`) -> `NSView`; `EVENT_IME_PREEDIT=12`; modifier bitmask (`1=Shift, 2=Ctrl, 4=Alt, 8=Meta`); `pump_once(0)` on non-blocking poll; lazy `softbuffer`.
