<!-- codex-design -->
# Roadmap: Pure-Simple 2D, DirectX (Windows), and Metal (macOS) Rendering Backends

**Status:** Execution roadmap (2026-11-29, base `release/1.0.0` at `4ce0b6b68d5`).  
**Companion Docs:**  
- Architecture: `doc/04_architecture/ui/engine2d_metal_pure_simple_directx_architecture.md`  
- Detail Design: `doc/05_design/ui/pure_simple_2d_and_directx_backends.md`  
- Parallel Carbon Tasks: `doc/03_plan/agent_tasks/pure_simple_2d_directx_metal_backends.md`  
- Contract SSpec: `test/03_system/app/ui/feature/engine2d_metal_pure_simple_directx_plan_spec.spl`

---

## 1. Priority-Ordered Phases & Dependencies

```mermaid
flowchart LR
    P0["Phase 0: Frozen Contracts & Build Groups"] --> P1A["Phase 1A: Pure-Simple 2D Core (Tile/Arena/RoundedRect)"]
    P0 --> P1B["Phase 1B: DirectX Sibling Cdylib & HLSL Compute"]
    P0 --> P1C["Phase 1C: Metal Extended Kernels & Font Evidence (M1)"]
    P1A --> P2A["Phase 2A: Pure-Simple 2D Glass Blur + SIMD Mask/Glyph"]
    P1B --> P2B["Phase 2B: DirectXSession + DirectXDrawIrRenderTarget + DXGI Swapchain"]
    P1C --> P2C["Phase 2C: Metal CAMetalLayer Direct Present"]
    P2A --> P3["Phase 3: GuiRenderer / BrowserRenderer / Caret Parity + P4a -> P4b Dynlib Packaging"]
    P2B --> P3
    P2C --> P3
```

### Phase 0 — Frozen Contracts & Build Group (`Wave 0`)
- Add `ComputeSessionKind.directx()` and `ComputeSessionKind.software()` in `src/lib/nogc_sync_mut/gpu/engine2d/backend_session.spl`.
- Add `engine2d_glass_execution_directx(...)` in `src/lib/gc_async_mut/gpu/engine2d/draw_ir_glass_material.spl`.
- Add `GuiRenderer.native_view_handle() -> i64` signature (resolving `rt_winit_window_surface_window`) in `src/lib/nogc_sync_mut/ui/gui_renderer.spl`.
- Define build group `config/build/ui_gpu_sffi.sdn` (sibling cdylib targets for `spl_directx`, `spl_gpu_transfer`, `spl_winit`) aligned with `doc/05_design/compiler/backend_dynamic_plugin_build_groups.md` without pulling them into `P3` host bootstrap.
- **Exit Gate:** Pure contract & layout specs pass; `P3` host compiler import closure remains zero-GPU-SDK.

### Phase 1A — Pure-Simple 2D Core Completeness (`Carbon-PS2D-Core`)
- Implement `SoftwareDrawIrRenderTarget` (`src/lib/gc_async_mut/gpu/engine2d/draw_ir_target_software.spl`) over `SoftwareBackend`.
- Add reusable per-`SoftwareBackend` blur scratch arenas (eliminating `[0; span]` heap churn on repeated `draw_blur_rect`).
- Implement 8.8 fixed-point AA rounded-rect span emitter (routing interior spans to `KERNEL_OP_FILL_CONST` / `KERNEL_OP_SRC_OVER_CONST`).
- Wire `Prepared2DPlan` / `ui_scene_prepared2d_build.spl` dirty-range production & tile-binned replay over the `64x64` `TILE_SIZE` grid.
- Add `TINY_2D_CAP_ALPHA_V2` rounded-rect & alpha-blit opcodes to `TinySoftware2D` while preserving `V1` bit-exactness.
- **Exit Gate:** Bit-exactness vs `scalar_oracle.spl`; zero regressions on `BaremetalBackend` / SimpleOS QEMU smoke.

### Phase 1B — DirectX Sibling Cdylib & HLSL Compute (`Carbon-DX-SFFI-HLSL`)
- Build `src/runtime/spl_directx/spl_directx.c` using pure C11 `COBJMACROS` + `LoadLibraryW`/`GetProcAddress` (`d3d11.dll`, `dxgi.dll`, `d3dcompiler_47.dll`, optional `d3d12.dll`/`d2d1.dll`) so both `llvm-mingw` UCRT (`x86_64/aarch64-pc-windows-gnu`) and `msvc` compile cleanly without MSVC-only headers.
- Load `spl_directx.dll` in `src/lib/nogc_sync_mut/gpu/engine2d/sffi_directx.spl` via `DynLib.load_checked` + `spl_wffi_call_i64` (preserving `runtime_directx_core.c` static seed contracts in parallel).
- Author `src/lib/gc_async_mut/gpu/engine2d/backend_directx_hlsl.spl` mirroring all `backend_metal_msl.spl` 2D kernels + `cs_glass_snapshot` + `cs_glass_material` + `FONT_ATLAS_COMPOSITE_HLSL` (`cs_font_atlas_composite_packed`).
- **Exit Gate:** `spl_directx.dll` builds under `llvm-mingw` UCRT; `directx_core_replay_selfcheck` + HLSL compile/readback parity pass against `scalar_oracle` on Windows CI.

### Phase 1C — Metal Extended Kernels & Font Evidence (`M1` Lane Coordination)
- Close remaining `gpu_only` CPU fallbacks in `backend_metal.spl` / `backend_metal_msl.spl`: horizontal/radial gradients, 2-pass blur, drop shadow, scaled/affine image blit, 8-bit `mask_buf`.
- Populate `MetalDrawIrRenderTarget.draw_ir_font_evidence()` from `MetalFontBackendState`.
- **Exit Gate:** Zero `cpu_composite_reason` on standard Liquid Glass UI frames on macOS Apple Silicon.

### Phase 2A — Pure-Simple 2D Glass Blur & SIMD Mask/Glyph (`Carbon-PS2D-Glass-Text`)
- Add `rt_engine2d_simd_mask_src_over_u32` (AVX2/SSE2/NEON) in `src/runtime/runtime_simd_dispatch.c` matching `oracle_modulate_alpha` + `oracle_src_over` bit-for-bit.
- Wire `simd_isa_mask_src_over` (`simd_isa_provider.spl`) so the existing `_kernel_probe_mask_src_over_bucket` honest timing gate in `backend_software.spl` automatically activates SIMD when faster.
- Optimize `draw_ir_glass_material.spl` horizontal/vertical blur passes with reusable scratch arenas + SIMD row spans, and expose `FontRenderer` (`src/lib/nogc_sync_mut/text_layout/font_renderer.spl`) span-batchable glyph-atlas output for `SpanOpBatch` (`KERNEL_OP_MASK_SRC_OVER`).
- **Exit Gate:** Bit-exactness against `scalar_oracle` (`<= 0` ULP diff); measurable frame-time improvement on `demo_kitchen_sink.ui.sdn` (`fluid_dark`) and `simpleos_web_wm.ui.sdn`.

### Phase 2B — DirectXSession, DirectXDrawIrRenderTarget & DXGI Swapchain (`Carbon-DX-DrawIR-Swapchain`)
- Implement `DirectXSession` (`src/lib/gc_async_mut/gpu/engine2d/directx_session.spl`) with ref-counted persistent `ID3D11Device`, cached compiled HLSL pipelines, and device identity.
- Update `DirectXBackend` (`backend_directx.spl`) to execute full Draw IR primitives, `draw_font_batch`, and `draw_ir_apply_glass_material_device` on GPU without poisoning native receipts.
- Implement `DirectXDrawIrRenderTarget` (`src/lib/gc_async_mut/gpu/engine2d/draw_ir_target_directx.spl`).
- Add `directx_backend: DirectXBackend?` and typed arms to `Engine2D` (`engine.spl`, including `_draw_font_batch_cpu_suffix` `SpanOpBatch` parity).
- Add `IDXGISwapChain1` (`CreateSwapChainForHwnd`) presentation path to `spl_directx.dll` + `DirectXBackend`.
- **Exit Gate:** `DirectXBackend` achieves `device_readback` + `window-swapchain` provenance on Windows CI and `emulated_icd_readback` / `directx-on-vulkan` parity on Linux DXVK.

### Phase 2C — Metal `CAMetalLayer` Direct Presentation (`M1` / Window Surface Boundary)
- Add `CAMetalLayer` attachment/resize/blit-present hooks in `metal_sffi.spl` + `libspl_winit` native `NSView` bridge (using `rt_winit_window_surface_window` from `window_winit.spl` / `GuiRenderer.native_view_handle()`).
- Eliminate CPU readback + `_caret_metal_pack` from live window frames in `gui_metal.spl` while keeping `read_pixels_with_source()` intact for verification tests.
- **Exit Gate:** Live macOS GUI window presents `d_framebuffer` directly via `CAMetalLayer` drawable without `metal_sffi_buffer_download` per frame.

### Phase 3 — GUI / Web / Showcase Parity & `P4a` -> `P4b` Packaging (`Carbon-GUI-Web-Showcase-Parity`)
- Update `BrowserRenderer.create_with_backend` (`browser_renderer.spl`) to route `"directx"` through `Engine2D.create_requested_backend`.
- Unify `gui_metal.spl` / `GuiRenderer` direct native-surface presentation on Windows (`HWND`) and macOS (`NSView*`).
- **Mandatory Two-Stage Dynlib Gate:** Pass **`P4a`** (debug-spy validation of `spl_directx.dll`, `libspl_gpu_transfer`, `libspl_winit`, handle lifetime & SHA-256 sidecars) **before** **`P4b`** release packaging (`lib/simple/<triple>/` + `<artifact>.lib.sdn` sidecars; any mandatory `P4a` failure blocks `P4b`).
- **Exit Gate:** Cross-platform Liquid Glass Showcase (`M2`) + `llm_caret` render identically (within documented AA/blur tolerance) across Pure-Simple 2D (`software`/`cpu_simd`), Metal (`metal`), and DirectX (`directx`), passing all repo guards and SSpec suites.

---

## 2. Platform Verification Gates Matrix

| Platform Target | Mandatory Gate | Artifact / Provenance Required |
|---|---|---|
| **Windows (`x86_64-pc-windows-gnu`, `aarch64-pc-windows-gnu`, `msvc`)** | `check-directx-submission-abi-windows.cmd` + `DirectXBackend` SSpec + `GuiRenderer` HWND swapchain smoke + `P4a` -> `P4b` | `spl_directx.dll` built & loaded via `DynLib.load_checked`; `readback.source == "device_readback"` (`device_identity > 0`); `DirectXSubmissionReceipt` transitions verified |
| **macOS (`aarch64-apple-darwin-macho`)** | `MetalSession` + `MetalDrawIrRenderTarget` + `caret_metal` headless/GUI SSpec + `CAMetalLayer` smoke + `P4a` -> `P4b` | `readback.source == "device_readback"`; `engine2d_glass_execution_metal`; zero `cpu_composite_reason` on standard glass UI |
| **Linux (`x86_64-unknown-linux-gnu`, `aarch64-unknown-linux-gnu`)** | Pure-Simple 2D `SoftwareBackend` / `CpuSimdSession` bit-exactness vs `scalar_oracle` + DXVK `directx-software-emulation` / `directx-on-vulkan` + `BrowserRenderer` SSpec | `simd_isa_provider_spec.spl` exact+faster gates pass; `emulated_icd_readback` honest provenance |
| **SimpleOS (`x86_64-unknown-simpleos`, `aarch64-unknown-simpleos`)** | `BaremetalBackend` + `TinySoftware2D` + `SoftwareDrawIrRenderTarget` QEMU headless smoke | `engine2d_platform_allows_hosted_gpu_probes == false`; zero hosted `.dll`/`.dylib`/`.so` probes |
