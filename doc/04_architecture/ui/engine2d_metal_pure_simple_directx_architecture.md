<!-- codex-design -->
# Architecture: Engine2D Layering Across Pure-Simple 2D, Metal, and DirectX

**Status:** Architecture & gap baseline (2026-11-29, base `release/1.0.0` at `4ce0b6b68d5`).  
**Scope:** Shared `DrawIrRenderTarget`, `Engine2D`, `GuiRenderer` / `window_winit`, and `BrowserRenderer` rendering stack across **Pure-Simple 2D**, **Metal (macOS)**, and **DirectX (Windows)**, aligned with Tier-1 dynlib packaging (`P4a` -> `P4b`).

---

## 1. Executive Summary & Architectural Principle

Simple's 2D, UI, and browser rendering stack converges on a single portable command/target boundary (`DrawIrRenderTarget` and `RenderBackend`) above three primary execution lanes:

1. **Pure-Simple 2D (`software` / `cpu` / `cpu_simd` / `tiny` / `baremetal`):** Zero-SDK pure `.spl` rasterizer (`SoftwareBackend` + `TinySoftware2D` + `scalar_oracle` + `BaremetalBackend`) with optional runtime-dispatched native SIMD row kernels (`CpuSimdSession` / `simd_isa_provider`). Serves both as the **authoritative deterministic pixel reference oracle** (`scalar_oracle`) and as the **zero-dependency fallback / SimpleOS baremetal renderer**.
2. **Metal (`metal` on macOS Apple Silicon):** `MetalSession` + `MetalBackend` + `MetalDrawIrRenderTarget` executing embedded MSL compute kernels (`backend_metal_msl.spl`) and packed font-atlas composites, transitioning from CPU-readback `winit_present_rgba` staging toward zero-copy `CAMetalLayer` / `MTLDrawable` window presentation.
3. **DirectX (`directx` on Windows `gnu`/`llvm-mingw` & `msvc`):** Currently limited to a Windows D3D11 3-op (`CLEAR` / `RECT` / opaque `IMAGE`) readback capsule (`runtime_directx_core.c`) that poisons native receipts on all other primitives and lacks HLSL shaders, text/glass pipelines, `DirectXDrawIrRenderTarget`, and `IDXGISwapChain1` window presentation. Target architecture promotes DirectX to full `DrawIrRenderTarget` + HLSL compute/2D parity via a runtime-loaded sibling cdylib (`spl_directx.dll` via `DynLib.load_checked` + `spl_wffi_call_i64`).

---

## 2. Layered System Architecture

```mermaid
flowchart TB
    subgraph Apps["Applications & Render Producers"]
        UI["UI / Window Manager / Liquid Glass"]
        WEB["Simple Web / BrowserRenderer / SimpleWebRenderer"]
        CARET["LLM Caret GUI (gui_metal.spl / cross-platform)"]
    end

    subgraph SceneIR["Scene & Draw IR Contracts (Tier-0 Pure Simple)"]
        PREP["Prepared2DPlan / ui_scene_prepared2d_build.spl"]
        DRAWIR["DrawIrRenderTarget (draw_ir_target.spl) + Glass Config"]
        FONT["Engine2DFontOwner / FontRenderer / FontRenderBatch"]
    end

    subgraph Facade["Engine2D & Session Facade"]
        ENG["Engine2D (engine.spl) + BackendProbe / Create"]
        SESS["ComputeSessionKind / CpuSession / CpuSimdSession / MetalSession / DirectXSession"]
    end

    subgraph Backends["Backend Implementations"]
        PS2D["Pure-Simple 2D: SoftwareBackend / CpuBackend / TinySoftware2D / BaremetalBackend"]
        METAL["MetalBackend + MetalDrawIrRenderTarget (MSL Compute)"]
        DX["DirectXBackend + DirectXDrawIrRenderTarget (HLSL + D3D11/DXGI)"]
    end

    subgraph NativeBoundary["Platform & Dynlib Boundary (P4a -> P4b)"]
        ORACLE["scalar_oracle.spl (Pure Reference) + runtime_simd_dispatch.c (AVX2/SSE2/NEON/RVV)"]
        METALSFFI["metal_sffi.spl + spl_gpu_transfer.dylib + CAMetalLayer"]
        DXSFFI["sffi_directx.spl + spl_directx.dll (COM COBJMACROS via LoadLibraryW)"]
        WIN["Window Surface: GuiRenderer / window_winit (Win32 HWND / Cocoa NSView / SimpleOS FB)"]
    end

    UI --> PREP --> DRAWIR
    WEB --> DRAWIR
    CARET --> WEB
    DRAWIR --> ENG
    FONT --> DRAWIR
    ENG --> SESS
    SESS --> PS2D
    SESS --> METAL
    SESS --> DX
    PS2D --> ORACLE
    PS2D --> WIN
    METAL --> METALSFFI --> WIN
    DX --> DXSFFI --> WIN
```

### 2.1 Shared Layering Contracts

| Layer | Owner Modules (Current) | Responsibility | Hard Layering Invariant |
|---|---|---|---|
| **L0: Pure Contracts & Oracle** | `src/lib/common/ui/{ui_scene_prepared2d.spl,ui_scene_prepared2d_build.spl}`, `src/lib/common/gpu/engine2d/{scalar_oracle.spl,kernel_registry.spl,directx_submission_receipt.spl}` | Scene batch vocabulary & builder, exact 8-bit pixel oracle, submission receipt FSM | Zero I/O, zero SFFI, zero `gc_async_mut` imports |
| **L1: Sync/NoGC Sessions & Tiny2D** | `src/lib/nogc_sync_mut/tiny/engine2d/software.spl`, `src/lib/nogc_sync_mut/gpu/engine2d/{backend_session.spl,cpu_simd_session.spl,simd_kernels.spl,simd_isa_provider.spl,sffi_directx.spl}` | Deterministic tiny framebuffer executor, SIMD span dispatch, raw SFFI wrappers | No `gc_async_mut`, `compiler`, or `app` imports |
| **L2: Engine2D & DrawIR Targets** | `src/lib/gc_async_mut/gpu/engine2d/{engine.spl,backend.spl,draw_ir_target.spl,draw_ir_target_metal.spl,draw_ir_glass_material.spl,font_owner.spl,backend_software.spl,backend_metal.spl,backend_directx.spl,backend_baremetal.spl}` | `DrawIrRenderTarget` & `RenderBackend` implementations, font/glass/offscreen routing | Typed routes in `Engine2D`; explicit provenance in `Engine2DReadback`; zero `compiler` imports |
| **L3: GUI & Web Consumers** | `src/lib/nogc_sync_mut/ui/gui_renderer.spl`, `src/lib/nogc_sync_mut/io/window_winit.spl`, `src/lib/gc_async_mut/gpu/browser_engine/{browser_renderer.spl,simple_web_renderer.spl}`, `src/app/llm_caret/gui_metal.spl` | Window presentation, event pump, HTML/CSS -> Draw IR execution | Resolve backend via `Engine2D.probe_backend`; never fabricate hardware provenance |

---

## 3. Role of Pure-Simple 2D: Dual Oracle & Zero-Dependency Fallback

Pure-Simple 2D is not a throwaway prototype; it fulfills **two permanent architectural roles**:

1. **Deterministic Pixel Reference Oracle (`scalar_oracle` + `SoftwareBackend`):**
   - `src/lib/common/gpu/engine2d/scalar_oracle.spl` defines the normative 8-bit straight-alpha (`oracle_src_over`) and Chrome-159/Skia (`oracle_src_over_chrome`) arithmetic, clipping (`oracle_clip_span`), and alpha modulation (`oracle_modulate_alpha`).
   - Every SIMD ISA provider (`simd_isa_provider.spl`), Metal MSL kernel (`backend_metal_msl.spl`'s `blend_rule`), and future DirectX HLSL kernel MUST pass bit-exact parity (or explicitly documented ULP/quantization tolerance for hardware blur/resampling) against this oracle.
   - `SoftwareBackend`'s honest-gate probe (`_kernel_probe_*_bucket` in `backend_software.spl`) dynamically measures SIMD vs scalar per span-size bucket (`TINY`, `SMALL`, `MEDIUM`, `LARGE`) and only enables `KERNEL_PROVIDER_SIMD_ISA` when a kernel proves both **bit-exact** and **faster**.
2. **Zero-Dependency Fallback & SimpleOS Baremetal Renderer:**
   - When `engine2d_platform_allows_hosted_gpu_probes(platform)` is `false` (SimpleOS `*-baremetal-simpleos`), `Engine2D` refuses hosted GPU probes and automatically routes to `["software", "cpu"]` (`BaremetalBackend` over `FramebufferSurface` or `TinySoftware2D` over `TinyDrawStreamV1`).
   - When GPU backends are absent in headless CI or minimal `P3` host bootstrap builds, Pure-Simple 2D runs with zero external `.dll`/`.dylib`/`.so` dependencies.

---

## 4. Current Honest Audit of Existing Codebase

### 4.1 Pure-Simple 2D Audit

| Component | File | What Exists Today | Verified Gaps |
|---|---|---|---|
| **TinySoftware2D** | `src/lib/nogc_sync_mut/tiny/engine2d/software.spl` | `TinyDrawStreamV1` decoder/executor for `ARGB8888`/`RGB565`; row-span `_fill_span`; `CLEAR`, `FILL_RECT`, `BORDER_RECT`, `PUSH/POP_CLIP`, `PUSH/POP_TRANSLATE`, `GLYPH_MONO`, `BLIT_ARGB` | No rounded rect, gradient, circle, triangle, alpha blend, blur, or `DrawIrRenderTarget` adapter |
| **SoftwareBackend** | `src/lib/gc_async_mut/gpu/engine2d/backend_software.spl` | 64x64 tile dirty tracking (`TILE_SIZE = 64`), `CpuKernelTable` honest timing probes (including `_kernel_probe_mask_src_over_bucket` already wired), separable `draw_blur_rect`, rounded rects, gradients, 5x7 bitmap `draw_text`, full `RenderBackend` + `Engine2DExtended` via `backend_emu.spl` | Missing `SoftwareDrawIrRenderTarget` (currently only reachable via full `Engine2D` wrapper); `draw_text` uses 5x7 bitmap directly unless routed through `Engine2DFontOwner` / `FontRenderer`; rounded-rect AA lives in `backend_emu.spl` (`emu_draw_rounded_rect`), glyph-atlas CPU compositing lives in `engine.spl` (`_draw_font_batch_cpu_suffix`), and glass material (`engine2d_draw_ir_glass_material_pixels`) runs scalar loops in `draw_ir_glass_material.spl`; no tile-binned command replay |
| **CpuSession / CpuSimdSession** | `src/lib/gc_async_mut/gpu/engine2d/cpu_session.spl`, `src/lib/nogc_sync_mut/gpu/engine2d/{cpu_simd_session.spl,simd_kernels.spl,simd_isa_provider.spl}` | CPUID/NEON/RVV probing (`rt_simd_has_*`), `SimdLevel`, `simd_span_batch_execute`, native C row/span kernels (`runtime_simd_dispatch.c`) | `simd_isa_mask_src_over` still falls back to `oracle_mask_src_over`; `CpuSimdSession` only covers span `fill`/`copy`/`alpha_blend`/`blit_rect`/`scroll`, not tile/glass/glyph-atlas kernels; `ComputeSessionKind` lacks `software()` |
| **Prepared2D** | `src/lib/common/ui/{ui_scene_prepared2d.spl,ui_scene_prepared2d_build.spl}` | Vocabulary (`Prepared2DBatch`, `Prepared2DPlan`, `Prepared2DCacheKey`, `UI_SCENE_PREPARED2D_FLAG_NEEDS_OFFSCREEN`) AND pure builder (`ui_scene_prepared2d_build`, `ui_scene_prepared2d_build_cached`, `Prepared2DBuildCache`) | Dirty-range emission (`dirty_upload` noted at `ui_scene_prepared2d_build.spl:14`) and backend execution/replay consuming `Prepared2DPlan` across PS2D/Metal/DirectX |

### 4.2 Metal (macOS) Audit

| Component | File | What Exists Today | Verified Gaps |
|---|---|---|---|
| **MetalSession** | `src/lib/gc_async_mut/gpu/engine2d/metal_session.spl` | Initializes device, queue, compiles `_engine2d_msl()`, creates 12 core compute pipelines + optional `pipe_glass_snapshot`, `pipe_glass_material`, `pipe_indexed_fill`, `pipe_glyph_atlas_blit`, `pipe_font_atlas_composite`, `pipe_font_atlas_composite_packed` | Separate `nogc_sync_mut/.../metal_session.spl` holds legacy 4-slot `MetalPipelineCache` bookkeeping; no `CAMetalLayer` / render-target drawable pipeline |
| **MetalBackend** | `src/lib/gc_async_mut/gpu/engine2d/backend_metal.spl` | `gpu_only` and mirror modes; GPU compute for clear, rect, outline, line, circle, rounded rect, rounded-rect outline, triangle, vertical gradient, image blit, `draw_image_blend_checked`, `draw_font_batch`, `draw_ir_apply_glass_material_device`; `spl_gpu_transfer` cdylib bulk upload (via raw `spl_dlopen`/`spl_dlsym`) | **18 `gpu_only` CPU-composite methods** (`set_mask` + 17 extended methods in lines 2208-2422: `draw_ellipse*`, `draw_arc`, `draw_bezier`, `draw_polygon_filled`, `draw_polyline`, `draw_rect_thick`, `draw_circle_thick`, `draw_gradient_rect_h`, `draw_radial_gradient`, `draw_rect_blend`, `draw_rect_blend_mode`, `draw_image_scaled`, `draw_triangle_outline`, `draw_blur_rect`, `draw_shadow_rect`, `draw_image_transform`), plus `draw_text_hires` (CPU coverage raster + `_dispatch_metal_blit`); **no `CAMetalLayer` direct swapchain present** |
| **MetalDrawIrRenderTarget** | `src/lib/gc_async_mut/gpu/engine2d/draw_ir_target_metal.spl` | Full `DrawIrRenderTarget` adapter over `MetalBackend` + `FontRenderer`; offscreen child surface sharing `MetalSession` | `draw_ir_font_evidence()` returns `None`; `draw_image_scaled_blend` routes through CPU `emu_draw_image_scaled_blend` |
| **GUI / Caret Presentation** | `src/lib/nogc_sync_mut/ui/gui_renderer.spl`, `src/lib/nogc_sync_mut/io/window_winit.spl`, `src/app/llm_caret/gui_metal.spl` | `caret_metal_render_frame` renders HTML -> Metal `device_readback`, packs pixels on CPU (`_caret_metal_pack`), and uploads to `winit_present_rgba` (`window_winit.spl`, which already exposes `rt_winit_window_surface_window`); `GuiRenderer` separately uses `DynLib.load_checked` on `libspl_winit` | Full-frame GPU->CPU readback + CPU->window re-upload on every frame instead of direct `CAMetalLayer` drawable blit; `GuiRenderer` does not yet resolve `rt_winit_window_surface_window` |

### 4.3 DirectX (Windows) Audit

| Component | File | What Exists Today | Verified Gaps |
|---|---|---|---|
| **C Runtime Capsule** | `src/runtime/runtime_directx_core.c`, `src/compiler_rust/runtime/src/directx_submission_twins.rs` | Windows-only D3D11 capsule (`D3D11CreateDevice` with `D3D_DRIVER_TYPE_HARDWARE`, WARP/Basic adapter rejection, `BGRA8_UNORM`), 3 opcodes (`CLEAR`, `RECT`, opaque `IMAGE`), synchronous readback + `D3D11_QUERY_EVENT` async submission lifecycle | Creates/destroys a new `ID3D11Device` per call (no persistent `DirectXSession`); **zero HLSL compute/pixel shaders**; no alpha blend, rounded rect, gradient, glyph/font atlas, blur, glass material, clip/mask, or `IDXGISwapChain1` window presentation |
| **SFFI & Receipt** | `src/lib/nogc_sync_mut/gpu/engine2d/sffi_directx.spl`, `src/lib/common/gpu/engine2d/directx_submission_receipt.spl` | Fail-closed `DirectXSubmissionReceipt` FSM (`submitted` -> `gpu_finished` -> `completed` -> `retired`); 7 `rt_directx_*` externs | Tightly bound to static C runtime (`runtime_directx_core.c`) rather than runtime-loadable sibling cdylib (`spl_directx.dll`); no resource alloc/upload/compute dispatch/swapchain hooks |
| **DirectXBackend** | `src/lib/gc_async_mut/gpu/engine2d/backend_directx.spl` | Windows hardware probe + 3-op `native_words` queue; Linux `dxvk_d3d11` emulation; wraps `SoftwareBackend` | **Poisons `native_receipt_eligible` on every primitive except `clear`, `draw_rect_filled`, opaque `draw_image`**; no `DirectXSession`, no `DirectXDrawIrRenderTarget`, no `Engine2D` typed `directx_backend` field or `draw_ir_apply_glass_material` arm, no `ComputeSessionKind.directx()` |
| **Browser Routing** | `src/lib/gc_async_mut/gpu/browser_engine/browser_renderer.spl` | `BrowserRenderer.create_with_backend` dispatches `vulkan`/`webgpu` via `Engine2D`, `software`/`cpu`/`metal` directly | `BrowserRenderer.create_with_backend(..., "directx")` fails with `"unknown backend 'directx'"` |

---

## 5. Dynlib & Tier-1 Platform Alignment (`P4a` -> `P4b`)

Per `doc/03_plan/compiler/phase3_first_dynlib_architecture_bootstrap_2026-11-18.md` and `doc/05_design/compiler/backend_dynamic_plugin_build_groups.md`:

- **Host Bootstrap Isolation (`P3` / `G-P3-HOST`):** Neither `bootstrap_main` nor `P3` host compiler builds may link GPU SDKs or Windows/macOS graphics libraries. Pure-Simple 2D (`SoftwareBackend` / `TinySoftware2D` / `BaremetalBackend`) requires zero external libraries and stays safe for `P3` and SimpleOS.
- **Explicit Boundary Split (Compiler Plugins vs GPU Execution Providers vs Sibling SFFI Cdylibs):**
  - Compiler codegen plugins use `simple_backend_plugin_v1` (`src/compiler/70.backend/backend_plugin/`). Planned `plugin_search.spl` and `libver_admit` (`src/compiler/80.driver/libver/`) live in `src/compiler/` and **must never be imported by `src/lib/`**.
  - `SimpleGpuProviderAbiV1` (`src/runtime/simple_gpu_provider_abi_v1.h`, fixed 120-byte struct in `runtime_dynload.c`) is a coarse-grained submit/wait/readback/resource-alloc ABI for `CUDA`, `VULKAN`, and `METAL`, and lacks shader-compile, compute-dispatch, and `HWND` swapchain slots.
  - Therefore, **DirectX chooses ONE unambiguous boundary**: a sibling cdylib **`spl_directx.dll`** loaded via **`DynLib.load_checked` + `spl_wffi_call_i64`** (the exact pattern used by `GuiRenderer` in `gui_renderer.spl`, whereas `libspl_gpu_transfer` in `backend_metal.spl` still uses raw `spl_dlopen`/`spl_dlsym` and will later unify onto `DynLib.load_checked`). Any `std.sffi.dynamic` sidecar/SHA-256 verification helper must live inside `src/lib/`, never importing `src/compiler/`.
- **Two-Stage Qualification (`P4a` -> `P4b`):**
  - **`P4a` (Debug-Spy Validation):** Every platform/backend dynlib (`spl_directx.dll`, `libspl_gpu_transfer`, `libspl_winit`) builds and passes debug-spy ABI/handle/lifetime admission first; any mandatory `P4a` failure blocks `P4b`.
  - **`P4b` (Release Packaging):** Release binaries ship alongside `lib/simple/<triple>/` + `<artifact>.lib.sdn` sidecar manifests.
- **Tier-1 Artifact Matrix:**

| Platform Triple | Pure-Simple 2D Delivery | GPU / Window Native Artifact | Linking / ABI Notes |
|---|---|---|---|
| `x86_64-pc-windows-gnu` / `aarch64-pc-windows-gnu` (`llvm-mingw` UCRT) | Compiled `.spl` in `libsimple_std` + optional AVX2/NEON in `runtime_simd_dispatch.c` | `spl_directx.dll` + `libspl_winit.dll` | **Pure C11 COM macros (`COBJMACROS`) + `LoadLibraryW`/`GetProcAddress`** (`d3d11.dll`, `dxgi.dll`, `d3dcompiler_47.dll`, `d2d1.dll`); zero MSVC-only WinRT/C++ ABI dependency so one source builds identically under `llvm-mingw` UCRT and `msvc` |
| `x86_64-pc-windows-msvc` / `aarch64-pc-windows-msvc` | Same `.spl` + MSVC CPUID/intrinsic SIMD | Same `spl_directx.dll` C ABI | Separate build/receipt lane (`msvc` CRT vs `gnu` UCRT never mixed in one process) |
| `aarch64-apple-darwin-macho` / `x86_64-apple-darwin-macho` | Same `.spl` + NEON/AVX2 row kernels | `CAMetalLayer` bridge (`metal_sffi` / `libspl_winit.dylib`) + `libspl_gpu_transfer.dylib` | `CAMetalLayer` attached to `NSView` handle from `rt_winit_window_surface_window` / `GuiRenderer` |
| `x86_64-unknown-linux-gnu` / `aarch64-unknown-linux-gnu` | Same `.spl` + AVX2/NEON row kernels | `libspl_vulkan` (`SIMPLE_VULKAN_PROVIDER_PATH`), DXVK readback emulation for `directx-software-emulation` / `directx-on-vulkan`, `libspl_winit.so` | DirectX stays gated through DXVK/Vulkan emulation on Linux |
| `x86_64-unknown-simpleos` / `aarch64-unknown-simpleos` | `BaremetalBackend` / `TinySoftware2D` (pure `.spl`, no hosted GPU probes) | Static or SMF `dynload` pure-Simple framebuffer module (`engine2d_platform_allows_hosted_gpu_probes == false`) | Zero hosted `.so`/`.dll`/`.dylib` probes; deterministic memory arena |

---

## 6. Cross-Backend `DrawIrRenderTarget` Unification

All three rendering families converge on the same `DrawIrRenderTarget` and window presentation contract:

1. **Uniform Target Adapters:**
   - `MetalDrawIrRenderTarget` (exists: `draw_ir_target_metal.spl`) — add `draw_ir_font_evidence()` and device `draw_image_scaled_blend`.
   - `DirectXDrawIrRenderTarget` (planned: `draw_ir_target_directx.spl`) — wraps `DirectXBackend` + `DirectXSession` + `FontRenderer`, implementing `draw_ir_apply_glass_material` (`engine2d_glass_execution_directx`), packed font batching (`FONT_ATLAS_COMPOSITE_HLSL`), offscreen `ID3D11Texture2D` targets, and `device_readback` / `window-swapchain` provenance.
   - `SoftwareDrawIrRenderTarget` (planned: `draw_ir_target_software.spl`) — wraps `SoftwareBackend` + `FontRenderer` + `engine2d_draw_ir_glass_material_pixels()` (`engine2d_glass_execution_cpu()`) directly without pulling in GPU driver closures (ideal for headless CI, SimpleOS, and `P3` host builds).
2. **Uniform Typed Ownership in `Engine2D`:**
   - Add `directx_backend: DirectXBackend?` and typed `Engine2D.shutdown()` / `draw_ir_apply_glass_material` / `draw_font_batch` arms for `"directx"` (matching `"metal"` and `"vulkan"`, avoiding Cranelift JIT trait-vtable dispatch bugs noted in `engine2d_shutdown_has_typed_route`).
3. **Uniform `BrowserRenderer` & Window Presentation Dispatch:**
   - `BrowserRenderer.create_with_backend` routes `"directx"` and `"metal"` through `Engine2D.create_requested_backend` just like `"vulkan"`/`"webgpu"`, recording honest `backend_fallback` on failure instead of returning `"unknown backend"`.
   - `GuiRenderer` exposes `native_view_handle() -> i64` (resolving `rt_winit_window_surface_window`, matching `window_winit.spl`) so `MetalBackend` (`CAMetalLayer`) and `DirectXBackend` (`IDXGISwapChain1`) present directly from device memory, falling back to `winit_present_rgba` / `present_rgba` staged readback only when headless or window-less.
