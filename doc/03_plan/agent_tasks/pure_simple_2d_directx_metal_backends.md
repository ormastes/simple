<!-- codex-design -->
# Agent Tasks: Pure-Simple 2D, DirectX, and Metal Rendering Backends (Parallel Carbon Lanes)

**Status:** Ready for Wave 0 -> Wave 1 -> Wave 2 -> Wave 3 execution (2026-11-29).  
**Roadmap:** `doc/03_plan/ui/pure_simple_2d_directx_metal_roadmap.md`  
**Architecture:** `doc/04_architecture/ui/engine2d_metal_pure_simple_directx_architecture.md`  
**Detail Design:** `doc/05_design/ui/pure_simple_2d_and_directx_backends.md`

---

## 1. Coordination Rules

- **Isolated Worktrees:** Every Carbon lane runs in a dedicated worktree branched from `origin/release/1.0.0` (`work/<topic>`) and merges via PR (`--base release/1.0.0`). Never commit directly to `main` or `release/*`.
- **Disjoint File Ownership:** No two active lanes in the same or overlapping waves may edit the same file. Existing **M1 (Metal code)** and **M2 (Showcase app)** lanes stay strictly disjoint from these new Pure-Simple 2D / DirectX / integration lanes.
- **Merge Owner:** Parent coordinator / root agent owns merge ordering (`Wave 0` -> parallel `Wave 1` -> `Wave 2` -> `Wave 3`).
- **Final Independent Reviewer:** Normal/highest-capability reviewer (distinct from lane implementer) verifies every diff, layering constraints (`common` zero I/O/SFFI, `nogc_sync_mut` zero `gc_async_mut`, `src/lib/` zero `compiler` imports), `sh scripts/audit/direct-env-runtime-guard.shs`, `sh scripts/check/check-primitive-api-added.shs`, and `find doc/06_spec -name '*_spec.spl' | wc -l == 0`.
- **Lower-Model Sidecar Policy:** **N/A** for `Wave 0` frozen contracts, `Carbon-DX-SFFI-HLSL` COM/C11 SFFI boundary, and `runtime_simd_dispatch.c` intrinsics; optional lower-model sidecar drafts permitted only for repetitive unit-test expansion after normal/highest-capability review.
- **Stop Guard:** Verify each acceptance criterion at most once per session (max 6 verify/fix cycles total, max 3 per lane).

---

## 2. Frozen Shared Interfaces & Helpers (Wave 0 Freeze)

Before `Wave 1` parallel lanes fan out, `Wave 0` (`Carbon-2D-W0`) freezes these exact symbols and signatures and merges to `release/1.0.0`:

1. **`ComputeSessionKind` (`src/lib/nogc_sync_mut/gpu/engine2d/backend_session.spl`):**
   - `ComputeSessionKind.directx()` -> `ComputeSessionKind(kind: "directx")`
   - `ComputeSessionKind.software()` -> `ComputeSessionKind(kind: "software")`
2. **Glass Execution Result (`src/lib/gc_async_mut/gpu/engine2d/draw_ir_glass_material.spl`):**
   - `engine2d_glass_execution_directx(backend_handle: i64, device_identity: i64) -> Engine2dGlassExecutionResult` (`execution_target: "directx-device-glass-v1"`)
3. **Native Window Handle Hook (`src/lib/nogc_sync_mut/ui/gui_renderer.spl`):**
   - `GuiRenderer.native_view_handle() -> i64` (resolves `rt_winit_window_surface_window`, returning `HWND` on Windows, `NSView*` on macOS, `0` when headless/unavailable; aligns `GuiRenderer` with `window_winit.spl`)
4. **Sibling-Cdylib Build Group (`config/build/ui_gpu_sffi.sdn`):**
   - Declares `spl_directx`, `spl_gpu_transfer`, and `spl_winit` sibling cdylibs (loaded via `DynLib.load_checked` + `spl_wffi_call_i64`, outside the `P3` host bootstrap group).
5. **SSpec Contract Helpers (`test/03_system/app/ui/feature/engine2d_metal_pure_simple_directx_plan_spec.spl`):**
   - Frozen steps: `"verify directx submission receipt lifecycle transitions"`, `"verify metal pipeline cache bounded slots"`, `"verify pure-simple prepared2d cache key and offscreen flags"`, `"verify architecture design and roadmap artifacts"`
   - Unimplemented future backend checkers in Wave 1/2 specs must fail fast with `fail("backend parity oracle not implemented")`.

---

## 3. Parallel Carbon Lanes & Strict File Ownership

### Wave 0 — Contract Freeze (Prerequisite Before Wave 1)

| Lane ID | Owner Role | Exact Owned Files (Exclusive) | Lower-Model Sidecars | Exit Gate |
|---|---|---|---|---|
| `Carbon-2D-W0` | Contract & Interface Freeze | `src/lib/nogc_sync_mut/gpu/engine2d/backend_session.spl`, `src/lib/gc_async_mut/gpu/engine2d/draw_ir_glass_material.spl`, `src/lib/nogc_sync_mut/ui/gui_renderer.spl`, `config/build/ui_gpu_sffi.sdn`, `test/01_unit/lib/gpu/engine2d/backend_session_contract_spec.spl` | `N/A` | Contract unit specs pass; `P3` host bootstrap closure unaffected; guards green |

### Wave 1 — Parallel Core Implementation Lanes (After `Carbon-2D-W0` Merges)

| Lane ID | Scope | Exact Owned Files (Exclusive) | Lower-Model Sidecars | Exit Gate |
|---|---|---|---|---|
| `Carbon-PS2D-Core` | Pure-Simple 2D DrawIR target, reusable blur arenas in `SoftwareBackend`, 8.8 AA rounded-rect spans, dirty-range + tile-binned `Prepared2DPlan` replay, `TinySoftware2D` V2 alpha/rounded opcodes | `src/lib/gc_async_mut/gpu/engine2d/draw_ir_target_software.spl`, `src/lib/gc_async_mut/gpu/engine2d/backend_software.spl`, `src/lib/common/ui/ui_scene_prepared2d_build.spl`, `src/lib/nogc_sync_mut/tiny/engine2d/software.spl`, `src/lib/nogc_sync_mut/tiny/draw/opcode.spl`, `src/lib/nogc_sync_mut/tiny/common/abi.spl`, `test/01_unit/lib/gc_async_mut/gpu/engine2d/software_draw_ir_target_spec.spl`, `test/01_unit/lib/nogc_sync_mut/tiny/engine2d/software_v2_spec.spl` *(new test dir)* | Optional unit-test draft (reviewed) | Bit-exact vs `scalar_oracle.spl`; zero heap growth on repeated `draw_blur_rect`; `BaremetalBackend` compatible |
| `Carbon-PS2D-Glass-Text` | SIMD `mask_src_over` C intrinsics (`AVX2`/`SSE2`/`NEON`), `simd_isa_mask_src_over` wiring (consumed by existing `_kernel_probe_mask_src_over_bucket` in `backend_software.spl`), `FontRenderer` glyph-atlas span-batch prep, `draw_ir_glass_material.spl` reusable blur arenas + SIMD spans | `src/runtime/runtime_simd_dispatch.c`, `src/lib/nogc_sync_mut/gpu/engine2d/simd_native_rows.spl`, `src/lib/nogc_sync_mut/gpu/engine2d/simd_isa_provider.spl`, `src/lib/nogc_sync_mut/text_layout/font_renderer.spl`, `src/lib/gc_async_mut/gpu/engine2d/draw_ir_glass_material.spl`, `test/01_unit/lib/nogc_sync_mut/gpu/engine2d/simd_mask_src_over_spec.spl` | `N/A` (C intrinsics) | `rt_engine2d_simd_mask_src_over_u32` bit-exact vs `oracle_modulate_alpha` + `oracle_src_over`; honest timing probe activates SIMD |
| `Carbon-DX-SFFI-HLSL` | `spl_directx.dll` pure-C11 COM sibling cdylib (`LoadLibraryW` for `d3d11.dll`/`dxgi.dll`/`d3dcompiler_47.dll`), `sffi_directx.spl` `DynLib.load_checked` + `spl_wffi_call_i64` loader upgrade, HLSL 2D + glass + packed font kernels | `src/runtime/spl_directx/spl_directx.c`, `src/runtime/spl_directx/spl_directx.h`, `scripts/build/build_spl_directx.shs`, `src/lib/nogc_sync_mut/gpu/engine2d/sffi_directx.spl`, `src/lib/gc_async_mut/gpu/engine2d/backend_directx_hlsl.spl`, `test/01_unit/lib/gc_async_mut/gpu/engine2d/directx_hlsl_contract_spec.spl` | `N/A` (C11 COM + SFFI) | Compiles cleanly with `llvm-mingw` UCRT & `msvc`; zero WARP/Basic acceptance; HLSL shader compilation & 1-frame readback selfcheck passes on Windows |
| *(M1 — Existing External Lane)* | Metal extended MSL kernels, `draw_ir_font_evidence()`, `CAMetalLayer` native present | `src/lib/gc_async_mut/gpu/engine2d/{backend_metal.spl,backend_metal_msl.spl,draw_ir_target_metal.spl,metal_session.spl}`, `src/lib/nogc_sync_mut/io/metal_sffi.spl` | Managed by M1 | Disjoint from all Carbon-DX / Carbon-PS2D files |

### Wave 2 — DirectX Session & DrawIR Integration (After Wave 1 Merges)

| Lane ID | Scope | Exact Owned Files (Exclusive) | Lower-Model Sidecars | Exit Gate |
|---|---|---|---|---|
| `Carbon-DX-DrawIR-Swapchain` | `DirectXSession`, full GPU `DirectXBackend`, `DirectXDrawIrRenderTarget`, `Engine2D` typed `directx` routes + `_draw_font_batch_cpu_suffix` SIMD span routing, `IDXGISwapChain1` HWND presentation | `src/lib/gc_async_mut/gpu/engine2d/directx_session.spl`, `src/lib/gc_async_mut/gpu/engine2d/backend_directx.spl`, `src/lib/gc_async_mut/gpu/engine2d/draw_ir_target_directx.spl`, `src/lib/gc_async_mut/gpu/engine2d/engine.spl`, `test/02_integration/gpu/engine2d/directx_draw_ir_parity_spec.spl` | Optional test expansion (reviewed) | `DirectXBackend` executes full Draw IR + glass + packed fonts with `device_readback` provenance on Windows & honest DXVK emulation on Linux |

### Wave 3 — GUI / Web / Showcase Parity & `P4a` -> `P4b` Packaging (After Wave 2 Merges)

| Lane ID | Scope | Exact Owned Files (Exclusive) | Lower-Model Sidecars | Exit Gate |
|---|---|---|---|---|
| `Carbon-GUI-Web-Showcase-Parity` | `BrowserRenderer` `"directx"` routing, `gui_metal.spl` / `window_winit.spl` native-view direct swapchain presentation, `P4a` debug-spy -> `P4b` `.lib.sdn` sidecar packaging, cross-backend SSpec | `src/lib/gc_async_mut/gpu/browser_engine/browser_renderer.spl`, `src/lib/nogc_sync_mut/io/window_winit.spl`, `src/app/llm_caret/gui_metal.spl`, `test/03_system/app/ui/feature/engine2d_cross_backend_parity_spec.spl`, `doc/06_spec/03_system/app/ui/feature/engine2d_cross_backend_parity_spec.md` | Optional test expansion (reviewed) | `P4a` passes before `P4b`; cross-backend parity green on macOS (Metal), Windows (DirectX), Linux (PS2D/CPU SIMD + DXVK), SimpleOS (`BaremetalBackend`); all repo guards PASS |

---

## 4. Merge Order & Conflict Avoidance

1. **Merge 1:** `Carbon-2D-W0` -> `release/1.0.0`.
2. **Merge 2 (Parallel):** `Carbon-PS2D-Core`, `Carbon-PS2D-Glass-Text`, and `Carbon-DX-SFFI-HLSL` (plus M1 Metal lane) have 100% disjoint file lists and can merge in any order.
3. **Merge 3:** `Carbon-DX-DrawIR-Swapchain` rebases onto `release/1.0.0` after Wave 1 merges, lands `DirectXSession`, `DirectXBackend`, `DirectXDrawIrRenderTarget`, and typed `Engine2D` routing.
4. **Merge 4:** `Carbon-GUI-Web-Showcase-Parity` lands last, wiring `BrowserRenderer` `"directx"` routing, direct `NSView`/`HWND` swapchain presentation in `window_winit.spl`/`gui_metal.spl`, `P4a` -> `P4b` dynlib sidecar packaging, and the full cross-backend SSpec.
