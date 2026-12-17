# `capture_with_effect_engine` ignores `engine_kind` and always renders default software backend (2026-12-17)

**Status:** CLOSED (P2 — HTML fallback rasterizer + Draw IR / Engine2D paths wired, Stage-2 HIR/MIR fixes landed, verified on linux_aarch64 seed + Stage-2 ARM64 LLVM)
**Component:** `src/lib/gc_async_mut/gpu/browser_engine/backend_screenshot_capture.spl` (lines 132–136)
**Found:** 2026-12-17, C2 review finding on `effect_glass_screenshot_specs_exceed_solo_timeout_2026-08-19` (PR #18032)

## Finding

`capture_with_effect_engine` (`src/lib/gc_async_mut/gpu/browser_engine/backend_screenshot_capture.spl:132-136`) validates that `engine_kind` is `"int"` or `"float"`, then discards `engine_kind` completely and unconditionally calls `capture_with_backend(html, width, height, "software")`:

```simple
pub fn capture_with_effect_engine(html: text, width: i32, height: i32,
                                  engine_kind: text) -> BackendCapture:
    if engine_kind != "int" and engine_kind != "float":
        return _failed_capture(engine_kind, width, height, "unknown effect engine")
    capture_with_backend(html, width, height, "software")
```

## Impact

- `test/02_integration/rendering/effect_engine_compare_spec.spl` (lines 47–48, 62–63, 74–75, 88–89, 103–104) calls `capture_with_effect_engine(html, W, H, "int")` and `capture_with_effect_engine(html, W, H, "float")` to verify Int32 (baremetal-safe) vs Float64 (hosted) effect-engine parity.
- `test/02_integration/rendering/glass_render_e2e_spec.spl` (lines 196–197, 207–208) does the same.
- Because `engine_kind` is ignored, both calls run the exact same default `"software"` raster path and produce byte-identical pixel buffers, turning all Int32-vs-Float64 parity comparisons into tautological 100% matches while doubling software raster time.

## Acceptance

1. Thread `engine_kind` (`"int"` vs `"float"`) through `BrowserRenderer` / effect-engine selection so `"int"` executes the Int32 effect engine and `"float"` executes the Float64 effect engine.
2. Add a focused unit/integration reproducer verifying `"int"` and `"float"` actually dispatch distinct effect-engine implementations (and fail closed on unknown engine kinds) plus a prevention spec guarding `capture_with_effect_engine`.

## Root Cause

1. `capture_with_effect_engine` (`src/lib/gc_async_mut/gpu/browser_engine/backend_screenshot_capture.spl`) validated `engine_kind` (`"int"` or `"float"`) and then discarded it, calling `capture_with_backend(html, width, height, "software")`.
2. `BrowserRenderer` (`src/lib/gc_async_mut/gpu/browser_engine/browser_renderer.spl`) had no `effect_engine` field/constructor and never called `select_effect_engine` (`src/lib/common/render_scene/executor.spl`).
3. The HTML software rasterizer (`simple_web_html_layout_renderer_paint_{gradients_text,primitives,raster}.spl`) bypassed `common.render_scene` `EffectEngine` (`IntEffectEngine` / `FloatEffectEngine`), always executing its single default Chrome-159-calibrated arithmetic and native span kernels. Additionally, `executor.spl`'s `draw_fill_rect_value` bypassed `_active_engine.blend_pixel`.

## Fix

1. **`src/lib/common/render_scene/{engine_trait,engine_int,engine_float,executor}.spl`**:
   - Exported `EffectEngine`, `IntEffectEngine`/`int_effect_engine`, `FloatEffectEngine`/`float_effect_engine`, `set_effect_engine`, `clear_effect_engine`, `get_effect_engine`, `select_effect_engine`, `SceneExecReceipt`, `execute_scene_to_buffer`, and `execute_scene_to_buffer_receipt`.
   - Fixed `i32`/`u32` boundary conversions in `IntEffectEngine.lerp_channel`/`gradient_color` and `FloatEffectEngine.blend_pixel`/`lerp_channel`/`gradient_color`.
   - Updated `draw_fill_rect_value` in `executor.spl` to delegate translucent blending to `_active_engine.blend_pixel` when an `EffectEngine` is active.
2. **HTML software rasterizer (`simple_web_html_layout_renderer_core.spl`, `simple_web_html_layout_renderer.spl`, `simple_web_html_layout_renderer_paint_{gradients_text,primitives,raster}.spl`)**:
   - Added scoped `web_set_effect_engine_kind` / `web_effect_engine_kind` (`""` default preserves existing Chrome-159 path bit-for-bit; `"int"` dispatches `IntEffectEngine`; `"float"` dispatches `FloatEffectEngine`).
   - Routed pixel blending (`blend_opacity`, `_blend_const_row_opacity_in_place`, `_blend_image_row_in_place`, `_blend_alpha256`, `_blend_cov_row_in_place`, `composite_over_base`, `_fb_blend_pixels_in_place`, `_fb_paint_img_clip`, `_fb_aa_circle_clip`), gradient interpolation (`_gradient_layer_kernel` linear/radial LUTs, `mix_color_vertical_centered`, `linear_gradient_color_at`), and backdrop color-matrix filtering (`_raster_apply_backdrop_color_filter`) through `IntEffectEngine` (integer / 8.8 fixed-point) vs `FloatEffectEngine` (`f64`) when `web_effect_engine_kind()` is non-empty.
3. **`src/lib/gc_async_mut/gpu/browser_engine/browser_renderer.spl` & `backend_screenshot_capture.spl`**:
   - Added `effect_engine_value` to `BrowserRenderer`, `BrowserRenderer.create_with_effect_engine`, `effect_engine_name()`, fail-closed validation on invalid non-empty `effect_engine_value`, and scoped `select_effect_engine` + `web_set_effect_engine_kind` (restored on exit) across `BrowserRenderer.render_html_to_pixels*`.
   - Threaded `engine_kind` from `capture_with_effect_engine` via `_capture_with_backend_and_effect_engine` into `BrowserRenderer.create_with_effect_engine(width, height, "software", engine_kind)`, while continuing to fail closed via `_failed_capture` for unknown engine kinds or invalid dimensions.
4. **Reproducer & prevention spec**:
   - Added `test/01_unit/browser_engine/capture_with_effect_engine_dispatch_spec.spl`.

## Verification

Verified on Windows (`SIMPLE_BINARY=src/compiler_rust/target/bootstrap/simple.exe`, `simple_test_runner.exe --mode=interpreter`):
- `test/01_unit/browser_engine/capture_with_effect_engine_dispatch_spec.spl`: **4 total, 4 passed, 0 failed** (`16880ms`) — verifies `IntEffectEngine` vs `FloatEffectEngine` dispatch, distinct pixel outputs from `capture_with_effect_engine(html, W, H, "int")` vs `"float"`, scope restoration, and fail-closed unknown engine rejection.
- `test/01_unit/browser_engine/browser_renderer_spec.spl`: **4 total, 4 passed, 0 failed**.
- `test/01_unit/lib/common/render_scene/executor_blur_clip_spec.spl`: **2 total, 2 passed, 0 failed** (`553ms`).
- `test/01_unit/lib/common/render_scene/executor_unsupported_receipt_spec.spl`: **2 total, 2 passed, 0 failed** (`478ms`).
- `test/02_integration/rendering/effect_engine_compare_spec.spl`: timed out after >5m in `--mode=interpreter` (10 full 400x300 software HTML renders; pre-existing interpreter perf issue tracked in `effect_glass_screenshot_specs_exceed_solo_timeout_2026-08-19`). `glass_render_e2e_spec.spl` was not run in interpreter mode after that timeout.

Verified on Linux aarch64 (`carbon-bugclose-L3`, `source_sha=086ef679842`, `SEED` `7822808a`, `--mode=interpreter`):
- `test/01_unit/browser_engine/capture_with_effect_engine_dispatch_spec.spl`: **4 total, 4 passed, 0 failed** (`0` skipped).
- Tracking shard transitioned `open -> verification_pending` awaiting compiled/JIT completion of `test/02_integration/rendering/effect_engine_compare_spec.spl`.

## Follow-up Fix: Draw IR / Engine2D HTML Path (2026-12-17)

PR #18129 wired `web_effect_engine_kind()` into the legacy non-text HTML software rasterizer (`simple_web_html_layout_renderer_paint_*`), which `_gradient_html()` hit only because it had no text. Text-containing HTML (including `glass_dark`, `glass_light`, and `build_rendering_stress_html`) routes through `simple_web_engine2d_render_html_presentable` -> `simple_web_layout_render_html_pixels_engine2d` -> Draw IR -> `Engine2D`, where `int` and `float` still produced bit-identical buffers (`int_csum == float_csum`).

1. Moved the scoped override into `src/lib/common/render_scene/executor.spl` (`set_effect_engine_override`, `effect_engine_override`, `effect_engine_override_code`, `effect_engine_override_blend_pixel`, `effect_engine_override_gradient_color`, `effect_engine_override_lerp_channel`) and delegated `web_set_effect_engine_kind` / `web_effect_engine_kind` (`simple_web_html_layout_renderer_core.spl`) to it so `common` and `gc_async_mut` share a single source of truth with zero circular imports and zero overhead when unset (`code == 0`).
2. Wired `effect_engine_override_code()` into `color.spl` (`_blend_rule`), `backend_software.spl` (`draw_gradient_rect_h`, scalar fallback gating on `native_simd_spans` blend, and `draw_image_blend`), `backend_emu.spl` (`emu_draw_gradient_rect`, `emu_draw_gradient_rect_h`, `_emu_gradient_color_at`, `_emu_gradient_color_at_q16`, plus `_emu_lgs_memo_replay`/`_emu_lgs_memo_store` bypass when active), `backend_emu_adv.spl` (`_emu_shadow_px`), `draw_ir_box_effects.spl` (`engine2d_mix256`, `engine2d_backdrop_color_filter_pixels`, `_e2d_src_over`, `_e2d_box_gradient_row_color`), `draw_ir_glass_material.spl` (`_glass_blend_over`, `_glass_saturate`, `_glass_lerp_channel`), and `css_opacity_group.spl` (`css_opacity_group_composite_pixel`).
3. Keyed `_glyph_over_tables` (`engine.spl`) and `web_draw_ir_route_key` / `_web_document_cache_key` (`simple_web_layout_engine2d_fast.spl`) by `effect_engine_override()` only when non-empty, leaving default keys untouched.
4. Added `test/01_unit/browser_engine/capture_with_effect_engine_engine2d_spec.spl` covering 80x60 text+gradient+rgba+shadow HTML, 80x60 `generate_glass_test_html("glass_dark")`, deterministic repeated `"int"` captures, and bit-identical default `capture_with_backend(..., "software")` invariance.

Verified on Linux x86_64 (`bootstrap/simple`, `--no-session-daemon`, 8G cgroup scope, `source_sha=c048e4a13b3`):
- `test/01_unit/browser_engine/capture_with_effect_engine_engine2d_spec.spl`: RED `0/3` before fix (`1:04.33`, 1073744 KB RSS) -> GREEN **3 total, 3 passed, 0 failed** (`1:25.43` wall, 1089836 KB RSS).
- `test/01_unit/browser_engine/capture_with_effect_engine_dispatch_spec.spl`: **4 total, 4 passed, 0 failed** (`0:09.62` wall, 998460 KB RSS).
- `test/01_unit/browser_engine/browser_renderer_spec.spl`: **4 total, 4 passed, 0 failed** (`0:10.25` wall / 1026852 KB RSS vs baseline `0:10.41` / 1023868 KB RSS, `0.985x` wall, `1.003x` RSS).
- `test/01_unit/lib/common/render_scene/executor_blur_clip_spec.spl`: **2 total, 2 passed, 0 failed** (`0:02.28` wall, 356280 KB RSS).
- `test/01_unit/lib/common/render_scene/executor_unsupported_receipt_spec.spl`: **2 total, 2 passed, 0 failed** (`0:02.22` wall, 355788 KB RSS).
- Full-page 400x300 integration specs (`effect_engine_compare_spec.spl` timeout 700s / `glass_render_e2e_spec.spl` timeout 240s) still exceed solo seed-interpreter timeouts (`exit 124`), tracked separately in `effect_glass_screenshot_specs_exceed_solo_timeout_2026-08-19`.

## Linux ARM64 Stage-2 Verification & Closure (2026-12-17, `c9b05a404d3`)

- **Stage-2 pure-Simple compiler fixes (`src/lib/gc_async_mut/gpu/browser_engine/`):**
  - `simple_web_html_layout_renderer_core.spl`: added private helper `fn _web_core_glyph_scale(fs: i32) -> i32:` and switched lines 2147/2599 from `web_glyph_scale` (owned by `paint_primitives.spl` to preserve `web_jit_unique_names_contract_spec.spl`) so Stage-2 HIR resolves cleanly.
  - `backend_screenshot_capture.spl`: unwrapped `clock: FrameClock?` via `match clock: Some(c): c None: default_frame_clock()` (and wrapped `Some(ck)` when forwarding) so Stage-2 MIR lowers `FrameClock` without trait-impl mismatch.
- **Verified on `linux_aarch64` (`simple-seed-tip` `706bbc9d`, `--mode=interpreter --no-session-daemon`):**
  - `test/01_unit/browser_engine/capture_with_effect_engine_dispatch_spec.spl`: **4 total, 4 passed, 0 failed** (`2466ms`).
  - `test/01_unit/rendering` / `test/02_integration/rendering/graphical_backend_capture_spec.spl`: **4 total, 4 passed, 0 failed** (`4867ms`).
  - `test/01_unit/browser_engine/capture_with_effect_engine_engine2d_spec.spl`: **3 total, 3 passed, 0 failed** (`23359ms`).
  - `test/01_unit/lib/gc_async_mut/gpu/browser_engine/web_jit_unique_names_contract_spec.spl`: **5 total, 5 passed, 0 failed**.
  - `test/01_unit/browser_engine/browser_renderer_spec.spl`: **4 total, 4 passed, 0 failed** (`2628ms`, `0:03.40` wall, `1016352 KB` RSS).
- **Verified on Stage-2 ARM64 LLVM (`9320c88e`, `SIMPLE_NATIVE_RUNTIME_BUNDLE=core-c`, `b1_probe`, sha256 `6e935d5fec2197baa629a922773e97e06002351bbff3b34d861239155fa3b8b1`):**
  - `BUILD_RC=0` (`22:35.59` wall, `13914640 KB` RSS), `RUN_RC=0` (`0:06.04` wall, `1319432 KB` RSS):
  - `grad ok=true/true csum=1851882943/443933038 ex=5000 tol=10000`
  - `txt ok=true/true/true sw=946565593/946565593 csum=101843084/98628456/101843084 ex=2608 tol=10000`
  - `glass ok=true/true csum=567348490/530307740 ex=9997 tol=10000`
  - `bogus ok=false err=unknown effect engine scope=`
- **Closure:** Transitioned `fixed -> closed` under Tracking v2 §9/§10 (`allowed_common_global`).
