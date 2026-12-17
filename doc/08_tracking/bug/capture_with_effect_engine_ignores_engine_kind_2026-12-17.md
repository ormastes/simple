# `capture_with_effect_engine` ignores `engine_kind` and always renders default software backend (2026-12-17)

**Status:** resolved (P2 — unit & render_scene specs verified; full-scene integration specs exceed solo interpreter timeout)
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
