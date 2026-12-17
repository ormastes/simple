# `capture_with_effect_engine` ignores `engine_kind` and always renders default software backend (2026-12-17)

**Status:** open (P2)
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
