# web_render_huge_font_caps_not_unified_and_tile_cost_2026-11-29

- Bug ID: `web_render_huge_font_caps_not_unified_and_tile_cost_2026-11-29`
- Status: wait-verify
- Priority: P3
- Canonical record: [doc/08_tracking/bug/db/web_render_huge_font_caps_not_unified_and_tile_cost_2026-11-29.sdn](db/web_render_huge_font_caps_not_unified_and_tile_cost_2026-11-29.sdn) (exact ID `web_render_huge_font_caps_not_unified_and_tile_cost_2026-11-29`).
- Source: [src/lib/gc_async_mut/gpu/engine2d/engine.spl](../../../src/lib/gc_async_mut/gpu/engine2d/engine.spl); historical source line `3998`.
- Existing cited test: no exact test path recorded in the canonical source row.

This is a registration index for the existing canonical record, not a new defect, alias, or verification receipt. Lifecycle and priority are copied unchanged from the canonical row. No test was run and no fix or closure is asserted by this note.

## 2026-12-08 ARM64 Linux verification (A3-V4)

- **Status:** `wait-verify`
- `test/01_unit/browser_engine/huge_font_caps_unified_chrome159_spec.spl`: timed out at 300s (`RC=124`) under `--mode=interpreter` (1000x900/1100x900/3200x1200 k=4 pixel renders); awaiting compiled/native test run.
