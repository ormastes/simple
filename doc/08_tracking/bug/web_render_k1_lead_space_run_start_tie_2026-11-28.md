# web_render_k1_lead_space_run_start_tie_2026-11-28

- Bug ID: `web_render_k1_lead_space_run_start_tie_2026-11-28`
- Status: wait-verify
- Priority: P3
- Canonical record: [doc/08_tracking/bug/db/web_render_k1_lead_space_run_start_tie_2026-11-28.sdn](db/web_render_k1_lead_space_run_start_tie_2026-11-28.sdn) (exact ID `web_render_k1_lead_space_run_start_tie_2026-11-28`).
- Source: [src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer_layout_engine.spl](../../../src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer_layout_engine.spl); historical source line `5075`.
- Existing cited test: no exact test path recorded in the canonical source row.

This is a registration index for the existing canonical record, not a new defect, alias, or verification receipt. Lifecycle and priority are copied unchanged from the canonical row. No test was run and no fix or closure is asserted by this note.

## 2026-12-08 ARM64 Linux verification (A3-V4)

- **Status:** `wait-verify`
- `test/01_unit/browser_engine/lcd_quarter_phase_tie_chrome159_spec.spl`: 1/1 PASS (17s, `--mode=interpreter`)
- `test/01_unit/browser_engine/inline_pen_origin_layout_unit_drift_chrome159_spec.spl`: 2/2 PASS (20s, `--mode=interpreter`)
- `test/01_unit/browser_engine/inline_item_layoutunit_ceil_pen_chrome159_spec.spl`: 1/1 PASS (31s, `--mode=interpreter`)
- `test/01_unit/browser_engine/inline_lead_space_run_pen_phase_k4_chrome159_spec.spl`: timed out at 120s (`RC=124`) under `--mode=interpreter`; 1x Chrome catalog check (`scripts/check/check-chrome-catalog-pixel-diff.shs`) and compiled k=4 run remain pending.
