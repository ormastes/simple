# web_render_rtl_run_pen_phase_residual_2026-11-28

- Bug ID: `web_render_rtl_run_pen_phase_residual_2026-11-28`
- Status: fixed
- Priority: P3
- Canonical record: [doc/08_tracking/bug/db/web_render_rtl_run_pen_phase_residual_2026-11-28.sdn](db/web_render_rtl_run_pen_phase_residual_2026-11-28.sdn) (exact ID `web_render_rtl_run_pen_phase_residual_2026-11-28`).
- Source: [src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer_paint_draw_ir.spl](../../../src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer_paint_draw_ir.spl); historical source line `1009`.
- Existing cited test: [test/01_unit/browser_engine/rtl_run_pen_phase_chrome159_spec.spl](../../../test/01_unit/browser_engine/rtl_run_pen_phase_chrome159_spec.spl).

This is a registration index for the existing canonical record, not a new defect, alias, or verification receipt. Lifecycle and priority are copied unchanged from the canonical row. No test was run and no fix or closure is asserted by this note.

## 2026-12-08 ARM64 Linux verification (A3-V4)

- **Status:** `fixed`
- Source fix: removed stale `not text_run_aligns_line_left(st)` guard in `src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer_layout_engine.spl:8396` so wrapped RTL/non-left-aligned `#text` runs wrap normally.
- `test/01_unit/browser_engine/rtl_run_pen_phase_chrome159_spec.spl`: 5/5 PASS (18s, `--mode=interpreter`)
- `test/01_unit/browser_engine/text_align_pen_phase_chrome159_spec.spl`: 12/12 PASS (26s, `--mode=interpreter`)
