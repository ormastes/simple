# web_render_sized_button_label_center_subpixel_2026-11-29

- Bug ID: `web_render_sized_button_label_center_subpixel_2026-11-29`
- Status: OPEN (P3)
- Priority: P3
- Canonical record: [doc/08_tracking/bug/db/web_render_sized_button_label_center_subpixel_2026-11-29.sdn](db/web_render_sized_button_label_center_subpixel_2026-11-29.sdn) (exact ID `web_render_sized_button_label_center_subpixel_2026-11-29`).
- Source: [src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer_layout_foundation.spl](../../../src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer_layout_foundation.spl); historical source line `1828`.
- Existing cited test: [test/01_unit/browser_engine/button_input_percent_width_chrome159_spec.spl](../../../test/01_unit/browser_engine/button_input_percent_width_chrome159_spec.spl).

This is a registration index for the existing canonical record, not a new defect, alias, or verification receipt. Lifecycle and priority are copied unchanged from the canonical row. No test was run and no fix or closure is asserted by this note.

## 2026-12-08 — ARM64 Linux P3 audit (a3-5)

- Reverted stale `fixing` status (no `bug_fix_claims` row since 2026-11-29) to `open`.
- Fractional-width `<input>` button `pen_origin_milli` (`box_frac_w != 0` in `_html_draw_ir_input_label_pen_milli`, `paint_draw_ir.spl`) remains unimplemented per the 2026-11-29 log.
- Under `bin/local/simple --mode=interpreter`, `button_input_percent_width_chrome159_spec.spl` (0/4) and `form_control_sizing_label_chrome159_spec.spl` (0/7) currently error with `semantic: undefined field '_handle': cannot access field on value of type 'i64'` in `font_renderer.spl`.
