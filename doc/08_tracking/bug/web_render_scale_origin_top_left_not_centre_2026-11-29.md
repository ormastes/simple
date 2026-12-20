# web_render_scale_origin_top_left_not_centre_2026-11-29

- Bug ID: `web_render_scale_origin_top_left_not_centre_2026-11-29`
- Status: wait-verify
- Priority: P3
- Canonical record: [doc/08_tracking/bug/db/web_render_scale_origin_top_left_not_centre_2026-11-29.sdn](db/web_render_scale_origin_top_left_not_centre_2026-11-29.sdn) (exact ID `web_render_scale_origin_top_left_not_centre_2026-11-29`).
- Source: [src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer_decl_apply.spl](../../../src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer_decl_apply.spl); historical source line `1505`.
- Existing cited test: [test/01_unit/browser_engine/css_scale_decimal_chrome159_spec.spl](../../../test/01_unit/browser_engine/css_scale_decimal_chrome159_spec.spl).

This is a registration index for the existing canonical record, not a new defect, alias, or verification receipt. Lifecycle and priority are copied unchanged from the canonical row. No test was run and no fix or closure is asserted by this note.

## 2026-12-08 ARM64 Linux verification (A3-V4)

- **Status:** `wait-verify`
- `test/01_unit/browser_engine/css_scale_decimal_chrome159_spec.spl`: 6/6 PASS (84s, `--mode=interpreter`)
- `test/01_unit/browser_engine/css_scale_float_precision_chrome159_spec.spl`: 2/2 PASS (27s, `--mode=interpreter`)
- Pending per shard log 2: paint-time scale origin for in-flow boxes, combined quarter-turn `rotate`, and non-default `transform-origin`.
