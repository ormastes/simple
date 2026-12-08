# web_render_nbsp_only_line_zero_height_2026-11-29

- Bug ID: `web_render_nbsp_only_line_zero_height_2026-11-29`
- Status: fixed
- Priority: P3
- Canonical record: [doc/08_tracking/bug/db/web_render_nbsp_only_line_zero_height_2026-11-29.sdn](db/web_render_nbsp_only_line_zero_height_2026-11-29.sdn) (exact ID `web_render_nbsp_only_line_zero_height_2026-11-29`).
- Source: [src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer_layout_text.spl](../../../src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer_layout_text.spl); historical source line `0`.
- Existing cited test: no exact test path recorded in the canonical source row.

This is a registration index for the existing canonical record, not a new defect, alias, or verification receipt. Lifecycle and priority are copied unchanged from the canonical row. No test was run and no fix or closure is asserted by this note.

## 2026-12-08 ARM64 Linux verification (A3-V4)

- **Status:** `fixed`
- `test/01_unit/browser_engine/nbsp_only_line_height_chrome159_spec.spl`: 2/2 PASS (23s, `--mode=interpreter`)
- `test/01_unit/browser_engine/lone_nbsp_height_chrome159_spec.spl`: 5/5 PASS (71s, `--mode=interpreter`)
