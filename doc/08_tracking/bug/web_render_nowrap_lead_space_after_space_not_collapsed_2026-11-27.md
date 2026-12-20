# web_render_nowrap_lead_space_after_space_not_collapsed_2026-11-27

- Bug ID: `web_render_nowrap_lead_space_after_space_not_collapsed_2026-11-27`
- Status: fixed
- Priority: P3
- Canonical record: [doc/08_tracking/bug/db/web_render_nowrap_lead_space_after_space_not_collapsed_2026-11-27.sdn](db/web_render_nowrap_lead_space_after_space_not_collapsed_2026-11-27.sdn) (exact ID `web_render_nowrap_lead_space_after_space_not_collapsed_2026-11-27`).
- Source: [src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer_layout_engine.spl](../../../src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer_layout_engine.spl); historical source line `4749`.
- Existing cited test: [test/01_unit/browser_engine/layout_engine_w5_5_chrome159_fixes_spec.spl](../../../test/01_unit/browser_engine/layout_engine_w5_5_chrome159_fixes_spec.spl).

This is a registration index for the existing canonical record, not a new defect, alias, or verification receipt. Lifecycle and priority are copied unchanged from the canonical row. No test was run and no fix or closure is asserted by this note.

## 2026-12-08 ARM64 Linux verification (A3-V4)

- **Status:** `fixed`
- `test/01_unit/browser_engine/inline_nowrap_lead_space_collapse_spec.spl`: 3/3 PASS (13s, `--mode=interpreter`)
- `test/01_unit/browser_engine/inline_pen_collapsed_space_spec.spl`: 6/6 PASS (16s, `--mode=interpreter`)
