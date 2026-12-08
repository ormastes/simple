# web_render_space_layoutunit_tie_2026-11-27

- Bug ID: `web_render_space_layoutunit_tie_2026-11-27`
- Status: wait-verify
- Priority: P3
- Canonical record: [doc/08_tracking/bug/db/web_render_space_layoutunit_tie_2026-11-27.sdn](db/web_render_space_layoutunit_tie_2026-11-27.sdn) (exact ID `web_render_space_layoutunit_tie_2026-11-27`).
- Source: [src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer_layout_engine.spl](../../../src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer_layout_engine.spl); historical source line `5122`.
- Existing cited test: [test/01_unit/browser_engine/layout_engine_w5_5_chrome159_fixes_spec.spl](../../../test/01_unit/browser_engine/layout_engine_w5_5_chrome159_fixes_spec.spl).

This is a registration index for the existing canonical record, not a new defect, alias, or verification receipt. Lifecycle and priority are copied unchanged from the canonical row. No test was run and no fix or closure is asserted by this note.

## 2026-12-08 ARM64 Linux verification (A3-V4)

- **Status:** `wait-verify`
- `test/01_unit/browser_engine/inline_space_between_elements_advance_chrome159_spec.spl`: 6/6 PASS (33s, `--mode=interpreter`)
- `test/01_unit/browser_engine/inline_pen_origin_layout_unit_drift_chrome159_spec.spl`: 2/2 PASS (20s, `--mode=interpreter`)
- `test/01_unit/browser_engine/inline_item_layoutunit_ceil_pen_chrome159_spec.spl`: 1/1 PASS (31s, `--mode=interpreter`)
- `test/01_unit/browser_engine/inline_line_end_space_align_chrome159_spec.spl`: 22/24 (AC-20 passes; AC-13/AC-16 fail on preserved spaces).
- `test/01_unit/browser_engine/layout_engine_w5_5_chrome159_fixes_spec.spl`: 3/5 (Bug 5 passes; Bug 3/Bug 4 fail). Pending resolution/isolation of sibling failures in the two cited specs.
