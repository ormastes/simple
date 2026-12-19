# web_render_button_huge_font_label_5px_low_2026-11-28

- Bug ID: `web_render_button_huge_font_label_5px_low_2026-11-28`
- Status: wait-verify
- Priority: P3
- Canonical record: [doc/08_tracking/bug/db/web_render_button_huge_font_label_5px_low_2026-11-28.sdn](db/web_render_button_huge_font_label_5px_low_2026-11-28.sdn) (exact ID `web_render_button_huge_font_label_5px_low_2026-11-28`).
- Source: [src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer_layout_text.spl](../../../src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer_layout_text.spl); historical source line `1`.
- Existing cited test: no exact test path recorded in the canonical source row.

This is a registration index for the existing canonical record, not a new defect, alias, or verification receipt. Lifecycle and priority are copied unchanged from the canonical row. No test was run and no fix or closure is asserted by this note.

## 2026-12-08 ARM64 Linux verification (A3-V3)

- **Status:** `wait-verify`
- `test/01_unit/browser_engine/form_control_sizing_label_chrome159_spec.spl` timed out (>50s) in the Rust seed interpreter on `thor`.
- Pending: compiled/native verification of `form_control_sizing_label_chrome159_spec.spl`.

## 2026-12-19 Lane G2 receipt (`thor`, `4157005c745`)

- `SEED_TIP` (`59dced1d`) `test test/01_unit/browser_engine/form_control_sizing_label_chrome159_spec.spl --mode=interpreter --timeout 600 --no-session-daemon`: `rc=5` (`child-timeout budget_ms=600000`).
- Status remains `verification_pending` (`wait-verify`) awaiting compiled/native verification.
