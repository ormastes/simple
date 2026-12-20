# web_render_button_device_label_width_skips_measure_cap_2026-11-28

- Bug ID: `web_render_button_device_label_width_skips_measure_cap_2026-11-28`
- Status: wait-verify
- Priority: P3
- Canonical record: [doc/08_tracking/bug/db/web_render_button_device_label_width_skips_measure_cap_2026-11-28.sdn](db/web_render_button_device_label_width_skips_measure_cap_2026-11-28.sdn) (exact ID `web_render_button_device_label_width_skips_measure_cap_2026-11-28`).
- Source: [src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer_layout_foundation.spl](../../../src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer_layout_foundation.spl); historical source line `1004`.
- Existing cited test: no exact test path recorded in the canonical source row.

This is a registration index for the existing canonical record, not a new defect, alias, or verification receipt. Lifecycle and priority are copied unchanged from the canonical row. No test was run and no fix or closure is asserted by this note.

## 2026-12-08 ARM64 Linux verification (A3-V3)

- **Status:** `wait-verify`
- `test/01_unit/browser_engine/button_input_device_width_chrome159_spec.spl` timed out (>50s) in the Rust seed interpreter on `thor`.
- Pending: compiled/native verification of `button_input_device_width_chrome159_spec.spl`.
