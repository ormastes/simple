# web_render_button_device_label_width_skips_measure_cap_2026-11-28

- Bug ID: `web_render_button_device_label_width_skips_measure_cap_2026-11-28`
- Status: CLOSED (P3)
- Priority: P3
- Canonical record: [doc/08_tracking/bug/db/web_render_button_device_label_width_skips_measure_cap_2026-11-28.sdn](db/web_render_button_device_label_width_skips_measure_cap_2026-11-28.sdn) (exact ID `web_render_button_device_label_width_skips_measure_cap_2026-11-28`).
- Source: [src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer_layout_foundation.spl](../../../src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer_layout_foundation.spl); historical source line `1004`.
- Existing cited test: no exact test path recorded in the canonical source row.

This is a registration index for the existing canonical record, not a new defect, alias, or verification receipt. Lifecycle and priority are copied unchanged from the canonical row. No test was run and no fix or closure is asserted by this note.

## 2026-12-08 ARM64 Linux verification (A3-V3)

- **Status:** `wait-verify`
- `test/01_unit/browser_engine/button_input_device_width_chrome159_spec.spl` timed out (>50s) in the Rust seed interpreter on `thor`.
- Pending: compiled/native verification of `button_input_device_width_chrome159_spec.spl`.

## Update 2026-12-21 (Wave H3 verification, CLOSED (P3))

- Verified on `linux_aarch64` (`<tip-seed>`, SHA-256 `a9bafa3a887e5b404833def296a388fc7d18c2f382d51c12838879195aca476c`, base `0c85b401ff89d60236981a5f0caab5b2d4fdec65`, `--mode=interpreter`):
  - Source check: `src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer_layout_foundation.spl:1397` enforces `FORM_CONTROL_MEASURE_MAX_PX` in the `k > 1` branch.
  - `test/01_unit/browser_engine/button_input_device_width_chrome159_spec.spl`: `6 total, 6 passed, 0 failed` (`1m4.729s`, `RC=0`).
  - `test/01_unit/browser_engine/button_label_width_chrome159_spec.spl`: `6 total, 6 passed, 0 failed, 1 skipped` (host font availability; `11.120s`, `RC=0`).
- Classified `common/reviewed` (`app_lib.ui`).
- Evidence: [wave_h3_p3_seed_interp_vp_2026-12-21.md](../evidence/wave_h3_p3_seed_interp_vp_2026-12-21.md).
- Closed (`Status: CLOSED (P3)`).
