# textarea_4x_device_height_not_in_ancestor_2026-11-27

- Bug ID: `textarea_4x_device_height_not_in_ancestor_2026-11-27`
- Status: wait-verify
- Priority: P3
- Canonical record: [doc/08_tracking/bug/db/textarea_4x_device_height_not_in_ancestor_2026-11-27.sdn](db/textarea_4x_device_height_not_in_ancestor_2026-11-27.sdn) (exact ID `textarea_4x_device_height_not_in_ancestor_2026-11-27`).
- Source: [src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer_layout_engine.spl](../../../src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer_layout_engine.spl); historical source line `2006`.
- Existing cited test: [test/01_unit/browser_engine/layout_engine_w5_5_chrome159_fixes_spec.spl](../../../test/01_unit/browser_engine/layout_engine_w5_5_chrome159_fixes_spec.spl).

This is a registration index for the existing canonical record, not a new defect, alias, or verification receipt. Lifecycle and priority are copied unchanged from the canonical row. No test was run and no fix or closure is asserted by this note.

## 2026-12-08 ARM64 Linux verification (A3-V3)

- **Status:** `wait-verify`
- After fixing `font_renderer.spl` (`mutex_new_gate(0)`), `test/01_unit/browser_engine/layout_engine_w5_5_chrome159_fixes_spec.spl` Bug 1 PASS (3/5 overall; Bug 3 & 4 fail) and `test/01_unit/browser_engine/overflow_hidden_fractional_clip_4x_chrome159_spec.spl` 4/4 PASS (`--mode=interpreter`).
- `test/01_unit/browser_engine/textarea_value_clip_chrome159_spec.spl` timed out (>50s) in the Rust seed interpreter on `thor`.
- Pending: compiled/native verification of `textarea_value_clip_chrome159_spec.spl` against Linux Chrome 159 TTF assets.
