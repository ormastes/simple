# web_render_class_translate_dropped_by_inline_insets_2026-11-29

- Bug ID: `web_render_class_translate_dropped_by_inline_insets_2026-11-29`
- Status: CLOSED (2026-12-19 Lane G2: verified 18/18 + 3/3 PASS on `SEED_TIP` with `--timeout 600 --no-session-daemon`)
- Priority: P3
- Canonical record: [doc/08_tracking/bug/db/web_render_class_translate_dropped_by_inline_insets_2026-11-29.sdn](db/web_render_class_translate_dropped_by_inline_insets_2026-11-29.sdn) (exact ID `web_render_class_translate_dropped_by_inline_insets_2026-11-29`).
- Source: [src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer_decl_apply.spl](../../../src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer_decl_apply.spl); historical source line `1395`.
- Existing cited test: no exact test path recorded in the canonical source row.

This is a registration index for the existing canonical record, not a new defect, alias, or verification receipt. Lifecycle and priority are copied unchanged from the canonical row. No test was run and no fix or closure is asserted by this note.

## 2026-12-08 ARM64 Linux verification (A3-V3)

- **Status:** `wait-verify`
- `test/01_unit/browser_engine/layout_transform_inset_em_height_chrome159_spec.spl` timed out (>50s) in the Rust seed interpreter on `thor`.
- Pending: compiled/native verification of `layout_transform_inset_em_height_chrome159_spec.spl`.

## 2026-12-19 Lane G2 closure verification (`thor`, `4157005c745`)

- **Status:** `CLOSED`
- `SEED_TIP` (`59dced1d`) `test test/01_unit/browser_engine/layout_transform_inset_em_height_chrome159_spec.spl --mode=interpreter --timeout 600 --no-session-daemon`: `18 total, 18 passed, 0 failed` (`rc=0`).
- `SEED_TIP` (`59dced1d`) `test test/01_unit/browser_engine/abspos_transform_translate_chrome159_spec.spl --mode=interpreter --timeout 600 --no-session-daemon`: `3 total, 3 passed, 0 failed` (`rc=0`).
