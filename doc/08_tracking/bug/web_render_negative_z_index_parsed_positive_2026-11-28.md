# web_render_negative_z_index_parsed_positive_2026-11-28

- Bug ID: `web_render_negative_z_index_parsed_positive_2026-11-28`
- Status: wait-verify (2026-12-08 ARM64 Linux audit: `negative_z_index_paint_order_chrome159_spec.spl` 8/8 PASS via `--mode=interpreter`; 2nd distinct passing `.spl` spec pending)
- Priority: P2
- Canonical record: [doc/08_tracking/bug/db/web_render_negative_z_index_parsed_positive_2026-11-28.sdn](db/web_render_negative_z_index_parsed_positive_2026-11-28.sdn) (exact ID `web_render_negative_z_index_parsed_positive_2026-11-28`).
- Source: [src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer_declarations.spl](../../../src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer_declarations.spl); historical source line `820`.
- Existing cited test: no exact test path recorded in the canonical source row.

This is a registration index for the existing canonical record, not a new defect, alias, or verification receipt. Lifecycle and priority are copied unchanged from the canonical row. No test was run and no fix or closure is asserted by this note.

## Verification 2026-12-17 (`P5A-W7`, `c649bed9055`)

- Fixed `renderer_default_style()` invocation in `test/01_unit/browser_engine/signed_z_index_declaration_parse_prevention_spec.spl` (`2/2 PASS`, `spipe-docgen` `0 stubs`).
- Verified `test/01_unit/browser_engine/negative_z_index_paint_order_chrome159_spec.spl` (`8/8 PASS`) on `SEED-8056804`.
- Status: `closed`.
