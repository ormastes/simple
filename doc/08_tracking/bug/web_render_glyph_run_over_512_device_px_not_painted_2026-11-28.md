# web_render_glyph_run_over_512_device_px_not_painted_2026-11-28

- Bug ID: `web_render_glyph_run_over_512_device_px_not_painted_2026-11-28`
- Status: wait-verify
- Priority: P3
- Canonical record: [doc/08_tracking/bug/db/web_render_glyph_run_over_512_device_px_not_painted_2026-11-28.sdn](db/web_render_glyph_run_over_512_device_px_not_painted_2026-11-28.sdn) (exact ID `web_render_glyph_run_over_512_device_px_not_painted_2026-11-28`).
- Source: [src/lib/nogc_sync_mut/text_layout/font_renderer.spl](../../../src/lib/nogc_sync_mut/text_layout/font_renderer.spl); historical source line `1`.
- Existing cited test: no exact test path recorded in the canonical source row.

This is a registration index for the existing canonical record, not a new defect, alias, or verification receipt. Lifecycle and priority are copied unchanged from the canonical row. No test was run and no fix or closure is asserted by this note.

## 2026-12-08 ARM64 Linux verification (A3-V4)

- **Status:** `wait-verify`
- `test/01_unit/browser_engine/font_cache_key_size_chrome159_spec.spl`: 5/5 PASS (12s, `--mode=interpreter`)
- `test/01_unit/browser_engine/raster_font_cache_key_size_chrome159_spec.spl`: 1/1 PASS (11s, `--mode=interpreter`)
- `test/01_unit/browser_engine/glyph_run_over_512_device_px_chrome159_spec.spl`: timed out at 300s (`RC=124`) under `--mode=interpreter` (1300x1300 and 3200x1200 k=4 pixel scans); awaiting compiled/native test run.
