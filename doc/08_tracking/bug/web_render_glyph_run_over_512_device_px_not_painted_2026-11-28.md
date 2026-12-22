# web_render_glyph_run_over_512_device_px_not_painted_2026-11-28

- Bug ID: `web_render_glyph_run_over_512_device_px_not_painted_2026-11-28`
- Status: FIXED (closed 2026-12-22, lane-vp-5)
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

## 2026-12-21 ARM64 Linux verification (Wave I2)

- **Status:** `wait-verify` (HOLD — `verification_pending`)
- Base: `ec3a81ca2d421df1d3d027f71ec4217c8ce04626`; seed: `<tip-seed>` (`sha256=c72b931ea488489cc2d7e59a71ba7650acdd5d572a24d64ab5dee90f9a16fc0e`)
- `test/01_unit/browser_engine/font_cache_key_size_chrome159_spec.spl`: 5/5 PASS (7s, `RC=0`, `--mode=interpreter`)
- `test/01_unit/browser_engine/raster_font_cache_key_size_chrome159_spec.spl`: 1/1 PASS (6s, `RC=0`, `--mode=interpreter`)
- `test/01_unit/browser_engine/glyph_run_over_512_device_px_chrome159_spec.spl`: timed out at 165s (`RC=124`, `SIMPLE_TEST_RUNNER_PER_FILE_TIMEOUT=150`) under `--mode=interpreter`; requires compiled/native test runner verification.
- Evidence: [doc/08_tracking/evidence/wave_i2_p3_web_render_a_2026-12-21.md](../evidence/wave_i2_p3_web_render_a_2026-12-21.md)

## 2026-12-22 Closure Verification (`lane-vp-5`, `linux_aarch64`)

- **Status:** `closed` (`fixed`) on `source_sha=209b2a75a3a916d11b21120f51ce8936fa42be07` (seed SHA-256 `8fa24ec3f70f7103e1b59f238edf6d55e88568f2faa5bcbda5d64ee35d58eb11`).
- **Fix:** `src/lib/nogc_sync_mut/text_layout/font_renderer.spl` tracks `self.staged_atlas_empty` and retains `defer_cells` across atlas reset before falling back to non-deferred staging; added `# @jit_spec_entry`.
- **Reproducer spec:** `test/01_unit/browser_engine/glyph_run_over_512_device_px_chrome159_spec.spl` -> **9/9 PASS** (`--mode=interpreter`).
- **Prevention specs:** `test/01_unit/browser_engine/font_cache_key_size_chrome159_spec.spl` (**5/5 PASS**), `test/01_unit/browser_engine/raster_font_cache_key_size_chrome159_spec.spl` (**1/1 PASS**), `test/01_unit/lib/nogc_sync_mut/text_layout/first_run_atlas_visible_spec.spl` (**4/4 PASS**).
- **Evidence:** [doc/08_tracking/evidence/vp_close_wave1_lane5_2026-12-22.md](../evidence/vp_close_wave1_lane5_2026-12-22.md)
