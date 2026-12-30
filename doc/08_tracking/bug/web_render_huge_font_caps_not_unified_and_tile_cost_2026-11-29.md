# web_render_huge_font_caps_not_unified_and_tile_cost_2026-11-29

- Bug ID: `web_render_huge_font_caps_not_unified_and_tile_cost_2026-11-29`
- Status: FIXED (closed 2026-12-22, lane-vp-5)
- Priority: P3
- Canonical record: [doc/08_tracking/bug/db/web_render_huge_font_caps_not_unified_and_tile_cost_2026-11-29.sdn](db/web_render_huge_font_caps_not_unified_and_tile_cost_2026-11-29.sdn) (exact ID `web_render_huge_font_caps_not_unified_and_tile_cost_2026-11-29`).
- Source: [src/lib/gc_async_mut/gpu/engine2d/engine.spl](../../../src/lib/gc_async_mut/gpu/engine2d/engine.spl); historical source line `3998`.
- Existing cited test: no exact test path recorded in the canonical source row.

This is a registration index for the existing canonical record, not a new defect, alias, or verification receipt. Lifecycle and priority are copied unchanged from the canonical row. No test was run and no fix or closure is asserted by this note.

## 2026-12-08 ARM64 Linux verification (A3-V4)

- **Status:** `wait-verify`
- `test/01_unit/browser_engine/huge_font_caps_unified_chrome159_spec.spl`: timed out at 300s (`RC=124`) under `--mode=interpreter` (1000x900/1100x900/3200x1200 k=4 pixel renders); awaiting compiled/native test run.

## 2026-12-21 ARM64 Linux verification (Wave I2)

- **Status:** `wait-verify` (HOLD — `verification_pending`)
- Base: `ec3a81ca2d421df1d3d027f71ec4217c8ce04626`; seed: `<tip-seed>` (`sha256=c72b931ea488489cc2d7e59a71ba7650acdd5d572a24d64ab5dee90f9a16fc0e`)
- `test/01_unit/browser_engine/font_cache_key_size_chrome159_spec.spl`: 5/5 PASS (7s, `RC=0`, `--mode=interpreter`)
- `test/01_unit/browser_engine/raster_font_cache_key_size_chrome159_spec.spl`: 1/1 PASS (6s, `RC=0`, `--mode=interpreter`)
- `test/01_unit/browser_engine/huge_font_caps_unified_chrome159_spec.spl`: timed out at 165s (`RC=124`, `SIMPLE_TEST_RUNNER_PER_FILE_TIMEOUT=150`) under `--mode=interpreter`; requires compiled/native test runner verification.
- Evidence: [doc/08_tracking/evidence/wave_i2_p3_web_render_a_2026-12-21.md](../evidence/wave_i2_p3_web_render_a_2026-12-21.md)

## 2026-12-22 Closure Verification (`lane-vp-5`, `linux_aarch64`)

- **Status:** `closed` (`fixed`) on `source_sha=209b2a75a3a916d11b21120f51ce8936fa42be07` (seed SHA-256 `8fa24ec3f70f7103e1b59f238edf6d55e88568f2faa5bcbda5d64ee35d58eb11`).
- **Fix:** `src/lib/nogc_sync_mut/text_layout/font_renderer.spl` atlas-reset deferral fix; added `# @jit_spec_entry`.
- **Reproducer spec:** `test/01_unit/browser_engine/huge_font_caps_unified_chrome159_spec.spl` -> **12/12 PASS** (`--mode=interpreter`).
- **Prevention specs:** `test/01_unit/browser_engine/font_cache_key_size_chrome159_spec.spl` (**5/5 PASS**), `test/01_unit/browser_engine/raster_font_cache_key_size_chrome159_spec.spl` (**1/1 PASS**), `test/01_unit/lib/nogc_sync_mut/text_layout/first_run_atlas_visible_spec.spl` (**4/4 PASS**).
- **Evidence:** [doc/08_tracking/evidence/vp_close_wave1_lane5_2026-12-22.md](../evidence/vp_close_wave1_lane5_2026-12-22.md)
