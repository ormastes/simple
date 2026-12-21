# Wave I2 Verification Evidence — Browser Engine / Web Render P3 VP Batch A (2026-12-21)

- **Lane:** Wave I2 (`wave-i2-p3-web-render-a`)
- **Base (`I_BASE`):** `ec3a81ca2d421df1d3d027f71ec4217c8ce04626`
- **Host / Environment:** `linux_aarch64` (NVIDIA GB10, no Chrome binary on `PATH`)
- **Seed Binary:** `<tip-seed>` (Rust bootstrap seed, no `cargo` run in Wave I2)
- **Seed SHA-256:** `c72b931ea488489cc2d7e59a71ba7650acdd5d572a24d64ab5dee90f9a16fc0e`
- **Test command:** `SIMPLE_LIB=src SIMPLE_TEST_RUNNER_PER_FILE_TIMEOUT=150 timeout 165 <tip-seed> test <spec> --mode=interpreter`
- **Execution mode:** `interpreter` (plain in-process `describe`/`it` specs)

## Summary

| Bug ID | Disposition | Classification | Primary Spec Result | Companion / New Spec Results |
|--------|-------------|----------------|---------------------|------------------------------|
| `web_render_glyph_run_over_512_device_px_not_painted_2026-11-28` | **HOLD** (`verification_pending`) | `common` / `app_lib.ui` / `reviewed` | `glyph_run_over_512_device_px_chrome159_spec.spl`: TIMEOUT `RC=124` (165s) | `font_cache_key_size_chrome159_spec.spl` 5/5 PASS (7s); `raster_font_cache_key_size_chrome159_spec.spl` 1/1 PASS (6s) |
| `web_render_huge_font_caps_not_unified_and_tile_cost_2026-11-29` | **HOLD** (`verification_pending`) | `common` / `app_lib.ui` / `reviewed` | `huge_font_caps_unified_chrome159_spec.spl`: TIMEOUT `RC=124` (165s) | `font_cache_key_size_chrome159_spec.spl` 5/5 PASS (7s); `raster_font_cache_key_size_chrome159_spec.spl` 1/1 PASS (6s) |
| `web_render_k1_lead_space_run_start_tie_2026-11-28` | **CLOSED** (`fixed`) | `common` / `app_lib.ui` / `reviewed` | `inline_lead_space_run_pen_phase_k4_chrome159_spec.spl`: 2/2 PASS (100s, `RC=0`) | `lcd_quarter_phase_long_run_chrome159_spec.spl` 2/2 PASS (11s); `lcd_quarter_phase_tie_chrome159_spec.spl` 1/1 PASS (7s); `inline_pen_origin_layout_unit_drift_chrome159_spec.spl` 2/2 PASS (14s); `inline_item_layoutunit_ceil_pen_chrome159_spec.spl` 1/1 PASS (12s) |
| `web_render_relative_percent_insets_resolved_as_px_2026-11-29` | **HOLD** (`verification_pending`) | `common` / `app_lib.ui` / `reviewed` | `relative_percent_insets_chrome159_spec.spl`: 10/10 PASS (39s, `RC=0`) | **New** `relative_percent_insets_prevention_chrome159_spec.spl` 4/4 PASS (9s); `abspos_percent_insets_containing_block_chrome159_spec.spl` 4/4 PASS (44s); `css_length_percent_insets_chrome159_spec.spl` 2/2 PASS (15s) |

## Live Spec Execution Table

| Spec | Executed | Passed | Failed | Exit Code | Elapsed | Execution Mode |
|------|----------|--------|--------|-----------|---------|----------------|
| `test/01_unit/browser_engine/font_cache_key_size_chrome159_spec.spl` | 5 | 5 | 0 | `0` | 7s | `interpreter` |
| `test/01_unit/browser_engine/raster_font_cache_key_size_chrome159_spec.spl` | 1 | 1 | 0 | `0` | 6s | `interpreter` |
| `test/01_unit/browser_engine/glyph_run_over_512_device_px_chrome159_spec.spl` | 0 (timeout) | 0 | 0 | `124` | 165s | `interpreter` |
| `test/01_unit/browser_engine/huge_font_caps_unified_chrome159_spec.spl` | 0 (timeout) | 0 | 0 | `124` | 165s | `interpreter` |
| `test/01_unit/browser_engine/inline_lead_space_run_pen_phase_k4_chrome159_spec.spl` | 2 | 2 | 0 | `0` | 100s | `interpreter` |
| `test/01_unit/browser_engine/lcd_quarter_phase_long_run_chrome159_spec.spl` | 2 | 2 | 0 | `0` | 11s | `interpreter` |
| `test/01_unit/browser_engine/lcd_quarter_phase_tie_chrome159_spec.spl` | 1 | 1 | 0 | `0` | 7s | `interpreter` |
| `test/01_unit/browser_engine/inline_pen_origin_layout_unit_drift_chrome159_spec.spl` | 2 | 2 | 0 | `0` | 14s | `interpreter` |
| `test/01_unit/browser_engine/inline_item_layoutunit_ceil_pen_chrome159_spec.spl` | 1 | 1 | 0 | `0` | 12s | `interpreter` |
| `test/01_unit/browser_engine/relative_percent_insets_chrome159_spec.spl` | 10 | 10 | 0 | `0` | 39s | `interpreter` |
| `test/01_unit/browser_engine/abspos_percent_insets_containing_block_chrome159_spec.spl` | 4 | 4 | 0 | `0` | 44s | `interpreter` |
| `test/01_unit/browser_engine/css_length_percent_insets_chrome159_spec.spl` | 2 | 2 | 0 | `0` | 15s | `interpreter` |
| `test/01_unit/browser_engine/relative_percent_insets_prevention_chrome159_spec.spl` | 4 | 4 | 0 | `0` | 9s | `interpreter` |

## Per-Bug Details

### 1. `web_render_glyph_run_over_512_device_px_not_painted_2026-11-28` — HOLD (`verification_pending`)
- Both companion cache-key specs passed (`font_cache_key_size_chrome159_spec.spl` 5/5 in 7s, `raster_font_cache_key_size_chrome159_spec.spl` 1/1 in 6s).
- Primary reproducer `glyph_run_over_512_device_px_chrome159_spec.spl` timed out at 165s (`RC=124`) under `--mode=interpreter` due to `1300x1300` and `3200x1200` `k=4` pixel scans.
- Held with `bug_blockers` row requesting compiled/native runner verification.

### 2. `web_render_huge_font_caps_not_unified_and_tile_cost_2026-11-29` — HOLD (`verification_pending`)
- Both companion cache-key specs passed (`font_cache_key_size_chrome159_spec.spl` 5/5 in 7s, `raster_font_cache_key_size_chrome159_spec.spl` 1/1 in 6s).
- Primary spec `huge_font_caps_unified_chrome159_spec.spl` timed out at 165s (`RC=124`) under `--mode=interpreter` due to `1000x900`/`1100x900`/`3200x1200` `k=4` pixel renders.
- Held with `bug_blockers` row requesting compiled/native runner verification.

### 3. `web_render_k1_lead_space_run_start_tie_2026-11-28` — CLOSED (`fixed`)
- Source inspection at `src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer_layout_engine.spl:8208-8210` confirms the `k == 1` snapped-lead branch is gone and `lead_exact_milli` is used unconditionally.
- Prerequisite bug `web_render_inline_item_layoutunit_ceil_pen_2026-11-28` is already `closed`.
- All 5 distinct existing Chrome-159-oracle specs passed live on `<tip-seed>`:
  - `inline_lead_space_run_pen_phase_k4_chrome159_spec.spl`: 2/2 PASS (100s, `RC=0`)
  - `lcd_quarter_phase_long_run_chrome159_spec.spl`: 2/2 PASS (11s, `RC=0`)
  - `lcd_quarter_phase_tie_chrome159_spec.spl`: 1/1 PASS (7s, `RC=0`)
  - `inline_pen_origin_layout_unit_drift_chrome159_spec.spl`: 2/2 PASS (14s, `RC=0`)
  - `inline_item_layoutunit_ceil_pen_chrome159_spec.spl`: 1/1 PASS (12s, `RC=0`)
- Honest note: `scripts/check/check-chrome-catalog-pixel-diff.shs` was not re-run because no Chrome binary is installed on `PATH` on this host.

### 4. `web_render_relative_percent_insets_resolved_as_px_2026-11-29` — HOLD (`verification_pending`)
- Added second distinct prevention spec `test/01_unit/browser_engine/relative_percent_insets_prevention_chrome159_spec.spl` (4/4 PASS, 9s, `RC=0`), covering the exact reproducer (`100x50` CB with `left:10%;top:10%` at `k=1` and `k=4`), logical `inset-inline-*`/`inset-block-*` percentages, explicit `0` beating end `%` in LTR, auto-height containing block ignoring `bottom:%`, and fractional `%` insets.
- Existing specs all passed live: `relative_percent_insets_chrome159_spec.spl` 10/10 PASS (39s), `abspos_percent_insets_containing_block_chrome159_spec.spl` 4/4 PASS (44s), `css_length_percent_insets_chrome159_spec.spl` 2/2 PASS (15s).
- **Held honestly** because two unsplit follow-ups explicitly listed in `bug_investigation_logs[2]` and `bug_fix_claims` remain open in `src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer_layout_engine.spl`:
  1. Line `5172`: grid item `%` top/bottom still passes `cb_h = 0` to `relative_percent_inset_style`.
  2. Lines `1230` and `7005`: flex item `%` top/bottom still passes `container_h` / `content_height_limit` without gating on `st.height_px > 0` (unlike block flow line `7392`).
- Wave I2 is not permitted to edit `src/` or create new bug shards to split those follow-ups out, so the shard stays `verification_pending` with a concrete `bug_blockers` row.
