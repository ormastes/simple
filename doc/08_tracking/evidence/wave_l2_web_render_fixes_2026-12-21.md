# Wave L Lane L2 — Pure-Simple Web-Render Investigation & Verification Evidence

- **Date:** `2026-12-21`
- **Session ID:** `wave-l2-web-render-fixes`
- **Branch:** `work/rel100-carbon-wave-l2-web-render-fixes-20261221`
- **Base Commit (`source_sha`):** `7657ec53edbfe98dad3e5243d9f4e5ba96b7a18b`
- **Environment:** `linux_aarch64` (NVIDIA GB10 GPU)
- **Frozen Seed Snapshot (`<tip-seed>`):** `sha256: c456d218f486bac15db7fa08b4fb7093ff9870310cc52038a72386e5c7f3649d` (zero `cargo` runs; zero Rust source edits; zero `src/` edits; zero shared `_spec.spl` edits)

---

## Summary Dispositions

| # | Bug ID | Priority | Disposition | Policy Verdict | Live Evidence Summary |
|---|---|---|---|---|---|
| 1 | `web_render_scale_origin_top_left_not_centre_2026-11-29` | P3 | **HELD (`verification_pending`)** | `refused_contradictory_failure` | `css_scale_decimal_chrome159_spec.spl`: `6/6 PASS` (`49930ms`, `rc=0`). `css_scale_float_precision_chrome159_spec.spl`: `2/2 PASS` (`14962ms`, `rc=0`). `css_scale_fractional_height_chrome159_spec.spl`: `3/3 PASS` (`16673ms`, `rc=0`; `AC-3` pins in-flow scale folding into layout height). Live in-flow `scale:1.5` probe at `7657ec53edb` returns `R=20..79 20..49 B=20..59 50..59` (`rc=0`). No safe minimal fix without paint-time HTML scale transform and updating shared `css_scale_fractional_height_chrome159_spec.spl` `AC-3`. |
| 2 | `web_render_button_overflow_label_start_aligned_2026-11-29` | P3 | **HELD (`verification_pending`)** | `refused_contradictory_failure` | No `.md` doc (`.sdn` only). `button_input_percent_width_chrome159_spec.spl`: `4/4 PASS` (`33966ms`, `rc=0`). `form_control_sizing_label_chrome159_spec.spl`: `7/7 PASS` (`92208ms`, `rc=0`). `form_control_huge_font_line_height_prevention_spec.spl`: `3/3 PASS` (`2612ms`, `rc=0`). `form_control_followups_chrome159_spec.spl`: `4/5` (`55418ms`, `rc=1`) — `AC-2`/`AC-3`/`AC-4`/`AC-5` PASS, `AC-1` FAIL (`k=4 submit 14px: rows 310..348` vs `Chrome rows 310..349`). Root cause isolated to `1/255` blue-channel AA threshold boundary (`rgb=(147,151,160)` at `y=349`, `raw=121 -> pre=119 -> B=160` vs `fc_dark` `< 160`), identical to row-0 `14px <button>` (`y=109`, `min_maxRGB=160`). |

**Totals:** `0` CLOSED, `2` HELD (`verification_pending`).

---

## Detailed Findings

### 1. `web_render_scale_origin_top_left_not_centre_2026-11-29` — HELD (`verification_pending`)

- **Specs executed (`<tip-seed>`, `--mode=interpreter --timeout 600 --no-session-daemon`):**
  - `test/01_unit/browser_engine/css_scale_decimal_chrome159_spec.spl`: `Passed: 6, Failed: 0, Results: 6 total, 6 passed, 0 failed`, `Duration: 49930ms`, `RC=0`.
  - `test/01_unit/browser_engine/css_scale_float_precision_chrome159_spec.spl`: `Passed: 2, Failed: 0, Results: 2 total, 2 passed, 0 failed`, `Duration: 14962ms`, `RC=0`.
  - `test/01_unit/browser_engine/css_scale_fractional_height_chrome159_spec.spl`: `Passed: 3, Failed: 0, Results: 3 total, 3 passed, 0 failed`, `Duration: 16673ms`, `RC=0`.
- **Live in-flow `scale:1.5` probe (`<tip-seed>`, `SIMPLE_LIB=src SIMPLE_RUST_SEED_WARNING=0 run --mode=interpreter`):**
  - HTML: `margin-left:20px;margin-top:20px;width:40px;height:20px;scale:1.5;background:#aa0000` + sibling `margin-left:20px;width:40px;height:10px;background:#0000aa` at `k=1` (`200x120`).
  - Output: `R=20..79 20..49 B=20..59 50..59` (`RC=0`) — top-left origin, pushes sibling from `y=40` to `y=50`.
- **Architectural analysis (why no `src/` edit was made):**
  1. `src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer_decl_apply.spl:1646-1665` applies `_transform_origin_shift_milli(...)` only when `position_absolute_v or position_fixed_v or position_relative_v`, while folding `scale`/`transform:scale()`/quarter-turn `rotate` into layout `width_v`/`height_v` (`size_fold_*`), which `script/layout_readback.spl` unfolds. There is no paint-time HTML element scale transform.
  2. Promoting static in-flow boxes to `position:relative` and shifting `left`/`top` would still leave `width_v`/`height_v` folded and push siblings (`y=50`), failing Chrome 159's expectation of sibling at `y=40`.
  3. Converting in-flow scale to a paint-time transform (keeping layout size `40x15`) directly breaks the existing shared spec `test/01_unit/browser_engine/css_scale_fractional_height_chrome159_spec.spl` `AC-3`, which explicitly asserts `0..239 0..89 | 0..159 90..129` (sibling pushed to `y=22.5`, row `90` at `4x`). Shared `_spec.spl` files must not be edited in this lane.
- **Receipts:** superseded `rcpt_i3_inflow_scale_fail_20261221` marked `stale` (bare repo path); new receipts `rcpt_l2_scale_decimal_20261221` (pass, 6), `rcpt_l2_scale_float_20261221` (pass, 2), `rcpt_l2_scale_frac_h_20261221` (pass, 3), `rcpt_l2_inflow_scale_fail_20261221` (fail, 1).

### 2. `web_render_button_overflow_label_start_aligned_2026-11-29` — HELD (`verification_pending`)

- **Document rule:** No `.md` file exists; only the `.sdn` shard was updated.
- **Specs executed (`<tip-seed>`, `--mode=interpreter --timeout 600 --no-session-daemon`):**
  - `test/01_unit/browser_engine/button_input_percent_width_chrome159_spec.spl`: `Passed: 4, Failed: 0, Results: 4 total, 4 passed, 0 failed`, `Duration: 33966ms`, `RC=0`.
  - `test/01_unit/browser_engine/form_control_sizing_label_chrome159_spec.spl`: `Passed: 7, Failed: 0, Results: 7 total, 7 passed, 0 failed`, `Duration: 92208ms`, `RC=0`.
  - `test/01_unit/browser_engine/form_control_huge_font_line_height_prevention_spec.spl`: `Passed: 3, Failed: 0, Results: 3 total, 3 passed, 0 failed`, `Duration: 2612ms`, `RC=0`.
  - `test/01_unit/browser_engine/form_control_followups_chrome159_spec.spl`: `Passed: 4, Failed: 1, Results: 5 total, 4 passed, 1 failed`, `Duration: 55418ms`, `RC=1` (`AC-2`/`AC-3`/`AC-4`/`AC-5` PASS; `AC-1` FAIL: `k=4 submit 14px: rows 310..348` vs `Chrome rows 310..349`).
- **Root-cause diagnosis of `AC-1` (no `src/` edit made):**
  - Live pixel-row probe on `FU_FONTS` at `k=4`:
    - `k=4 submit 14px`: `y=310` has solid foreground `rgb=(23,32,51)` at `x=193` (matches Chrome top row `310`); `y=348` has `min_maxRGB=51` (`dark_n=26`); `y=349` has `rgb=(147,151,160)` at `x=194` (under `G`), `rgb=(149,153,161)` at `x=230`, and `rgb=(150,154,163)` at `x=231` (under `o`); `y=350` is pure white `(255,255,255)`.
    - Row-0 `14px <button>` exhibits the exact same boundary: `y=108` `min_maxRGB=51`, `y=109` `min_maxRGB=160`, `y=110` white.
  - Direct outline raster probe of `LiberationSans-Regular.ttf` at `56px` (`14px * 4`):
    - `G` (`gray_outline`, `gray_baseline`, and `unhinted` all identical): `h=41, rtop=-40.0, by=-1, scale=0.02734375`, bottom row `40` max coverage `121/255` (`19:112 20:121`).
    - `o` (`gray_baseline`): `h=32, rtop=-31.0, by=-1, scale=0.02734375`, bottom row `31` max coverage `123/255` (`12:108 13:123 14:107`).
  - Through `engine2d_gray_preblend(0xFF172033)` (`_LCD_GAMMA=76/64`, `_LCD_CONTRAST=51/255` in `src/lib/gc_async_mut/gpu/engine2d/helpers/lcd_s32_tables.spl`):
    - `raw=121 -> pre=119 -> B = (51*119 + 255*136 + 127) // 255 = 160` (fails `fc_dark`'s `< 160` by literally `1/255`, i.e., `0.4%` coverage).
    - `raw=122 -> pre=120 -> B = 159`.
  - Modifying `sfnt_glyf.spl` or `lcd_s32_tables.spl` would alter calibrated Chrome 159 glyph parity across the suite, and shared `form_control_followups_chrome159_spec.spl` must not be edited in this lane. Held honestly at `verification_pending`.
- **Receipts:** superseded `rcpt_k3_b2_followups_20261221` marked `stale` (bare repo path); new receipts `rcpt_l2_b2_percent_width_20261221` (pass, 4), `rcpt_l2_b2_sizing_label_20261221` (pass, 7), `rcpt_l2_b2_lh_prevention_20261221` (pass, 3), `rcpt_l2_b2_followups_20261221` (fail, 5).
