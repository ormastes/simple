# wm_scene_css_render_perf_spec 2 pinned FNV pixel-hash goldens differ (part (b) wm_scene_spec overview width fixed)

**Bug ID:** `wm_scene_perf_goldens_and_overview_width_drift_2026-12-17`
**Status:** open (P3) — part (b) fixed (`wm_scene_spec.spl` 43/43 PASS); part (a) remains open on CSS Grid `minmax()`/`auto` track parsing
**Created:** 2026-12-17
**Updated:** 2026-12-17
**File:** `test/01_unit/os/compositor/wm_scene_css_render_perf_spec.spl` (line 210)
**Reproducible by:** `test/01_unit/os/compositor/wm_scene_css_render_perf_spec.spl`
**Shard:** `doc/08_tracking/bug/db/wm_scene_perf_goldens_and_overview_width_drift_2026-12-17.sdn`

## Description

Split from `wm_scene_web_lane_layout_scrambled_2026-07-03`:

1. **(a) Open — CSS pixel-hash goldens (`test/01_unit/os/compositor/wm_scene_css_render_perf_spec.spl:210-228`):**
   - `small_80x60`: got `6864825100784653996`, pinned `14432758499751269943` (direct-rect golden `13903082916748295269` still matches).
   - `css_100x100`: got `14023015159897961210`, pinned `8367153169614613988` (`320x200` `std_hash=17264902467920769818` still matches).
   - Goldens were NOT re-pinned: a pixel-hash golden may only change after an oracle (Edge) pixel comparison of the same HTML.
2. **(b) Fixed — Overview width expectation (`test/01_unit/os/compositor/wm_scene_spec.spl:1076`):**
   - `min_overview_card_width_px` got `720`, expected `180`.
   - Fixed in `test/01_unit/os/compositor/wm_scene_spec.spl` (without touching frozen `src/os/**`).

## Root Cause Analysis

### Part (b): `min_overview_card_width_px` (`720` vs `180`) — Fixed in `wm_scene_spec.spl`
- Commit `38d9773fa1e` (`feat: harden simpleos wm rendered affordances`) created `window_overview` in `shared_wm_scene_to_chromed_wm_scene` with `w = 720` (`800 - 40 * 2`, tested at `wm_scene_spec.spl:447`), while `wm_scene_visual_quality_report` originally hardcoded `min_overview_card_width_px = 180` and `wm_scene_spec.spl:1076` asserted `180`.
- Commit `1dd26c1b602` (`test: harden wm scrollbar readiness evidence`) intentionally removed the hardcoded `180` in `src/os/compositor/wm_scene.spl:1057-1058` so `min_overview_card_width_px` records `elem.w` (`720` on `800x600`, gated `>= 180` at line `1231`), and added `"reports true max widths and actual overview width for malformed affordances"` (`wm_scene_spec.spl:1133-1154`, asserting `120` for `w: 120`).
- `1dd26c1b602` updated `min_touch_target_height_px` (`36 -> 44`) in `wm_scene_spec.spl` but missed updating the stale `180` expectation right above it at `wm_scene_spec.spl:1076`.
- Updated `test/01_unit/os/compositor/wm_scene_spec.spl:1076` to `expect(report.min_overview_card_width_px).to_equal(720)` + `to_be_greater_than(179)`, added `min_overview_card_width_px == 180` check in `bad_affordance_scene`, and added prevention test `"enforces 180px minimum overview width boundary on chromed scenes"` (`w: 180` passes, `w: 179` fails). Re-ran `wm_scene_spec.spl`: `43/43` PASS (`0` failed).

### Part (a): `wm_scene_css_render_perf_spec.spl` FNV pixel hashes — Open (CSS Grid `minmax()`/`auto` track bug)
- The pinned hashes (`14432758499751269943` and `8367153169614613988`) were Simple's Nov 27, 2026 unoptimized CSS baseline (`78054fd2845`, preserved in `356d848ab98`), not Edge/Chrome pixel hashes. Direct-rect hashes (`13903082916748295269`, `17264902467920769818`) are unchanged.
- Subsequent Chrome-parity changes in `src/lib/gc_async_mut/gpu/browser_engine/` between `356d848ab98` and `dd6ad615d4f` (radial gradients, analytic rounded-rect AA, FreeType autohinting, 8-bit source-over blending, backdrop-filter) moved Simple's CSS pixels to `6864825100784653996` (`80x60`) and `14023015159897961210` (`100x100`).
- **Edge headless oracle pixel comparison** (`msedge.exe --headless=new --disable-gpu --force-device-scale-factor=1` on exact `full_css=false` HTML):
  - Edge FNV hashes: `9623957777608705137` (`80x60`), `6894871900404872142` (`100x100`).
  - `80x60`: Simple matches Edge within `<=12/channel` on `4596/4800` (`95.75%`; `2520/4800` = `52.50%` exact). Remaining `204` pixels (`>12/ch` diff) are confined to `x=[48..72], y=[42..59]` (`.bar`).
  - `100x100`: Simple matches Edge within `<=12/channel` on `9323/10000` (`93.23%`; `4494/10000` = `44.94%` exact). Remaining `677` pixels (`>12/ch` diff) are confined to `x=[48..99], y=[42..75]` (`.bar`).
  - `.desktop` radial gradient (`bg(0,0): Simple=0xFF13234A Edge=0xFF13234A`) and `.glass` backdrop blur (`glass(60,80): Simple=0xFF2C455D Edge=0xFF2C445D`) closely match Edge.
  - **Root cause of remaining `.bar` divergence:** `.bar` uses `display:grid; grid-template-columns:12px 12px 12px 18px minmax(64px,.8fr) minmax(96px,1fr) auto; gap:7px`. In `src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer_layout_foundation.spl:4842-4861`, `_lay_grid_track_layout_inner` splits on `" "` and rejects tokens like `minmax(64px,.8fr)` and `auto` (`parse_int(...) <= 0`), returning an empty `GridTrackLayout` and falling back to 1-column vertical stacking (`.traffic-close` at `y=43..54`, `.traffic-min` at `y=62..73`) instead of Edge's single horizontal row (`R`, `Y`, `G` at `y=54..65`).
  - **Conclusion:** Goldens were NOT re-pinned because Simple still diverges from Edge on `.bar` CSS Grid track parsing; fix `_lay_grid_track_layout_inner` to parse `minmax(...)` and `auto` tracks first, then re-verify against Edge before re-pinning.

## Investigation Log

- **2026-12-17 (c1-web-layout):** Both reproduce on the Windows seed (interpreter) at tip `ac4fc3a25da`.
- **2026-12-17 (rel100-wm-scene-overview-width-20261217, base `dd6ad615d4f`):**
  - Reproduced serially on Windows seed (`simple-local-20261205-lazyjit-beta.exe`): `wm_scene_spec.spl` 41/42 (`min_overview_card_width_px` 720 != 180), `wm_scene_css_render_perf_spec.spl` 3/5 (`small_80x60` 6864825100784653996 != 14432758499751269943; `css_100x100` 14023015159897961210 != 8367153169614613988).
  - Fixed part (b) in `test/01_unit/os/compositor/wm_scene_spec.spl` (`720` + `180/179` boundary test); `wm_scene_spec.spl` passes `43/43`.
  - Diagnosed part (a) with Edge headless pixel comparison + `_lay_grid_track_layout_inner` trace; goldens intentionally left un-re-pinned.
