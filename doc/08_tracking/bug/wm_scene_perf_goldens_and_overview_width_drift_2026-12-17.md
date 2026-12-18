# wm_scene_css_render_perf_spec 2 pinned FNV pixel-hash goldens differ (part (b) wm_scene_spec overview width fixed)

**Bug ID:** `wm_scene_perf_goldens_and_overview_width_drift_2026-12-17`
**Status: BLOCKED (2026-12-18; blk_edge_headless_golden_recompare; prior: ** open (P3) — part (b) fixed (`wm_scene_spec.spl` 43/43 PASS); part (a) CSS Grid `minmax()`/`auto` track parsing and cascade preservation fixed (`css_grid_minmax_auto_tracks_spec.spl` 6/6 PASS), remains open pending Edge headless oracle re-comparison before re-pinning `wm_scene_css_render_perf_spec.spl` goldens)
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

- **2026-12-17 (c1-web-layout):** Both reproduce on the Windows seed (interpreter) at tip `ac4fc3a25da`. NOT yet triaged against the layout lane (earlier wording called them unrelated; that is proven only for the 16 `wm_scene_spec` checksum failures, tracked in `wm_scene_spec_corrupted_helper_fns_adler_crc_2026-12-17`). The backdrop-filter blur and admission specs pass (3/3 each), which does not rule the layout lane in or out for these goldens. Next: render the `css_100x100` HTML in Edge headless, diff against the Simple pixels, then decide whether code or golden moved.
- **2026-12-17 (`384ea9f76b4`, item 2 fixed, item 1 diagnosed — open on item 1):**
  - **Item 2 (`wm_scene_spec.spl` `min_overview_card_width_px`):** Fixed test expectation at `test/01_unit/os/compositor/wm_scene_spec.spl:1076` from `180` to `720`. `shared_wm_scene_to_chromed_wm_scene` (`src/os/compositor/wm_scene.spl:286-288,394`) computes `overview_w = 720` for an `800x600` scene and emits `SceneElement(kind: "window_overview", ..., w: 720, ...)`, which `wm_scene_spec.spl:445-447` already asserts (`expect(elem.w).to_equal(720)`). `wm_scene_visual_quality_report` (`src/os/compositor/wm_scene.spl:1055-1058,1231`) records `min_overview_card_width_px = elem.w` (verified by `wm_scene_spec.spl:1133-1154`, asserting `120` for a 120px element) and checks `>= 180` as a lower bound. Verified `simple_test_runner.exe test/01_unit/os/compositor/wm_scene_spec.spl --mode=interpreter` (`42 total, 42 passed, 0 failed`).
  - **Item 1 (`wm_scene_css_render_perf_spec.spl` `small_80x60` & `css_100x100` FNV-1a goldens):** Remains open pending an Edge headless oracle comparison; goldens were NOT re-pinned. Both `80x60` (4800 px) and `100x100` (10000 px) are `<= WM_SCENE_CSS_RENDER_PIXEL_CAP` (`10000`), so `render_scene_to_backend` (`src/os/compositor/wm_scene.spl:560-580`) routes them via `_scene_to_html_with_options(scene, false)` -> `compositor_render_html_pixels` (`src/os/compositor/web_render_surface.spl:19-20`) -> `web_render_html_request_to_pixels` (`src/lib/gc_async_mut/ui/web_render_pixel_backend.spl:408-409`) -> `simple_web_render_html_to_pixels` (`src/lib/gc_async_mut/gpu/browser_engine/simple_web_renderer.spl:88-89`). `wm_scene.spl` and `web_render_surface.spl` have had no commits since `356d848ab98` (2026-11-27), whereas `src/lib/gc_async_mut/gpu/browser_engine/` changed substantially since then.
- **2026-12-17 (rel100-wm-scene-overview-width-20261217, base `dd6ad615d4f`):**
  - Reproduced serially on Windows seed (`simple-local-20261205-lazyjit-beta.exe`): `wm_scene_spec.spl` 41/42 (`min_overview_card_width_px` 720 != 180), `wm_scene_css_render_perf_spec.spl` 3/5 (`small_80x60` 6864825100784653996 != 14432758499751269943; `css_100x100` 14023015159897961210 != 8367153169614613988).
  - Hardened part (b) in `test/01_unit/os/compositor/wm_scene_spec.spl` (`720` + `180/179` boundary test); `wm_scene_spec.spl` passes `43/43`.
  - Diagnosed part (a) with Edge headless pixel comparison + `_lay_grid_track_layout_inner` trace; goldens intentionally left un-re-pinned.
- **2026-12-17 (`work/rel100-css-grid-minmax-auto-20261218`, base `03f158655a47`):**
  - Fixed both halves of part (a) CSS Grid `minmax()` / `auto` track handling without touching frozen `src/os/**` or re-pinning pixel-hash goldens:
    1. `src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer_layout_foundation.spl`: added paren-aware `_lay_grid_tokenize_tracks` (respecting `minmax(...)` and `repeat(N, ...)`), `_lay_grid_top_level_comma`, `_lay_grid_is_nonneg_decimal`, and `_lay_grid_parse_min_px`, and updated `_lay_grid_track_layout_inner` to parse `minmax(<min>, <max>)` (feeding `<min>` into `fixed_vals`/`has_floor`/`inflexible` and `<max>` into `fr_vals`/`px`/`auto`) and `auto` tracks while keeping pure `px`/`fr` track lists bit-identical.
    2. `src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer_decl_apply.spl`: preserved all 9 `Style` grid fields (`grid_template_columns`, `grid_template_rows`, `grid_column`, `grid_row`, `grid_template_areas`, `grid_area`, `grid_auto_flow_column`, `grid_auto_rows`, `grid_auto_columns`) on the `_apply_decls_without_grid_inner` `Style(...)` reconstruction path so non-grid inline styles (e.g., `.bar` with `style='left:48px;top:42px;width:100px;height:34px'`) no longer wipe out class-rule `grid-template-columns`.
  - Added `test/01_unit/browser_engine/css_grid_minmax_auto_tracks_spec.spl`: RED before fix (`1/6` passed, `5/6` failed) -> GREEN after fix (`6/6` passed). Verified `.bar` on `100x100` places traffic buttons in one horizontal row at `y=54..65` (`t1 x=61`, `t2 x=80`, `t3 x=99`), matching Edge headless.
  - Re-ran existing specs after fix: `wm_scene_spec.spl` `43/43` PASS (`36.77s`, RSS `1806620 KB` vs baseline `36.78s`, `1804696 KB`), `grid_repeat_minmax_track_list_spec.spl` `4/4` PASS, `grid_minmax_floor_justify_content_chrome159_spec.spl` `6/6` PASS, `grid_auto_track_template_chrome159_spec.spl` `6/6` PASS, `grid_auto_track_deficit_chrome159_spec.spl` `8/8` PASS, `grid_auto_percent_basis_chrome159_spec.spl` `2/2` PASS.
  - Re-ran `test/01_unit/os/compositor/wm_scene_css_render_perf_spec.spl` (`3/5` PASS, `2/5` FAIL — goldens intentionally NOT re-pinned pending Edge headless oracle re-comparison):
    - `small_80x60`: before fix `6864825100784653996` (`cold_us=13022508`) -> after fix `5403814403399381108` (`cold_us=13090660`; `direct_hash=13903082916748295269` unchanged; pinned `14432758499751269943`).
    - `css_100x100`: before fix `9166325466305844004` (`cold_us=24809508`) -> after fix `4029685309664493365` (`cold_us=26696730`; `320x200 std_hash=17264902467920769818` unchanged; pinned `8367153169614613988`).

## Blocker Sync (2026-12-18)
- Transitioned shard status `open` -> `blocked` matching active `bug_blockers` (`blk_edge_headless_golden_recompare`; `external_oracle`).
