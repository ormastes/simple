# wm_scene_css_render_perf_spec 2 pinned FNV pixel-hash goldens differ and wm_scene_spec overview card min width reports 720 not 180

**Bug ID:** `wm_scene_perf_goldens_and_overview_width_drift_2026-12-17`
**Status:** open (P3)
**Created:** 2026-12-17
**Updated:** 2026-12-17
**File:** `test/01_unit/os/compositor/wm_scene_css_render_perf_spec.spl` (line 210)
**Reproducible by:** `test/01_unit/os/compositor/wm_scene_css_render_perf_spec.spl`
**Shard:** `doc/08_tracking/bug/db/wm_scene_perf_goldens_and_overview_width_drift_2026-12-17.sdn`

## Description

Split from `wm_scene_web_lane_layout_scrambled_2026-07-03`:

1. `test/01_unit/os/compositor/wm_scene_css_render_perf_spec.spl`: `small_80x60` got `6864825100784653996` (pinned `14432758499751269943`); `css_100x100` got `14023015159897961210` (pinned `8367153169614613988`, pinned in w7-2 commits).
2. `test/01_unit/os/compositor/wm_scene_spec.spl:1066`: `min_overview_card_width_px` got `720`, expected `180`.

Goldens were NOT re-pinned: a pixel-hash golden may only change after an oracle (Edge) pixel comparison of the same HTML.

## Investigation Log

- **2026-12-17 (c1-web-layout):** Both reproduce on the Windows seed (interpreter) at tip `ac4fc3a25da`. NOT yet triaged against the layout lane (earlier wording called them unrelated; that is proven only for the 16 `wm_scene_spec` checksum failures, tracked in `wm_scene_spec_corrupted_helper_fns_adler_crc_2026-12-17`). The backdrop-filter blur and admission specs pass (3/3 each), which does not rule the layout lane in or out for these goldens. Next: render the `css_100x100` HTML in Edge headless, diff against the Simple pixels, then decide whether code or golden moved.
