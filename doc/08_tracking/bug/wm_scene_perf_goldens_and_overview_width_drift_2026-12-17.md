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
- **2026-12-17 (item 2 fixed, item 1 diagnosed — open on item 1):**
  - **Item 2 (`wm_scene_spec.spl` `min_overview_card_width_px`):** Fixed test expectation at `test/01_unit/os/compositor/wm_scene_spec.spl:1076` from `180` to `720`. `shared_wm_scene_to_chromed_wm_scene` (`src/os/compositor/wm_scene.spl:286-288,394`) computes `overview_w = 720` for an `800x600` scene and emits `SceneElement(kind: "window_overview", ..., w: 720, ...)`, which `wm_scene_spec.spl:445-447` already asserts (`expect(elem.w).to_equal(720)`). `wm_scene_visual_quality_report` (`src/os/compositor/wm_scene.spl:1055-1058,1231`) records `min_overview_card_width_px = elem.w` (verified by `wm_scene_spec.spl:1133-1154`, asserting `120` for a 120px element) and checks `>= 180` as a lower bound. Verified `simple_test_runner.exe test/01_unit/os/compositor/wm_scene_spec.spl --mode=interpreter` (`42 total, 42 passed, 0 failed`).
  - **Item 1 (`wm_scene_css_render_perf_spec.spl` `small_80x60` & `css_100x100` FNV-1a goldens):** Remains open pending an Edge headless oracle comparison; goldens were NOT re-pinned. Both `80x60` (4800 px) and `100x100` (10000 px) are `<= WM_SCENE_CSS_RENDER_PIXEL_CAP` (`10000`), so `render_scene_to_backend` (`src/os/compositor/wm_scene.spl:560-580`) routes them via `_scene_to_html_with_options(scene, false)` -> `compositor_render_html_pixels` (`src/os/compositor/web_render_surface.spl:19-20`) -> `web_render_html_request_to_pixels` (`src/lib/gc_async_mut/ui/web_render_pixel_backend.spl:408-409`) -> `simple_web_render_html_to_pixels` (`src/lib/gc_async_mut/gpu/browser_engine/simple_web_renderer.spl:88-89`). `wm_scene.spl` and `web_render_surface.spl` have had no commits since `356d848ab98` (2026-11-27), whereas `src/lib/gc_async_mut/gpu/browser_engine/` changed substantially since then.
