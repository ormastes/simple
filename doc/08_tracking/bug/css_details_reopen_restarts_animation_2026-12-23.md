# A keyframe animation inside <details> starts again when the element is reopened

**Bug ID:** `css_details_reopen_restarts_animation_2026-12-23`
**Status:** open
**Created:** 2026-12-23
**Updated:** 2026-12-23
**File:** `src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer_core.spl` (`_details_content_hidden`)
**Reproducible by:** `test/01_unit/browser_engine/css_details_reopen_animation_spec.spl` (tagged in-development: expected to fail; not run yet)

## Description

The content of a closed `<details>` is `display:none` in our cascade. An animation on it is
therefore dropped when the element is closed and starts from 0 when it is opened again.

Chromium hides that content with `content-visibility: hidden`. Its computed `display` stays
`block`, so the animation survives. Measured in Chromium 148 (Electron 42.5.0) with
`@keyframes k{from{opacity:1}to{opacity:.6}}`, `linear both`, on a div inside `<details>`:

| Sequence | Animation after reopening |
|---|---|
| 200 ms, opened, finished, closed 300 ms, reopened | time 200 ms, opacity 0.6, events `start,end` only |
| 1000 ms, opened, closed at 100 ms for 300 ms, reopened | time 420 ms, opacity 0.83, events `start` only |
| opened for the first time (closed from load) | time 0, opacity 1 |

Only reopening differs. The first opening starts the animation at 0 in both.

## Next steps

1. Hide the closed content without `display:none`, as `content-visibility: hidden` does, or
   keep the animation instances of such content while it is hidden. The first opening must
   still start at 0.
2. Remove the in-development tag from the spec when it passes.
