# A running CSS transition is computed for getComputedStyle but never painted

**Bug ID:** `css_transitions_never_reach_pixels_2026-12-22`
**Status:** open (fix on branch `work/rel100-theme-rw23b-20261222`, not yet shown by a native run)
**Created:** 2026-12-22
**Updated:** 2026-12-23
**File:** `src/lib/gc_async_mut/web/browser_session_runtime.spl` (`render`, `render_to_pixels`)
**Reproducible by:** `test/01_unit/browser_engine/css_transition_pixels_spec.spl`

## Description

`BrowserSession.render` and `render_to_pixels` hand only `css_animation_instances`
to the renderer. `css_transitions` was read by the layout readback alone, so a page
showed the end value at once while getComputedStyle reported the values in between.
Found by reading the call path.

Keyframe animations do not have this gap: both functions pass the instances and the
animation time.

## Found next to it

1. A restyle of any other element while a transition runs replaced its end value:
   detection compared the already interpolated values of the two snapshots.
2. The readback read `cubic-bezier()` and `steps()` as `ease`.
3. A reversed transition took the whole duration again (CSS Transitions 1 sec. 3.1).

## Fix

One state, two readers: `layout_transition_overlays` turns the running transitions
into overlay entries on the renderer's clock, and both the readback and the two render
functions pass them on. The renderer samples them as a pure function of time. Detection
compares cascaded styles, without animations and transitions.

## Still open

- No native run has shown a transition in the pixels yet. The status stays open until
  `css_transition_pixels_spec.spl` passes in a native build.
- `src/os/hosted/hosted_web_content_session.spl` (frozen) schedules its next frame from
  `css_animation_instances` only, so that host does not wake up for a transition. Its
  `_move_ui_state` also sets the hover, press and focus marks without
  `begin_style_state_change` and `finish_style_state_change`, so by reading no
  transition starts there. The fix for both is not on this branch.
- `right` and `bottom` were missing in `LAYOUT_TRANSITION_PROPERTIES`
  (`src/lib/gc_async_mut/gpu/browser_engine/script/layout_readback.spl`), so the right edge
  of the theme's switch thumb jumped to the end while its left edge still moved. Added on
  this branch with cases in `css_transition_session_spec.spl`, whose values were measured in
  Chromium 148; neither the code nor the spec has been compiled yet.
- No transition runs on `::before` and `::after`: detection knows DOM elements only. The
  themes use this for the title bar buttons (`.wm-traffic-lights button::before`
  background-color, `::after` opacity) and `.wm-resize-handle::after` (opacity). Found by
  reading; not fixed.
- A length and a percentage do not interpolate (Chromium does). No theme does this.
