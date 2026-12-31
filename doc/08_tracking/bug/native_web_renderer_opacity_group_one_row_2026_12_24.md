# The native web renderer paints an element with opacity below 1 as one row of pixels

- **Found:** 2026-12-24, while checking how the new liquid theme CSS looks in native windows.
- **Severity:** P2.
- **Status:** FIXED (P2) — fixed in 38d1c84dee; closed 2026-12-31 (`css_opacity_group_rows_spec.spl` 4/4 PASS, `css_opacity_group_rows_prevention_spec.spl` 3/3 PASS).

## Fault

Measured with a native program built from the release renderer (release commit `0f8b7d784dc7` plus the workarounds the
rc.71 compiler needs), CPU lane, page 1000 x 760, themes liquid_light and liquid_dark.

A disabled button (`<button class="widget-button" disabled>Locked</button>`) gets `opacity: 0.62` (light) or `0.55`
(dark) from the theme. It is about 35 pixels high. In the picture only one row of it, y = 148, differs from the
background; its text, its other edges and its fill are missing. The same page with `--ui-disabled-opacity: 1` shows the
whole button. A disabled checkbox disappears in the same way.

## Cause

Not known. Read, not proven: an element with several painted parts goes through the group layer of
`src/lib/gc_async_mut/gpu/engine2d/css_opacity_group.spl`, an element with one painted part does not. It is also not
known whether the fault is in the source or comes from the native build with rc.71.

## Related gap

The same renderer draws no SVG picture, so the box of a theme icon stays empty: an icon-only side rail shows nothing,
and the empty box moves the label of a button aside.

## Until it is repaired

The module `src/lib/common/ui/native_web_fallback_css.spl`, which comes in its own commit, holds a few rules for pages
this renderer paints, and for no page a browser engine gets: disabled controls are opaque and dimmed by colour, empty
icon boxes are hidden, and the rail shows its names as text. The native window paths do not call it yet (record
`native_window_pages_miss_native_only_css_2026_12_24`). Delete that file and its calls when both gaps are closed.

## Reproduce

Draw a page with a disabled button in theme liquid_light through the pure-Simple web renderer, without the rules above.
Expected: the button, dimmed. Got: one row of pixels.
