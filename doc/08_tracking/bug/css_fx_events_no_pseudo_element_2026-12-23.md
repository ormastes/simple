# transitionend and animationend cannot name a pseudo element

**Bug ID:** `css_fx_events_no_pseudo_element_2026-12-23`
**Status:** open
**Created:** 2026-12-23
**Updated:** 2026-12-23
**File:** `src/lib/gc_async_mut/web/browser_session_runtime.spl` (event object of the script runtime, `CssFxEvent`)
**Reproducible by:** none yet; found by reading

## Description

The script event for a CSS transition or animation always gets `pseudoElement: ""`.
That is right for an ordinary element. For a transition or animation on `::before` or
`::after` the event has to go to the owning element with `pseudoElement` set to
`"::before"` or `"::after"`. `CssFxEvent` has no field that could carry it.

On this branch generated boxes do get transitions and keyframe animations (8dc2428101156,
169a59849075d; not compiled yet), and their events reach the owning element in Chromium's
order. Only the name of the box is missing: a listener cannot tell an event of `::after` from
one of the element itself.

## Next steps

1. Failing test first: a transition on `::after` and a keyframe animation on `::before`; the
   listener on the owner reads `pseudoElement`.
2. Carry the pseudo element in `CssFxEvent` and set it on the event object.
