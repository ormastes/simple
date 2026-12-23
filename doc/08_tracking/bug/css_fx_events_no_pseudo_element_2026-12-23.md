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

Today nothing wrong is delivered, because no such event is sent at all: generated boxes
have no animation target key, so they get neither a transition nor an animation instance
(see `css_transitions_never_reach_pixels_2026-12-22`). A page that waits for
`animationend` of a generated box waits for ever.

## Next steps

1. Goes together with transitions and animation instances for generated boxes; there is
   nothing to deliver before that.
2. Failing test first: one page with a transition on `::after` and one with a keyframe
   animation on `::before`; the listener on the owner reads `pseudoElement`. Take the
   expected events and their order from Chromium.
3. Carry the pseudo element in `CssFxEvent`, and remove it from the target key before the
   owner is looked up.
