# Hover, press and focus jump in hosted windows although the theme defines a transition

**Bug ID:** `hosted_wm_state_change_jumps_without_transition_2026-12-23`
**Status:** open (P2)
**Created:** 2026-12-23
**Updated:** 2026-12-23
**File:** `src/os/hosted/hosted_web_content_session.spl`
**Reproducible by:** point at a button of a themed hosted window; the live window check reports hover_transition=jump
**Shard:** `doc/08_tracking/bug/db/hosted_wm_state_change_jumps_without_transition_2026-12-23.sdn`

## Description

`HostedWebContentSession._move_ui_state` sets `data-ui-hover`, `data-ui-press` and the focus mark on the page. It does
not call `begin_style_state_change()` before and `finish_style_state_change()` after the change. The browser session
starts CSS transitions only between these two calls, so a button takes its hover colour in one step.

Found by reading the source; no compiled window has shown it yet.

## Expected

The changed properties run through the transition time of the theme and then stay at the end value.

## Next

1. A failing test first: hover a button with a transition and expect a value between start and end before its end.
2. Put the pair around the change. Style comparison counts theme CSS only after `set_host_style`.
3. The live window check then has to report `hover_transition=fade`.
