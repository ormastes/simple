# An open browser window keeps its old theme when the desktop theme is switched

**Bug ID:** `hosted_wm_browser_window_keeps_theme_after_switch_2026-12-23`
**Status:** open (P2)
**Created:** 2026-12-23
**Updated:** 2026-12-23
**File:** `src/os/hosted/hosted_browser_renderer_worker.spl`
**Reproducible by:** open a browser window in the hosted window manager and press F9
**Shard:** `doc/08_tracking/bug/db/hosted_wm_browser_window_keeps_theme_after_switch_2026-12-23.sdn`

## Description

F9 switches the theme of the running hosted window manager. Desktop, window frames and content pages follow. A browser
window is drawn by a worker process that receives the theme once, when it starts, so an open browser window keeps the
theme it was started with. A browser window opened after the switch gets the new one.

Found by reading the source; no compiled window has shown it yet.

## Expected

Open browser windows are drawn in the new theme after the switch, without losing page state.

## Next

1. A failing test first: switch the theme with an open worker and expect its next frame in the new theme.
2. Send the new theme with a higher revision to every open worker and repaint its whole window.
