# Tiny U03 X11 drawable acceptance — manual companion

Executable semantic SSpec: `test/03_system/gui/wm_host_platform/tiny_u03_x11_frame_spec.spl`.

| Lane | Required observation |
|---|---|
| Selected native held first-frame fixture (`test/fixtures/rendering/tiny_u03_x11_frame/main.spl`) | SDL X11 window, 80 × 60, externally observed own PID + exact title + viewable drawable; RGB black at (5,5), red at (12,12), white at (35,24); clean exit |
| Separate targeted-close observation | Target only that identified window's advertised WM_DELETE_WINDOW protocol; application reports host close and cleans up |
| Separate click diagnostic (`test/fixtures/rendering/tiny_u03_x11_click/main.spl`) | Owned-window-only synthetic ButtonPress/Release at (20,20), semantic button target 0 and changed green frame; **not qualified** in retained historical X11 attempts |
| Component SSpec | Exact rendered pixels and synthetic component click are separate from host input delivery |

The observer does not read the root drawable or another application's pixels.
Match the app PID and exact title before checking map state/dimensions, and
revalidate identity before reading the window with XGetImage. Record actual
pixels rather than SDL submission completion as the readiness marker. Send
only the advertised close protocol directly to the same window; no global
pointer movement or XTest injection. Capture complete stdout, stderr and exit.

The retained historical observer controllers and receipts are under
`C:/dev/wt-perf/tiny-u03-x11-observer-20261206/`. This is X server drawable
readback, not physical display scanout. The scene is manually authored with
matching canonical component bounds; automatic widget drawing remains open.
Integrated SSpec on a current admitted compiler remains unexecuted.
