# SimpleOS x86-64 WM interaction check

The QMP target is `wm-simple-web` at 1024 × 768. Boot, pointer and keyboard
paths share the window list, Browser state and frame buffer. Close, minimize
and maximize use matching down/up hits. The dock restores minimized windows
and preserves maximization. F11 toggles the top visible window. The Browser
contains an editable text field, Apply button and scrollable list. Tab changes
focus. Enter applies. Dragging off Apply before release cancels the press.

## Evidence

| Check | Result | Scope |
| --- | --- | --- |
| Isolated native Simple lifecycle | 19 checks passed | Hit testing, focus, restore, occlusion and close |
| Isolated native Simple controls | 11 checks passed | Input state and control geometry |
| Native port replay | 14 updates | Submitted Ac after Shift and Backspace, scrolled to 118, maximized, restored, minimized, focused and closed |
| Second native replay | 13 updates | Cancelled Apply left zero submissions, valid Apply produced one, dock preserved maximization, release outside close kept the window |
| QMP transport | Passed | A standalone x86 video-mode boot produced a 1024 × 768 PPM and accepted monitor input commands |
| Shared renderer source contracts | Both passed | Hosted and guest source wiring only |
| Full shared renderer gate | Blocked | Installed simple-bootstrap 1.0.0-rc.1 rejects check and test |
| Full WM guest | Blocked | The restored baseline exceeded 220 seconds and the integrated LLVM archive build exceeded 480 seconds. No bootable WM artifact was produced |

The native replays compiled the event loop and reducers with scripted port
reads and a state recorder in place of drawing. No live WM pixel or physical
input claim follows from those runs. The visual verdict is **REVISE**.
A theme score requires actual guest captures. The isolated drawing harness
reached its iteration limit. Long-running heap behavior is unmeasured.

## Live gate

On a fresh boot, wait for `[integrated-demo] render-ready` and leave the
pointer at its initial origin. Run the following command with the guest's
QMP Unix socket and serial file.

```sh
python3 scripts/check/simpleos_wm_qmp_content_controls.py "$QMP_SOCKET" "$SERIAL_LOG" build/wm-controls
```

The driver requires ordered serial receipts and visible QMP screendump
changes. It checks textbox edits, cancellation and submission, thumb and
list movement, maximize, restore, minimize, dock activation and close.
It retains PPM captures for review. Use a new boot for each run.
