# UISession.dispatch costs ~11 ms per pointer event, over a frame for hover

- **Date:** 2026-12-21
- **Status:** OPEN
- **Severity:** Medium. Host WM hover/wheel now reach window content, and each one pays a full `UISession.dispatch`.
- **Area:** `src/lib/nogc_sync_mut/ui/session.spl` (`dispatch`, `dispatch_to_surface`), caller `src/app/ui.web/wm_bridge.spl` (`deliver_host_wm_content_pointer`)

## Measurement

Windows 11 host, seed `C:/dev/keep/seeds/simple-local-20261205-lazyjit-beta.exe`
(interpreter, `SIMPLE_LIB=src`), two Headless windows, 200 events per row, two runs.

| path | base `aaa8e7a1bab` | this change |
|---|---|---|
| `UISession.dispatch_to_surface(MouseEvent move)` alone | n/a | 10.3-11.5 ms |
| host loop `move` (hover) | 6.7-7.0 ms (dropped) | 18.1-18.7 ms (delivered) |
| host loop `up` | 6.7-7.1 ms (dropped) | 16.1-16.8 ms (delivered) |
| host loop body `down` | 45.7-46.7 ms | 63.4-64.3 ms |
| SimpleWeb surfaces (not delivered, `dom-lane`): hover / down | 6.7-7.0 / 45.7-46.7 ms | 6.0-6.4 / 43.9-44.5 ms |

`dispatch` runs `update_state`, a tree diff, lifecycle/access event recording
and `_sync_access_store_snapshot` on every event. Hover at ~18 ms/event is over
the 16.7 ms frame budget at 60 Hz.

Hypothesis (not measured): the body `down` base cost (~46 ms) is mostly the bridge calling
`shared_wm_dispatch_pointer` three times per event
(`host_wm_pointer_runtime_command`, `..._translation`, `host_wm_apply_pointer`),
each rebuilding the Draw IR hit forest.

## Fix direction

- Coalesce `move` per frame in the host loop (deliver the latest only).
- Skip the tree diff / access snapshot sync for pure hover when `update_state`
  leaves the tree unchanged.
- Compute the chrome dispatch once per event in `wm_bridge` and reuse it.
