# UISession.dispatch costs ~11 ms per pointer event, over a frame for hover

- **Date:** 2026-12-21
- **Status:** OPEN (mitigated 2026-12-23: median `down` is under the 8 ms target, not every run; hover can still lag at 120/144 Hz, see "Remaining")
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

- Drop a `move` when a newer one is already buffered (deliver the latest only).
  Never hold a move for a later frame; see the rate-limit note under "Remaining".
- Skip the tree diff / access snapshot sync for pure hover when `update_state`
  leaves the tree unchanged.
- Compute the chrome dispatch once per event in `wm_bridge` and reuse it.

## Profile (2026-12-22)

Same host and seed, two Headless windows, 200 events per row
(`handle_host_wm_pointer_event` on a `WmBridge`, same fixture as
`host_wm_content_event_routing_spec`). Sub-step timing by temporary
`time_now_micros` probes, per event:

| step | before |
|---|---|
| `update_state(move)` = `handle_pointer("move")` | 7.2-8.4 ms |
| of which `compute_pixel_layout` (3 nodes) | 4.1-5.0 ms |
| of which `widget_dispatch_pointer_move` (ctx menu / dropdown walks + hover) | 2.5-2.9 ms |
| `_host_wm_scene_from_session` | 3.8 ms |
| `shared_wm_dispatch_pointer` x3 (command, translation, shell state) | 2.0 ms |

Root cause of the per-node cost: every widget-store read on the seed
interpreter is 60-130 us (`get_prop` ~125 us, `kind_name` ~70 us), so work
scales with the number of store reads, and pointer-move re-laid-out the whole
tree each event although nothing had changed.

## Fix

- `common/ui/event.spl`: the `move` path reuses the previous layout when the
  widget-store revision, root id and viewport are unchanged
  (`_pointer_move_layout`). Layout reads only the store, so the revision is an
  exact key.
- `common/ui/widget_store_ops.spl`: a prop write with the value already stored
  returns without write-back or revision bump (hover re-writes `ui_hover` on
  every node each move). New `WidgetNode.get_props(keys)` and `record()` read
  several props / kind+visibility with one node lookup; used by layout
  padding/gap parsing, the pointer-move drag/capture reads and the open
  context-menu / dropdown walks.
- `common/ui/access_snapshot.spl`: the bounded access log slices only when it
  is over `UI_ACCESS_MAX_EVENTS` instead of copying all 64 events per event.
- `common/ui/surface.spl` + `session.spl`: `update_tree_focus` replaces the
  `update_tree` + `update_focus` pair (one entry rebuild, no retained-focus
  tree search whose result was overwritten anyway).
- `app/ui.web/wm_bridge.spl`: one `shared_wm_dispatch_pointer` per host event,
  shared by the command, the translation (`shared_wm_translate_pointer_dispatch`)
  and the shell-state update; window geometry read with one `get_props` on the
  tree root instead of four surface re-resolutions.

## After

| path | before | after |
|---|---|---|
| `UISession.dispatch_to_surface(MouseEvent move)` | 9.2-11.6 ms | 4.1-4.2 ms |
| `UISession.dispatch(move)` on the active surface | 8.4-9.8 ms | 3.5-3.7 ms |
| `update_state(move)` | 7.2-8.4 ms | 2.7-2.9 ms |
| host loop `move` (hover, delivered) | 15.5-17.4 ms | 7.8-8.2 ms |
| host loop `up` (delivered) | 14.2-15.9 ms | 10.5-10.8 ms |

Regression check: `test/01_unit/lib/nogc_sync_mut/ui/session_pointer_move_reuse_spec.spl`
(deterministic: a hover move inside the hovered widget leaves the store
revision unchanged and still records its access event; a store change that
moves widgets re-routes hover through a fresh layout; same-value writes do not
bump the revision; `get_props` == `get_prop`).

## Down/up (2026-12-22, second step)

Click cycle `move` -> `down` -> `up` on the body of a Headless window, 200
cycles per run, base and new alternated 9 times on a loaded host (raw ranges;
absolute times drift with host load, the new/base ratio for `down` is 0.21-0.25):

| path | base | this change |
|---|---|---|
| host loop `down` | 35.5-45.4 ms | 8.2-11.2 ms |
| host loop `up` | 10.4-13.5 ms | 5.8-7.7 ms |
| host loop `move` (first hover after a click) | 11.3-14.4 ms | 7.0-9.5 ms |
| `update_state(down)` / `(up)` | 8.0-9.6 / 5.1-6.3 ms | 2.1-2.5 / 1.3-1.5 ms |

The landed commits, 3 alternating runs on a slower host: `down` 50.7-51.8 ->
10.9-11.5 ms, `up` 15.0-15.4 -> 7.4-7.8 ms, first hover after a click
16.1-16.6 -> 9.1-9.5 ms. `down` misses the 8 ms target.

- `down` was mostly not layout. `host_taskbar_runtime_focus` rebuilt and
  diffed the window tree on every click to set `visible` on an already visible
  window (`_set_surface_visible` now returns early; the rebuild also dropped
  the tree's viewport and keybinding tokens). The chrome hit test lifted every
  window and button into a Draw IR hit forest (~7 ms); it now lifts only the
  topmost window under the point, and only inside its button strip.
- The layout cache serves move/down/up/wheel and is keyed on
  `widget_layout_revision()`, which every store write bumps except the
  pointer-interaction props in `WIDGET_LAYOUT_NEUTRAL_PROPS`.
- Pointer-down does one tree walk for popups/floating/excluded nodes; release
  does one walk for buttons and scrollbars.
- `apply_host_wm_runtime_command` no longer activates the surface twice, so a
  body click records one `surface_focus` access event instead of two.

Side effects, kept on purpose:

- A click on an already visible window no longer calls `update_surface_tree`,
  so it records no lifecycle events and no changelog entry. No surface changed;
  the click is still recorded as `surface_focus` and `mouse_down`.
- `widget_dispatch_pointer_up` clears `ui_scrollbar_dragging` for every caller,
  not only through `handle_pointer`. A release ends every kind of press.
- When `host_taskbar_runtime_focus` returns an error, the surface is not
  activated first. A refused focus changes nothing.

Regression check: `test/01_unit/lib/nogc_sync_mut/ui/session_pointer_press_reuse_spec.spl`
(with the layout revision dropped from the cache key, 5 of its 7 cases fail)
and the covered-titlebar case in `window_scene_content_hit_migration_spec.spl`.

## Down, third step (2026-12-23)

Three more reuses. Same click cycle, 5 rounds that alternate the four commits;
median of the run averages, with the range (ms):

| after | `down` | `up` | `move` |
|---|---|---|---|
| start | 9.3 (8.7-10.7) | 6.3 (5.9-7.3) | 7.9 (7.4-8.8) |
| + tree scan kept with the layout revision | 8.5 (7.7-9.2) | 6.5 (5.8-6.9) | 8.0 (7.3-8.6) |
| + window scene kept until an input changes | 7.3 (6.2-7.5) | 5.0 (4.4-5.1) | 6.7 (5.8-6.9) |
| + chrome computed once per event | 6.6 (5.6-6.9) | 4.6 (4.0-4.9) | 6.3 (5.4-6.7) |

The first change only helps `down`; its `up` and `move` differences are noise.

Again after the rebase onto the window-gesture change, 5 alternating rounds on a
busier host: `down` 11.2 (10.4-12.0) -> 7.7 (6.8-9.4) ms, `up` 7.7 (7.1-8.1) ->
5.4 (4.8-6.6) ms, `move` 9.5 (8.8-10.0) -> 7.1 (6.5-8.9) ms. The median `down` is
under the 8 ms target; one of the five runs was over it, at 9.4 ms.

The scene is keyed on the layout revision, the size and new revisions for window
bindings and stacking, open surfaces and their roots, and the chrome theme.
Regression check: `test/01_unit/app/ui/host_wm_scene_reuse_spec.spl`; without any
one of the five keys a case fails.

## Remaining

- `UISession.dispatch_to_surface` surface swaps are still per event; dropping superseded buffered moves (see the
  rate-limit note below) would cut the number of hover dispatches.
- The underlying 60-130 us per widget-store read is an interpreter cost of
  indexing module-global bucket arrays; not addressed here.
- No hover rate limit (2026-12-22): on a 120/144 Hz display raw moves arrive every
  8.3 / 6.9 ms, at or under the ~8 ms dispatch cost, so hover can queue up and lag.
  `HostWmPointerLane` (`wm_bridge.spl`) only drops a repeated position. It must not
  hold a move for a later frame: the `/ui` loop currently blocks in
  `_read_ws_frame_conn` with no idle tick, so a held trailing hover would be lost.
  That is how the loop works today, not a hard limit: `TcpStream.set_read_timeout`
  exists (`io/tcp.spl`), so a tick could be added for TCP. The exact reads would then
  have to survive a timeout in the middle of a frame, and TLS needs the same. The right fix is to drop a move
  when a newer one is already buffered, but the loop cannot see that today:
  `ConnStream.read_bytes` is a blocking exact read, and neither it nor `TcpStream`
  has a peek/readable/pending query. Needed: such a query for TCP and TLS, then
  drain consecutive buffered `move` frames before dispatch and keep the newest.

## Host WM pointer lane follow-ups (Fable review of 587b12f9074, 2026-12-22)

Not performance items; filed here because they concern the same frames. Fixed
2026-12-23; specs in `test/01_unit/app/ui/host_wm_content_event_routing_spec.spl`.

1. **Press origin was shared between connections.** Reproduced through
   `_handle_host_wm_pointer` with two lanes on one `UISession`: another
   connection's idle hover ended a held titlebar press, and its release made a
   content release disappear. The origin is now `HostWmPointerLane.press_origin`
   and `UISession.host_wm_press_origin` is gone.
2. **Malformed `buttons`.** Only a short run of digits counts as reported;
   anything else is -1. No wrong behaviour was reproduced: in the interpreter a
   failed `parse_i32()` happened to read as 3, not 0.
3. **Reconcile ran after dedupe.** Reproduced: a hover repeated at the same
   position did not end a lost press. `host_wm_pointer_lane_admit` now reconciles
   first.
4. **Missing specs** added.

Still open: `tls_serve_loop.spl` starts one handler thread per connection with the
same `server`, which owns the one `UISession`. The spec shares the session in one
thread; it does not show whether the threads really share the object, or whether
their other session writes are safe if they do.

Also open, not fixed: `ui_pressed` and `ui_captured_id` live in the process-wide
widget store. When two connections press content of the same surface at the same
time, the second press clears the first one's capture, so the first release no
longer matches its press. This was so before the 2026-12-22 changes. The fix is
the same as for the press origin: keep the capture per connection.
