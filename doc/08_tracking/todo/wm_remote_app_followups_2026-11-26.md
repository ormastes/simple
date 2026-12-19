# TODO: remote application presentation follow-ups

Bug: wm_host_external_content_owner_2026-07-29
Plan: doc/03_plan/ui/wm_remote_app/remote_app_presentation_plan.md
Filed from the wave 2 review, 2026-11-26. Item 2 is done (2026-12-11); items
1 and 3 are open.

## 1. A present copies the whole slot on the frame thread (P1, perf)

`wm_remote_surface_read_rect` (`src/lib/nogc_sync_mut/ui/wm_remote_surface.spl`)
snapshots the entire slot with `file_copy` before reading, for a full frame
and for a damage rectangle alike. At the admitted maximum (8192 x 8192) that
is 256 MB per present, done inside the request handler that the compositor's
frame loop runs.

Wanted: copy only the bytes the present needs. A damage present should read
just the damaged rows; a full present should read once, not copy and then
read. The read must stay SIGBUS-proof, i.e. it must not map the client's
slot. That needs a positional bounded read into raw memory, which no
existing `std` wrapper provides; a new `rt_*` for it needs both the C and
the Rust lane.

Acceptance: a spec that presents a 16 x 16 damage rectangle on a large
surface and shows the bytes read are proportional to the rectangle, plus the
existing truncated-slot case still refused.

## 2. A remote window gets no input before its first accepted present (P2) - DONE 2026-12-11

Done: `remote_input_target` takes the open remote surface ids and
`hosted_remote_app_pump_forward_input` passes them from the surface table;
`content_owner` is no longer consulted for input. Case "queues a button
press for a remote window that has not presented yet" in
`test/02_integration/app/hosted_remote_app_input_spec.spl` (3/3 pass; it fails
without the change). Original report:

`HostGuiEventRouter.remote_input_target`
(`src/os/compositor/host_gui_event_router.spl`) recognises a remote window by
`content_owner == HOST_CONTENT_OWNER_PIXEL`, and the owner only becomes PIXEL
when the first frame is admitted. Between `surface-open` and that frame,
pointer and key events over the window are not queued for the client.

Wanted: ownership for input decided by the surface table (the window has a
remote surface row), not by whether a frame has arrived.

Acceptance: `hosted_remote_app_input_spec.spl` gains a case that opens a
surface, sends a button event before any present, and finds it in the queue.

## 3. The forwarded key space is undocumented (P2, docs)

`hosted_remote_app_pump_key` (`src/os/hosted/hosted_remote_app_pump.spl`)
forwards `rt_winit_event_key_keycode` values unchanged, so the `key` field of
a `key|0|0|<key>|<action>` row is a winit keycode on the windowed host, while
the `surface-input` verb passes through whatever integer the injector sent.
A client cannot tell which key space it is reading, and no modifier state is
carried.

Wanted: one documented key space for the event row (and the translation at
the pump if it is not winit's), the action values, and a statement about
modifiers, in the plan and in the client module's `wm_remote_app_poll_events`
doc comment.

## 2026-12-18 Owner Lifecycle Triage (`TODO#991`, Wave 2 Lane B)

Triage of the marker-only `TODO#991` umbrella note against the current tree (`work/rel100-w2-b-20261218`):

| Item | Verified Code Status (2026-12-18) | Owner Lifecycle Decision |
|---|---|---|
| **1. Full-slot copy in `wm_remote_surface_read_rect` (P1, perf)** | **Open:** `src/lib/nogc_sync_mut/ui/wm_remote_surface.spl:63-78` still runs `file_copy(path, snapshot_path)` before `file_mmap_raw` for both full frames (`wm_remote_surface_read`) and damage rects (`src/app/play/wm_remote_app_host.spl:251,267`). Note: `src/lib/nogc_sync_mut/sffi/fs.spl:210-217` (`rt_fd_pread` / `file_pread_fd`) and `src/lib/nogc_sync_mut/io/retained_file.spl:736` (`retained_file_read_at`) now provide positional bounded reads on POSIX; cross-platform Windows/POSIX wiring in `wm_remote_surface.spl` remains to be implemented. | Keep open under `src/lib/nogc_sync_mut/ui/wm_remote_surface.spl` (P1 perf): replace `file_copy` with bounded positional row reads (or platform-guarded fallback) plus a damage-bytes proportionality spec. |
| **2. Pre-present remote input target (P2)** | **Verified DONE (2026-12-11):** `HostGuiEventRouter.remote_input_target` (`src/os/compositor/host_gui_event_router.spl:115-158`) checks `remote_window_ids` passed by `hosted_remote_app_pump_forward_input` (`src/os/hosted/hosted_remote_app_pump.spl:140-143`) from `pump.state.rows` instead of `HOST_CONTENT_OWNER_PIXEL`. Pinned in `test/02_integration/app/hosted_remote_app_input_spec.spl:96-115`. | Closed (verified in source and spec). |
| **3. Forwarded key space documentation (P2, docs)** | **Open:** `hosted_remote_app_pump_key` (`src/os/hosted/hosted_remote_app_pump.spl:160-162`) forwards raw `keycode` with `WINDOW_ACTION_PRESS`/`WINDOW_ACTION_RELEASE`; `wm_remote_app_poll_events` (`src/app/play/wm_remote_app_client.spl:120-122`) and `doc/03_plan/ui/wm_remote_app/remote_app_presentation_plan.md` do not yet specify key space, action integer values, or modifier state. | Keep open in-repo for docs (`src/app/play/wm_remote_app_client.spl:120` + `remote_app_presentation_plan.md`); note that `src/os/hosted/hosted_remote_app_pump.spl` and `src/os/compositor/host_gui_event_router.spl` are `phase1_frozen` here and owned externally by `https://github.com/ormastes/simple-os` (`config/check/frozen_migrated_sources.sdn`), so any pump-side key translation lands in `simple-os`. |

**Disposition for `TODO#991`:** `completed` — marker-only triage finished; Item 2 is verified closed, Item 1 stays scoped to `wm_remote_surface.spl`, and Item 3 is split cleanly between in-repo client/plan docs and `simple-os` (`src/os` frozen).

