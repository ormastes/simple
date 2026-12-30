# Dragging a window smaller than 160x120 enlarges it

Status: CLOSED. Found 2026-12-23 (linux_aarch64) while checking `wm_scene_web_lane_layout_scrambled_2026-07-03`; fixed 2026-12-23 (Lane A8).

## Reproducer

`SIMPLE_LIB=src <seed> test test/01_unit/os/compositor/wm_glass_theme_evidence_spec.spl --mode=interpreter`

The example "preserves focus drag maximize restore and title text updates on HostCompositor" drags a 140x100 window by its
title bar. Expected: only the position changes. Observed: the window becomes 160x120.

## Cause

`64786cfa61a` (21 Dec) made the drag in `src/os/compositor/wm_action_lifecycle.spl` call
`wm_lifecycle_clamp_to_work_area`, which applies the minimum size as well as the position limit.

| `wm_action_lifecycle.spl` | Spec (seed sha256 `7822808a...`) |
|---|---|
| change of `64786cfa61a` reverted | 7/7, rc 0 |
| change restored | 6/7, rc 1 |

## Owner

`src/os` is frozen here; its owner is ormastes/simple-os. The `main` of that repository (`0cbe745`) does not have this
change, so the fault exists only in this copy and is filed here. A forward-port of `64786cfa61a` must keep the position
limit and leave the window size alone.

## Fix (2026-12-23, Lane A8)

Replaced the `wm_lifecycle_clamp_to_work_area` call in `wm_lifecycle_pointer_move`'s drag branch
(`src/os/compositor/wm_action_lifecycle.spl`) with position-only work-area clamping using `dragged.w` and `dragged.h`,
leaving window size and dormant `restore_*` geometry unchanged. Oversized windows clamp cleanly to `(0, work_top)`.

Verified (tip seed `471f3e48...`, `SIMPLE_LIB=src`, `--mode=interpreter`, `linux_aarch64`):
- `test/01_unit/os/compositor/wm_glass_theme_evidence_spec.spl`: 7/7 PASS
- `test/01_unit/os/compositor/wm_drag_small_window_prevention_spec.spl`: 4/4 PASS
- `test/01_unit/os/compositor/wm_gui_os_event_fixes_spec.spl`: 8/8 PASS
- `test/01_unit/os/compositor/wm_action_applier_prevention_spec.spl`: 4/4 PASS
