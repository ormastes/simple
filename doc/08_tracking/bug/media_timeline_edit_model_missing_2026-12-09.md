# Media timeline clip-edit model missing (WP-24) — 2026-12-09

**Status:** fixed (thin slice) 2026-12-10 — `work/gap-video-timeline-20261210`
**Spec:** `test/01_unit/lib/common/video/timeline_edit_spec.spl` (renamed from
`timeline_edit_gap_spec.spl`; `@tag:in-development` dropped, 8/8 green)

## Defect

There was no clip/track timeline model for video editing anywhere under
`src/lib` or `src/app`. `std.common.media` provided exact timebases
(`core.spl:85 RationalTimebase`) and SMPTE timecode (`timecode.spl`), but no
`Clip`/`Track` with split, ripple delete, or overlap policy.
`src/lib/nogc_async_mut/engine/animation/timeline.spl` (registry row
`animation_timeline`) is a keyframe animation timeline, not a clip track.
Before the fix the spec failed at import:
`Module "std.common.media" does not export 'timeline'` (outcome=ERROR).

## Fix

- `src/lib/common/media/timeline.spl` (owner `std.common.media`): `Clip`
  (id, source, start, source_in, source_out, source_duration — integer frames),
  `Track`, `Timeline` (fps_num / fps_den). Edits `edit_insert`,
  `edit_ripple_delete`, `edit_trim_in`, `edit_trim_out`, `edit_split`,
  `edit_move` are lists of primitive add/remove/shift ops applied atomically by
  `timeline_apply` and inverted exactly by `edit_invert`. Every op re-validates:
  no overlap on a track, unique ids, 0 <= in < out <= source_duration, start >= 0.
  Errors are named (`TimelineError.kind()`: Overlap, InvalidClip, DuplicateClip,
  UnknownClip, UnknownTrack, InvalidRate, StaleHistory, Corrupt, UnknownFormat,
  UnsupportedVersion, Io, NothingToUndo).
- Undo/redo: `TimelineSession` records each edit on the shared
  `std.common.command.history.CommandHistory` (no second undo system).
- Display: `timeline_frame_timecode` delegates to `std.common.media.timecode`
  (29.97 drop-frame per SMPTE ST 12-1).
- Persistence: `timeline_encode` / `timeline_decode` (canonical SDN, re-encode
  equality check, invariants re-applied on load);
  `src/lib/nogc_sync_mut/media/video_timeline_file.spl` saves through
  `file_atomic_write`.

## Evidence

- Reproducing: split / ripple delete / overlap-insert oracles
  (REQ-WP24-008..010).
- Generalization: split at playheads 1, 450, 1234, 1799; trims, move, full
  six-edit undo/redo against canonical snapshots, damaged-SDN named errors.
- Sabotage: disabling the overlap check and the shift inversion turned 6/8 red.

## Still open (reported, not built)

- No compressed video codec encode/decode: `core.spl lookup_format_policy`
  lists `h264`, `hevc`, `vvc`, `av1`, `av2`, `vp9` as policy rows only.
- No transitions, keyframes, linked A/V clips, or multi-track ripple.
- `CommandHistory` labels are session-local (`timeline.edit#N`); routing
  timeline labels through `EditorApp.command_history` is not wired.
