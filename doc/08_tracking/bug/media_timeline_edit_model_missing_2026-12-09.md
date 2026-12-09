# Media timeline clip-edit model missing (WP-24) — 2026-12-09

**Status:** open (known-red spec)
**Spec:** `test/01_unit/lib/common/video/timeline_edit_gap_spec.spl` (tagged `@tag:in-development`)

## Defect

There is no clip/track timeline model for video editing anywhere under
`src/lib` or `src/app`. `std.common.media` provides exact timebases
(`core.spl:85 RationalTimebase`), SMPTE timecode and A/V sample alignment
(`timecode.spl`, added in this WP-24 slice), and raw Y4M/WAV export, but no
`Clip`/`Track` with split, ripple delete, or overlap policy.
`src/lib/nogc_async_mut/engine/animation/timeline.spl` (registry row
`animation_timeline`) is a keyframe animation timeline, not a clip track.

The spec fails at import: `std.common.media.timeline` does not exist
(`timeline_edit_gap_spec.spl:23`).

## Required contract (oracles in the spec)

- split clip at timeline frame N: durations `N - start` and `end - N`, sum exact
  (`timeline_edit_gap_spec.spl:26`);
- ripple delete: every later clip's start decreases by the deleted duration
  (`:44`);
- insert overlapping an existing clip on one track: refused (`Err`), track
  unchanged (`:56`).

All positions are integer frame indices; rate conversions go through
`std.common.media.timecode` so there is no float drift.

## Unblock condition

Add `src/lib/common/media/timeline.spl` (owner: `std.common.media`) with
`Clip(id, start, duration)`, `Track(clips)` kept sorted by start, and
`track_insert` / `track_split` / `track_ripple_delete` returning
`Result<Track, CodecError>`. Spec goes green; drop the in-development tag.

## Also not present (reported, not built)

No compressed video codec encode/decode: `core.spl lookup_format_policy`
lists `h264`, `hevc`, `vvc`, `av1`, `av2`, `vp9` as policy rows only; the
only video export is uncompressed `y4m` / `raw_yuv`.
