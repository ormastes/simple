# DAW music session: tempo map, MIDI parser and session persistence have no owner (2026-12-09)

Status: open. Lane: WP-23 (DAW), acceptance "music session".

## Finding

Inventory of `src/lib` and `src/app` (grep: midi, tempo, bpm, ppq, sequencer,
session, daw) found no owner for:

1. **Tempo map** (tick -> sample with tempo changes). The only tempo math is the
   tracker-lite step sequencer: `src/lib/nogc_async_mut/game2d/audio/sound_asset_sdn.spl:90`
   (`SoundPattern.bpm: f64`) lowered by `src/app/sound/main.spl:60`
   (`step_ms = 60000.0 / bpm / steps_per_beat`, truncated to whole ms). That is
   float, millisecond-resolution and single-tempo: at 90 BPM a 16th step is
   166.67 ms and truncation drifts; no PPQ, no tempo changes.
2. **MIDI** short-message / SMF parser: no `midi` module anywhere in `src/lib`.
3. **DAW session** model and save/load: none. The editor mixer
   (`src/lib/nogc_sync_mut/editor/panels/audio_mixer.spl:17`) holds a `solo`
   UI flag but nothing persists a session.

Fixed in the same lane (cheap red in the existing owner): `BusGraph` had mute
but no solo, so the editor's solo flag could not affect a render. Added
`AudioBusNode.soloed` + `BusGraph.set_soloed` and solo gating in
`render_period` (`src/lib/nogc_async_mut/engine/audio/bus.spl`). Spec:
`test/01_unit/lib/engine/daw_session_mixdown_spec.spl` (3 red -> 6/6 green;
sabotaging the gate returns it to 3 failed).

## Reproduction

`test/01_unit/lib/engine/daw_tempo_midi_session_spec.spl` (tagged
`@tag:in-development`) fails at import:
`Module "std.common.media" does not export 'tempo_map'`.

## Oracles pinned (must not be weakened)

- 120 BPM, 480 PPQ, 48 kHz: tick 480 -> sample 24000 (50 samples/tick).
- Change to 90 BPM at tick 1920 (bar 2, 4/4): tick 1920 -> 96000, 1921 -> 96066
  (floor of 96000 + 200/3), 1923 -> 96200, 1920+432000 -> 96000+28800000
  (10 minutes, zero drift; integer/rational positions only).
- MIDI bytes `90 3C 64 40 64 3C 00 80 40 40` -> note_on 60, note_on 64 (running
  status), note_off 60 (velocity 0), note_off 64.
- Session save via `file_atomic_write*` then load returns track names
  `Drums 🥁`, `베이스`, `Café` byte-exact, plus gains, mute/solo and tempo.

## Unblock condition

Owners land (proposed: `std.common.media.tempo_map`, `std.common.media.midi`,
`std.nogc_sync_mut.media.daw_session` saving through
`std.nogc_sync_mut.io.file_ops.file_atomic_write`), registered in
`config/api/capability_owners.sdn`; the spec passes unchanged and its
`@tag:in-development` line is removed.

## Update 2026-12-09: tempo map and MIDI parser landed

- `src/lib/common/media/tempo_map.spl` (`TempoChange`, `tempo_tick_to_sample`):
  tempo as exact us/quarter (MIDI-native, BPM constructors), fixed denominator,
  one floor at the end; invalid maps and i64 overflow are Err (review fix).
- `src/lib/common/media/midi.spl` (`MidiEvent`, `midi_parse_short_messages`):
  running status, velocity-0 note-off, real-time bytes skipped anywhere, sysex /
  system common skipped and cancel running status, truncated / interrupted /
  orphan input is `Err(CodecError.*)`.
- Reproducing spec: `test/01_unit/lib/engine/daw_tempo_midi_session_spec.spl`
  (oracles unchanged; was import-fail, now 8/8 green, in-development tag removed).
  Generalization scenarios in the same file: multi-change exact positions at
  44.1 kHz, invalid maps, real-time interleave + sysex, program change / pitch
  bend, truncated/orphan/interrupted/unterminated input. Sabotage (per-tick
  floored rate; velocity-0 not mapped) -> 3 red; restored -> 8/8.

Still open: session save/load. The scenario moved unchanged to
`test/01_unit/lib/engine/daw_session_persistence_spec.spl` (still
`@tag:in-development`, fails at import of `std.nogc_sync_mut.media.daw_session`).
Unblock: that owner lands, saving through `file_atomic_write` with UTF-8-safe
SDN escaping of track names, and the spec passes unchanged.
