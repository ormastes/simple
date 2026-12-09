# DAW music session: tempo map, MIDI parser and session persistence have no owner (2026-12-09)

Status: closed (all three owners landed; see updates below). Lane: WP-23 (DAW), acceptance "music session".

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

## Update 2026-12-09: session save/load landed (closed)

- `src/lib/nogc_sync_mut/media/daw_session.spl` (`DawSession`, `DawTrack`,
  `DawClip`, `DawSessionError`, `daw_session_save` / `daw_session_load`,
  `daw_session_encode` / `daw_session_decode`). Reuses: `TempoChange` from
  `std.common.media.tempo_map` (exact us/quarter ratios; a loaded map is
  validated by `tempo_tick_to_sample`), canonical SDN from `std.common.sdn`,
  and `std.nogc_sync_mut.io.file_ops.file_atomic_write` for the save.
- Layering: the spec's path `std.nogc_sync_mut.media.daw_session` is kept —
  file I/O is sync and the module imports only `common` and `nogc_sync_mut`.
  `DawTrack` carries the persisted half of `AudioBusNode` (volume_db, muted,
  soloed) but does not import `std.nogc_async_mut.engine.audio.bus`; the engine
  builds its `BusGraph` from the loaded tracks. `clips` and `tempo_changes`
  are defaulted fields, so the reproducing spec's constructor is unchanged.
- Fail-closed load: whole document decoded before a session is built; named
  errors `Io`, `UnknownFormat`, `UnsupportedVersion(v)`, `Corrupt` (missing /
  extra / mistyped fields, invalid tempo map or clip, any file that is not the
  canonical encoding of what it parses to). Save rejects non-finite gains and
  invalid maps before writing anything.
- Reproducing spec: `test/01_unit/lib/engine/daw_session_persistence_spec.spl`
  (oracles unchanged; import-fail -> 1/1 green; `@tag:in-development` removed).
- Generalization spec: `test/01_unit/lib/engine/daw_session_roundtrip_spec.spl`
  (4/4): empty session; 120 -> 128.5 -> 90 BPM map kept as 120000000/257 and
  2000000/3 us with tick 2400 -> sample 118412 after reload; clip ticks; gains
  -3.1 and 0.1+0.2 bit-exact; quoted + emoji name; unknown format, version 2,
  truncated, mistyped, invalid tempo, missing file; NaN gain writes nothing.
- Sabotage: saving `uspq_num / uspq_den` with den 1 -> 1 red; accepting any
  version -> 1 red; restored -> 4/4.

### Review fixes (PR #15792)

- `_check` now also refuses non-finite gains, clips whose
  `start_tick + length_ticks` overflows i64. A mapping with no `format` key
  is `UnknownFormat`. The spec gained cases for these and for non-canonical
  text, and it deletes its `/tmp` files.
- r2: an interim bpm/tick-0 agreement check was removed again because it made
  valid sessions unsaveable. Contract: a non-empty `tempo_changes` is
  authoritative and `bpm` is only nominal; `bpm` is the constant tempo only
  when `tempo_changes` is empty. 128.5 BPM at tick 0 and SMF uspq 491803 at
  tick 0 round-trip (spec scenario REQ-WP23-018).
- Probe: emoji, Hangul and accented names containing `"`, `,`, `]`, `{}` and
  newlines round-trip byte-exact through encode/decode (the `_sdn_split_top_commas`
  byte/char concern does not reproduce).
- Open, not fixed here: `file_atomic_write`'s in-place fallback
  (`src/lib/nogc_sync_mut/io/file_ops.spl`, `_atomic_in_place_allowed`; taken
  on EPERM/EACCES/EROFS at temp-open or EBUSY/EXDEV at rename) rewrites the
  target in place. A crash during that write can leave a truncated session,
  which the next load rejects as `Corrupt`, but the previous contents are
  lost. Unblock: a caller-selectable strict mode in `file_ops` (owner
  decision); `daw_session_save` would then refuse instead of falling back.
