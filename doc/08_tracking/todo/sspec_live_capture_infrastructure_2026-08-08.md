# TODO — Build real live-capture infrastructure for E7 domain evidence profiles

- Status: open. Landed: terminal output, interactive terminal, widget scene, 2D readback, audio samples, ML run. Distinct from the untyped-evidence
  migration backlog (that is a search-and-triage problem over existing specs; this is new
  engineering to build capture drivers that don't exist yet).
- Landed foundation these lanes build on: `src/lib/common/spec/evidence/format/{terminal_grid,
  action_trace,text_protocol,binary_layout,scene_profile,simulation_profile,audio_profile,
  ml_profile,json_document}.spl` — all currently take CONSTRUCTED input, proven by unit spec,
  never a live source.
- Proven precedent for what "live" means in this codebase's typed-evidence terms:
  `src/lib/common/spec/evidence/format/exec_capture.spl` (real process, via
  `std.nogc_sync_mut.sffi.system.process_run`) and `format/file_capture.spl` (real file I/O
  via `std.io_runtime` + `std.common.crypto.sha256`).
- What remains, per domain, each its own scoped sub-lane (none started):
  - TUI: **first real slice LANDED 2026-08-08** —
    `test/03_system/tools/spipe/examples/live_terminal_capture_spec.spl` proves a real
    subprocess's real stdout (via `process_run`, the same facade `exec_capture.spl` uses)
    converted into a `TerminalSnapshot` via `terminal_snapshot_from_rows` and asserted
    through the typed-evidence comparator with `check_exact` on both grid-level fields and a
    semantic region — sabotage/revert proven, no fixture literal in the assertion path.
    CORRECTION to this TODO's original candidate: `SgttiTestDriver`
    (`src/lib/nogc_sync_mut/ui_test/sgtti.spl`) is NOT a process launcher — research
    confirmed it only snapshots an already-built in-process `Compositor`/`WinTextSnapshot`
    state and never spawns a real OS process or reads a real terminal, so it is the wrong
    integration point. **Interactive terminal LANDED 2027-01-02** —
    `src/lib/nogc_sync_mut/spec/evidence/format/terminal_session_capture.spl` starts a program in
    a real pseudo terminal, sends keys turn by turn, waits until the screen shows the text of the
    turn and the program is quiet, and gives one `TerminalSnapshot` per turn. The screen is
    `std.common.term.screen`. The program is ended and reaped before the capture returns.
    Spec: `test/03_system/tools/spipe/examples/live_terminal_session_capture_spec.spl` with
    `test/fixtures/terminal_session_capture/task_list.spl`; run on the bootstrap seed only.
    Still missing: colours and attributes in the snapshot; ending a process that the program
    leaves behind and that ignores SIGHUP or called setsid (`std.sys.pty` has no group kill); a
    sign that the runtime holds back the first bytes of an unfinished UTF-8 character; a proof that
    the program read the keys (a turn whose text their echo alone can show is refused); resizing during a session; Windows
    (`spawn_configured_v1` refuses there); a capture of one of the TUI applications of this repo.
    `interactive_surface_manual_spec.spl` remains fixture-driven.
  - GUI action trace: same SGTTI driver, live dispatch instead of constructed
    `UiActionStep` records.
  - 2D/3D scene: a real Draw IR / Engine2D/Engine3D readback feeding `scene_profile.spl`,
    not a hand-built `DrawScene`/`Scene3D`. See `doc/07_guide/ui/rendering/backend_isolation_guide.md`
    for the facade rules this MUST go through (never touch backend/`rt_*` calls directly
    from a typed-evidence adapter).
    **2D readback LANDED 2027-01-02** (software backend, rectangles):
    `test/03_system/tools/spipe/examples/live_engine2d_readback_capture_spec.spl` measures the
    visible bounds and pixel count of each colour from `Engine2D.read_pixels`. Still missing: a
    Draw IR scene, text and images, a GPU backend, and every 3D readback. `scene_profile.spl` has
    no pixel model, so the spec does the measuring itself.
  - Simulation: a real running simulation harness feeding `simulation_profile.spl`'s
    `TimelineEvent` stream.
  - Audio: real captured samples (file or live) feeding `audio_profile.spl`, likely via
    `file_capture.spl` composed with an audio-file decoder, once one exists in
    `src/lib/common/`.
  - ML: a real model run feeding `ml_profile.spl`'s `MlMetric`/`MlPrediction` records —
    depends on what ML runtime, if any, this repo has a facade for; needs its own research
    pass before design.
- Resume: this is NOT ready to hand to a single agent as one lane — each domain needs its
  own research pass (what real capture surface already exists in this repo per domain,
  matching the "reuse the facade, don't touch `rt_*` directly" discipline in
  `.claude/skills/spipe.md`) before a design doc can be written, the way
  `untyped_evidence_migration_design.md` was written before that lane's implementation
  started. Do not skip straight to implementation.
- Estimated scope: multi-session, likely one dedicated research+design+implement cycle per
  domain (TUI, GUI, 2D/3D, simulation, audio, ML) — not a single bounded task.
