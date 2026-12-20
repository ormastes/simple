# IDE build problems do not shift with edits (2026-12-09)

- **Area:** editor / IDE Problems (WP-09 edit -> diagnose -> jump loop)
- **Status:** layer 1 and layer 2 FIXED 2026-12-09; build-output producer gap FIXED 2026-12-10 (below)
- **Spec (green; was red, tag removed):**
  `test/01_unit/lib/editor/services/build_problems_marker_shift_spec.spl`
  -- failed `expected 2 to equal 4` / `expected 10 to equal 12` before the fix: the jump landed
  on the build's unshifted line (col clamped to that line's length).
- **Green specs:** `test/01_unit/lib/editor/services/build_problems_navigation_spec.spl`
  - "keeps build problems when the user types in insert mode, and reports the
    jump as stale" (layer 1 reproducer; red before the fix: `expected 0 to equal 2`)
  - "marks a jump into an edited buffer as stale ..." (direct buffer edit)

## Defect (two layers)

1. **FIXED 2026-12-09: controller edits deleted build problems.** Every
   insert-mode edit through `EditorController.handle_key` calls
   `_notify_active_lsp_changed` (`src/app/editor/editor_controller.spl:335`,
   `:370`), which ran `clear_diagnostics(doc.path())` and dropped the file's
   `source: "build"` problems too; nothing republishes them, so "next problem"
   said `no problems` after one keystroke. It now calls
   `DiagnosticStore.clear_live_diagnostics` (`src/lib/editor/services/diagnostics.spl`),
   which keeps build problems until the next build, as common IDEs do.
2. **FIXED 2026-12-09: no marker shifting.** `DiagnosticStore` kept the
   build's 0-based line/col, so after lines were inserted above a problem the
   jump landed on the old line number. Now the one edit hook
   (`_notify_active_lsp_changed` in `editor_controller.spl`, and its
   `ctrl_notify_active_lsp_changed` twins in `editor_ctrl_core*.spl`) calls
   `DiagnosticStore.note_edit(path, new_text)` instead of
   `clear_live_diagnostics`. `ctrl_load_build_output` seeds the compiled
   text per file (`track_build_text`); `note_edit` diffs the last known text
   against the new one (unchanged prefix/suffix lines matched directly, the
   lines between aligned by a line-level LCS, then code points inside each
   changed hunk) and maps each build marker: surviving lines keep their text
   and column, same-line inserts before the column
   move the column (code points), a split line carries the marker to the new
   line. **Decision:** a problem whose whole line is deleted is DROPPED (its
   text is gone; a jump would land on unrelated code); one whose characters
   were replaced but whose line survives moves to the edit start. Generalization
   spec: `test/01_unit/lib/editor/services/build_problems_note_edit_spec.spl`
   (12 cases; disabling the diff turns 6 red; the 3 multi-hunk /
   duplicate-line cases added after review were red on the single-region diff).

## Remaining mitigation

`ctrl_next_problem` (`src/app/editor/editor_ctrl_diagnostics.spl`) still
appends `(stale: buffer edited since build)` when the target buffer is dirty:
the marker follows the text, but the problem itself may no longer hold.
An edit path that does not call the hook leaves markers in place until the
next hooked edit; that call diffs from the last known text, so it maps the
skipped edits too. Each hunk is mapped on its own (review P1: a
single-region diff moved a marker on untouched line 50 to line 1 when lines 1
and 100 changed in one notification). Above 250k LCS cells the middle is
aligned greedily in order (first identical line after the previous match).

## Related gap: build output has no producer in the editor (2026-12-09)

`ctrl_load_build_output` (src/app/editor/editor_ctrl_diagnostics.spl) has no
caller outside specs: the editor has no build/test task runner whose captured
output could feed it (no `build`/`run`/`test`/`task` command in
src/app/editor/commands.spl; process spawning exists only for the debug
adapter, editor_ctrl_debug.spl). Next-problem IS wired (F8 in
keybindings.spl, editor_controller.spl handle_key, editor_ctrl_core.spl
ctrl_dispatch_normal_key; `:next-problem` / palette "Next Problem").
Unblock: add a build/test task command that captures stdout+stderr and passes
it to `ctrl_load_build_output`.

**FIXED 2026-12-10.** `ctrl_run_build` (`src/app/editor/editor_ctrl_diagnostics.spl`)
runs `EditorController.build_argv` (argv list, no shell; default
`["bin/simple", "check"]`) through the existing
`process_run_bounded` (`src/lib/nogc_sync_mut/io/process_ops.spl`) under
`build_timeout_ms` (default 300000), feeds stdout+stderr to
`ctrl_load_build_output` (build problems replaced, live ones kept) and reports
`build ok|failed (exit N): K problems`. A timeout
(`process_bounded_timed_out`) or a launch failure (exit -1) clears the previous
build problems and says so. Wired as `:build`, palette "Build", and the three
command dispatchers. Same change fixed the F3 parser's path split: a path with
spaces after a `<prefix>: ` or an absolute path is now kept whole
(`_diag_f3_path` in `src/lib/editor/services/diagnostics.spl`; was red:
`expected d.spl to equal /tmp/a b/c d.spl`). Spec:
`test/01_unit/lib/editor/services/build_runner_spec.spl` (7 cases: fake `.shs`
build under a spaced dir, clean build, timeout, unlaunchable, no command,
`:build` parse, spaced-path generalization). Still open: no interactive cancel
(the deadline is the cancel); the build blocks the editor loop while it runs;
an unprefixed RELATIVE F3 path with spaces keeps only its last word.
