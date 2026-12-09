# IDE build problems do not shift with edits (2026-12-09)

- **Area:** editor / IDE Problems (WP-09 edit -> diagnose -> jump loop)
- **Status:** partly fixed (layer 1); layer 2 open, spec in development
- **Spec (red, `# @tag:in-development`):**
  `test/01_unit/lib/editor/services/build_problems_marker_shift_spec.spl`
  -- fails `expected 2 to equal 4` / `expected 10 to equal 12`: the jump lands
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
2. **OPEN: no marker shifting.** `DiagnosticStore` keeps the build's 0-based
   line/col, so after lines are inserted above a problem the jump lands on the
   old line number.

## Current mitigation

`ctrl_next_problem` (`src/app/editor/editor_ctrl_diagnostics.spl`) appends
`(stale: buffer edited since build)` when the target buffer is dirty, so the
user is told the marker may be off until the next build.

## Unblock condition

One edit-notification point (buffer edit -> `(path, row, line_delta)`) that
`DiagnosticStore` uses to shift markers at or below the edited row (and drop
markers whose line was deleted), wired for every buffer edit path. The
in-development spec then passes and its tag comes off.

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
