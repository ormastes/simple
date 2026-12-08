# Editor fold cursor-ride and selection-range preservation rewound by e274cd33719 (2026-12-08)

- **Status:** FIXED (work/editor-controller-spec-red-20261208)
- **Class:** (b) product regression via stale-snapshot rewind

## Symptom

`test/03_system/gui/editor_controller_spec.spl` on release/1.0.0:
- "hydrates async LSP selection ranges ..." — Enter on a Selection Ranges row
  dropped the other-span multi-selection (`selection_range_count` 1, want 2).
- "hydrates async LSP folding ranges ..." and "folds and unfolds active
  Markdown sections ..." — a cursor inside a newly folded body stayed on a
  hidden row (`cursor_row` 1, want 0).

## Cause

`e274cd33719` ("chore: merge all share-history worktree branches into main",
2026-08-27) deleted, without mention:
- the fold cursor-ride added by `cd25580ff88` (2026-07-31) in
  `EditorController._toggle_active_markdown_fold` and `_apply_lsp_folding_ranges_result`
  (`src/app/editor/editor_controller.spl`);
- the same-span selection preservation added by `ccab10fb12b` (2026-08-19) in
  `ctrl_apply_selected_lsp_selection_range`
  (`src/app/editor/editor_ctrl_lsp.spl`, the path Enter takes) and the method
  twin in `editor_controller.spl` (reverted to exact-range matching).

## Fix

Restored those hunks verbatim.

## Specs

- Reproducing: the three scenarios above (red before, green after).
- Generalization (new, both red without the fix, green with it):
  "keeps every other-span multi-selection when a selection range is applied"
  (two other-span ranges survive Enter and Shift+Alt+Right) and
  "parks the cursor on the visible fold header wherever it sat inside the
  folded body" (nested section, later section, header column kept, unfold
  does not move).
