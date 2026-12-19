# UISession paste replaces the whole field value instead of inserting at the caret

Status: CLOSED (P2, fixed 2026-12-19)
Severity: P2
Found: 2026-12-18 (hosted WM input lane)

## Defect

`UISession._clipboard_paste_focused` (`src/lib/nogc_sync_mut/ui/session.spl:929-946`)
sets the focused widget's `value` to the clipboard text
(`node.set_prop("value", entry.data)`). It ignores the caret and any existing
text. `_clipboard_copy_focused` (`:899-909`) and `_clipboard_cut_focused`
(`:912-927`) likewise act on the whole value and ignore the selection.

Observed: a field holding `abc`, caret at the end, Ctrl+C then Ctrl+V leaves
`abc`. Expected: `abcabc`.

The hosted WM loop passes `ctrl=false` for every key today, so this is not yet
reachable from it; the bare-metal compositor and any caller of
`dispatch_key_with_modifiers` reach it.

## Reproducer

`test/01_unit/lib/common/ui/pointer_key/session_paste_at_caret_spec.spl`, example
"pastes at the caret instead of replacing the field". The file was tagged
`# @tag:in-development`: it is expected to fail and is skipped in whole-suite
runs until this bug is fixed:

```
SIMPLE_LIB=src <seed> test test/01_unit/lib/common/ui/pointer_key/session_paste_at_caret_spec.spl
  expected abc to equal abcabc
```

## Unblock condition

Paste inserts the clipboard text at the caret (replacing the selection when
one exists), and copy/cut act on the selection when one exists. The caret and
selection props already exist (`caret`, `selection_start`, `selection_end`);
`common.ui.widget_hit` has the char-indexed helpers. When fixed, the example
above goes green; add a second example for paste over a selection.

## Owner

The UI session / widget layer (`src/lib/nogc_sync_mut/ui/session.spl`). The
hosted WM lane does not own that file.

## Fix (2026-12-19)

`common.ui.widget_hit` gained two char-indexed helpers next to the existing
caret editing: `widget_selected_text` (the selection, or `""`) and
`widget_replace_selection` (replace the selection, or insert at the caret when
it is empty; caret lands after the inserted text, selection collapsed).
`UISession._clipboard_paste_focused` and `_clipboard_paste_history_focused`
now call `widget_replace_selection`; `_clipboard_copy_focused` and
`_clipboard_cut_focused` act on the selection when one exists and keep the
whole-value behaviour when nothing is selected. Caret edits and moves in
`widget_dispatch_key` and composition commit now collapse the selection onto
the caret (`_move_caret`), so a stale Ctrl+A range never outlives them.

## Close evidence

close_evidence reproducer=test/01_unit/lib/common/ui/pointer_key/session_paste_at_caret_spec.spl prevention=test/01_unit/lib/common/ui/pointer_key/session_paste_selection_spec.spl

- Reproducer `session_paste_at_caret_spec.spl`: `abc` + Ctrl+C, Ctrl+V gives
  `abcabc`; `@tag:in-development` removed. 1/1 passed.
- Prevention `session_paste_selection_spec.spl`: paste at start and middle,
  paste over a selection, empty clipboard, copy and cut of a selection, and
  a select-all dropped once an arrow key moves the caret.
  7/7 passed with the fix; without it 5 of the first 6 fail (the empty-clipboard example
  passes either way).

Run with `SIMPLE_LIB=src simple-local-20261205-lazyjit-beta.exe test <spec>`.
