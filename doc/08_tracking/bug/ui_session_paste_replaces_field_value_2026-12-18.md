# UISession paste replaces the whole field value instead of inserting at the caret

Status: OPEN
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
"pastes at the caret instead of replacing the field". The file is tagged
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
