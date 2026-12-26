# Seed runner: a method on a call's result is not found "in nested call context"

Status: OPEN. P2. Seen once, not reduced.

Running a simple-os spec with the Rust seed (`bin/local/simple test`), a method
body with

    val at = action.slice(5, action.len()).parse_i32()

(`action: text`, inside `if action.starts_with("pick:"):` / `if
self.columns.len() > 0:`) failed every case that reached it:

    semantic: .../apps/file_explorer/_FileExplorer/window_form.spl:38:17:
    method 'parse_i32' not found on value of type str in nested call context

Binding the slice first is accepted (the same file after the change, and
`app.spl` of the same directory, which has `val col_idx = col_str.parse_i32()`):

    val at_text = action.slice(5, action.len())
    val at = at_text.parse_i32()

Not done: a reduction outside simple-os, and the same line on the
self-hosted binary. Log of the failing run:
simple-os `work/explorer-titlebar-20261224` at 7650ef54, library 28342e51.

Added the same day: the bound form was not the whole repair. `parse_i32`
gives an Option, and the bound form then failed with "type mismatch: cannot
convert enum Option::Some to int" at the comparison. So what is shown is only
that the chained form gets a misleading message (method not found) where the
bound form gets the true one. Whether the chained form would work with a
method that exists as written is not shown.
