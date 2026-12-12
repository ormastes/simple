# JIT: a nil-checked optional is not narrowed

Status: open (compiler). Product call sites listed below are worked around.
Found: 2026-12-12, seed `simple-local-20261205-lazyjit-beta.exe`, Windows.

Under `SIMPLE_EXECUTION_MODE=jit`, after `x == nil` / `x != nil` /
`x.is_some()`, the name `x` still reads as the optional, not the value. The
interpreter is correct.

| Producer of `x` | Use after the check | JIT result |
|---|---|---|
| `Some(bytes)` | `x.len()` | `-1` |
| `Some(bytes)` | `take(x)` where `take` reads `len()` | `1` |
| `Some(text)` | `x == "abc"` | `false` |
| `Some(text)` | `x + "!"` | `<enum@...>!` |
| bare `[u8]` / `text` | `x.len()` | `nil` |

`x ?? []`, `x.unwrap()` and `if val y = x:` give the value.

## Call sites worked around

- `std.nogc_sync_mut.archive.zip.zip_extract_text` (commit 9a93daf69cf)
- `std.{nogc_sync_mut,nogc_async_mut,gc_async_mut}.http.auth.basic.http_basic_parse`
  returned nil for valid credentials.
- `app.office.odf_ooxml` DOCX import wrote no media file.
- `app.ui.web.wm_bridge` text input never stored the typed value; the same
  module failed to compile (`_parse_window_id` compared an `i64?`).

## Root fix

The HIR lowering already says `if x != nil:` does not narrow `T?` to `T`, and
rejects ordering operators on such a value (the whole module is then demoted to
the interpreter). Method calls, indexing and argument passing are accepted and
silently read the box. The lowering should reject those too, or narrow. Until
then, bind the value with `if val` or `??` before using it.
