# JIT: a nil-checked optional is not narrowed

Status: fixed in the Rust HIR lowering. Product workarounds remain in place.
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

## Original diagnosis

The HIR lowering already says `if x != nil:` does not narrow `T?` to `T`, and
rejects ordering operators on such a value (the whole module is then demoted to
the interpreter). Method calls, indexing and argument passing are accepted and
silently read the box. The lowering should reject those too, or narrow. Until
then, bind the value with `if val` or `??` before using it.

## Fix and verification on 2026-12-13

The Rust HIR lowerer uses the live presence proof for a local sequence.
It emits `rt_unwrap_or_self` when a guarded array or text value is read by
a payload operation. This handles both boxed and bare-lifted values.
Option operations, nil comparisons and optional parameter slots keep the
original value. Reassignment and branch exit invalidate the proof.

On Linux x86-64 the direct Cranelift integration harness reproduced all
five initial regressions before the fix. The guarded length returned -1,
the typed argument returned 1, the index returned 3 and guarded text
comparison raised E1003. The bare-lifted lengths also failed. All eight
cases passed after the change, including slice and named argument reads,
optional uses mixed with payload reads and scope or assignment invalidation.
The direct JIT path does not invoke an interpreter or a seed executable.

See [the test guide](../../06_spec/03_system/compiler/guarded_sequence_jit_spec.md).
The original Windows executable was not rebuilt. Numeric optional ordering
and the listed product call sites are unchanged.
