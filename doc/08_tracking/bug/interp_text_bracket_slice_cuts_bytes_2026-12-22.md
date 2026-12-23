# The self-hosted interpreter cuts `text[a:b]` by byte and ignores negative bounds

**Status:** CLOSED (P2), fixed by `97b940e09cf`. An admitted Stage 2 with the fix (sha256 `e5941fe64de1`, source `52511d7e419`) prints the right values with `run`. Evidence: `doc/08_tracking/evidence/bugclose_v1_2026-12-23.md`.
**Date:** 2026-12-22

`s[a:b]` on text is code points and `s.slice(a, b)` is bytes (owner decision 2026-11-13). Both reach the
interpreter as a `slice` method call. `eval_builtin_method` never received `HirExpr.bracket_slice`, so it cut
the bracket form by byte. `s.slice(a)` had a second fault: it used the code point count as its byte end, so it
lost the tail of any non-ASCII text.

With `t = "héllo"`:

| Expression | rc.78 `run` | rc.78 `compile` and `native-build`, every seed lane |
|---|---|---|
| `t[1:3]` | `é` | `él` |
| `t[-3:-1]` | empty | `ll` |
| `t[2:]` | a broken byte and `ll` | `llo` |
| `t[-2:]` | `héll` | `lo` |
| `t.slice(3)` | `ll` | `llo` |

Fix: `interpreter_expr.spl` passes `bracket_slice` and `interpreter_control.spl` cuts by code point when it is
set. `test/01_unit/compiler/backend/interpreter_text_bracket_slice_spec.spl` went from 2 of 5 to 5 of 5. That
spec runs the interpreter source on the seed. The Stage 2 named above has the fix and prints `él`, `ll`, `llo`, `lo`, `llo`.
