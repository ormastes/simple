# The self-hosted interpreter cuts `text[a:b]` by byte and ignores negative bounds

**Status:** FIXED 2026-12-24. Verified with an admitted Stage 2 that contains the repair (source `cdc0412cf66`); see `doc/08_tracking/evidence/rel100_c21f_stage2_cdc0412_2026-12-24.md`.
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
spec runs the interpreter source on the seed; no self-hosted binary has been built with the fix.
