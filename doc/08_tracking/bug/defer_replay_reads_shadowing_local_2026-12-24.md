# A replayed `defer` reads a shadowing local of the inner block

**Status:** VERIFICATION PENDING, repaired in source (P1, silent wrong value: a wipe or a close can hit the wrong object)

## Program

```
var LOG = ""
fn note(s: text) -> i64:
    LOG = LOG + s
    1
fn shadow(i: i64) -> i64:
    val x = "o"
    defer note(x)
    if i == 1:
        val x = "i"
        return 1
    2
```

After `shadow(1)` and `shadow(2)`, LOG is `io` in the pure-Simple interpreter and natively, `oo` in the Rust seed. Wanted: `oo`.

## Cause

The bridge (convert_nodes.spl, `defer_replay_stmts`) puts a copy of the deferred statements before each exit. Names are resolved there, so an inner `val x` is taken. An explicit `return` was wrong before; the exit of `?` replays the same way since question_mark_err_return_skips_defer_pure_simple_2026-12-24 and has the same limit.

## Repair

`defer_rename_shadows` (src/compiler/10.frontend/core/defer_shadow.spl) runs on the raw arena before the body of a function is converted. From a top-level `defer` on, every later binding of a name that the deferred statement reads (declaration, loop variable, `if val`, pattern, lambda parameter, comprehension variable, tuple part) gets a private spelling, together with its uses. The copy of the deferred statement keeps the plain name. A function without `defer` is not touched.

The pure-Simple compiler now also keeps a later `val` in the SAME block apart (`val x = "o"`, `defer note(x)`, `val x = "i"`): the deferred statement reads `o`. The Rust seed reads `i` there. An assignment to a `var` is no new binding; the deferred statement reads the new value, as before.

Limit: a compiler message that names such a renamed local shows the private spelling.

Spec: test/01_unit/compiler/mir/defer_question_mark_exit_spec.spl, "a deferred statement" (interpreter and native), fixture test/fixtures/compiler/defer_question_mark/shadows.spl.
