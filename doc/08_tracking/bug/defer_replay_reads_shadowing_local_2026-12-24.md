# A replayed `defer` reads a shadowing local of the inner block

**Status:** OPEN (P1, silent wrong value: a wipe or a close can hit the wrong object)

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
