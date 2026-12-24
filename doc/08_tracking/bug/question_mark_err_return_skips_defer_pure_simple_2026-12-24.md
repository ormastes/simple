# An Err leaving by ? does not run defer, in the interpreter and in native code of the pure-Simple compiler

**Status:** OPEN (P1)

A `defer` block runs on an explicit `return` and on the tail expression, but not when an Err propagates through the function by `?`. Both lanes of the pure-Simple compiler agree on the wrong answer, so no parity check sees it. The Rust seed had the same fault and was repaired (seed_defer_skipped_on_question_mark_2026-11-30, closed); the pure-Simple lowering was not.

## Program

```
var DEFERS = 0
fn g(i: i64) -> Result<i64, text>:
    if i % 2 == 1: return Err("q")
    Ok(i)
fn f(i: i64) -> Result<i64, text>:
    defer:
        DEFERS = DEFERS + 1
    val k = g(i)?
    Ok(k)
fn h(i: i64) -> i64:
    defer:
        DEFERS = DEFERS + 10
    if i % 2 == 1: return 0
    1
pub fn answer(k: i64) -> i64:
    DEFERS = 0
    if k == 0:
        val a = f(0)
        return DEFERS
    if k == 1:
        val a = f(1)
        return DEFERS
    if k == 2:
        val a = h(0)
        return DEFERS
    val a = h(1)
    DEFERS
```

## Evidence

Release 29442c71070, irprobe (HIR interpreter and LLVM native, seed runs the compiler source): answer(0..3) = 1 0 10 10 on both lanes. k=1 is f(1), where g(1)? propagates Err: 0 defers for 1. k=3 is an explicit `return` in h: the defer runs (10).

Also seen with a record local in review 167 (program defer_question_mark): the count is one short after each propagated Err.
