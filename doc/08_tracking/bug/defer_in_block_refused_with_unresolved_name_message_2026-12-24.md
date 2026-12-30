# `defer` in a loop body, an `if` block or a lambda body is refused with "unresolved name: __defer_unsupported_placement__ at :0:0"

**Status:** FIXED (P3, 2026-12-26)

A `defer` that is not at the top level of a function body is refused in both lanes, which is intended, but the message is the name of an internal marker with no file and no line: "hir: unresolved name: __defer_unsupported_placement__ at :0:0". It should say that `defer` is allowed only at the top level of a function body, with the place of the `defer`. Same on release fdf4151aa8e and on 32b48e2fb5b.

## Program

```
var T = 0
fn mark(d: i64):
    T = T * 10 + d
fn g(i: i64) -> Result<i64, text>:
    if i % 2 == 1: return Err("q")
    Ok(i)
fn f(i: i64) -> Result<i64, text>:
    defer:
        mark(1)
    for j in 0..2:
        defer:
            mark(2)
        val k = g(i * j)?
    Ok(0)
```

## Evidence

irprobe, both lanes, both trees: "hir: unresolved name: __defer_unsupported_placement__ at :0:0" for a defer in a `for` body, in an `if` block (also one that is not taken) and in a lambda body.

Programs kept: ~/.cache/c21f/values4-keep/rev175/p/loop_defer_inside.spl, nested_block_defer.spl, lambda_own_defer.spl, q/defer_in_if_not_taken.spl
