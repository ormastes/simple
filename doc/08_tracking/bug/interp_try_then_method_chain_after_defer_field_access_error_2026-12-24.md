# Interpreter: `g(i)?.to_text().len()` in a function with a defer fails with "field access on non-struct value"

**Status:** FIXED (P2, 2026-12-27, wave4b-hir-interp)

A method chain on the value of `?` fails in the self-hosted interpreter when the function has a pending `defer`: "error: field access on non-struct value". Native code runs the program and gives 21 21 21 21. Same on release fdf4151aa8e and on 32b48e2fb5b (review 175), so it is not caused by the defer replay of `?`. Not checked: the same chain without a `defer`.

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
    val n = g(i)?.to_text().len()
    mark(2)
    Ok(n)
pub fn answer(k: i64) -> i64:
    T = 0
    val r = f(k)
    T
```

## Evidence

irprobe (seed runs the compiler source, clang links), answer(0..3): interpreter "error: field access on non-struct value", native 21 21 21 21, on fdf4151aa8e and 32b48e2fb5b.

Program kept: ~/.cache/c21f/values4-keep/rev175/p/method_chain_q.spl
