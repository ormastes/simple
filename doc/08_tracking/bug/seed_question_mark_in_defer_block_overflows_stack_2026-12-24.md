# A `?` that leaves a function from inside a `defer` block overflows the seed's stack

**Status:** OPEN (P2, Rust seed)

## Program

```
fn bad(i: i64) -> Result<i64, text>:
    if i == 1: return Err("e")
    Ok(i)
fn f(i: i64) -> Result<i64, text>:
    defer:
        val z = bad(i)?
    Ok(5)
fn main():
    print f(0).is_ok()
    print f(1).is_ok()
```

Seen (`simple run`, Rust seed): `thread 'main' has overflowed its stack`, SIGABRT, no output.

Not analysed. The likely cause is that the exit of `?` replays every registered defer, including the one that is running.

## Wanted

As the pure-Simple compiler does it since question_mark_err_return_skips_defer_pure_simple_2026-12-24: the rest of the deferred block is skipped, the defers registered before it run once, and the value of the new exit is returned (test/01_unit/compiler/mir/defer_question_mark_exit_spec.spl, `in_defer`).
