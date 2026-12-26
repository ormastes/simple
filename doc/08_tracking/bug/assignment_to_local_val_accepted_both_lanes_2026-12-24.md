# Assignment to a local `val` is accepted and takes effect, in the interpreter and natively

**Status:** FIXED (P3, 2026-12-26)

`val x = 5` followed by `x = 6 + i` or `x += i` inside a function compiles without a diagnostic and the new value is read afterwards: answer(0..3) gives 6 7 8 9 and 5 6 7 8 in both lanes. The existing row hir_interpreter_accepts_assignment_to_toplevel_val_2026-12-23 covers a top-level `val` in the interpreter only; this is a local one and both lanes. The file named is a guess at the place.

## Program

```
fn f(i: i64) -> i64:
    val x = 5
    x = 6 + i
    x
pub fn answer(k: i64) -> i64:
    f(k)
```

## Evidence

irprobe.sh on release d9a6bd48b11, n = 4. Programs and output kept: ~/.cache/c21f/values4-keep/ifval/p2/ and ~/.cache/c21f/values4-keep/ifval/out-p2-rel.txt.
