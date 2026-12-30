# Native: an index past the end of a `[u8]` gives 0

**Status:** OPEN (P1, silent wrong value; the same on release and with or without the bounds check pass)
**Date:** 2026-12-24

```
var xs: [u8] = [1, 2, 3]
xs.pop()
print "{xs[2] as i64}"     # 0; every other element type stops here
```

Measured by review 108 (case c8). No bounds check is emitted for a byte read. `expr_dispatch.spl` says so on purpose: a typed `[u8]` read keeps "the
checked contract of `rt_bytes_u8_at` (including zero for an invalid index)", and `rt_bytes_u8_at` in `runtime_native.c` returns 0 past the end. The other
arrays stop, and decision 21 calls an index out of range a run-time error. The two contracts contradict each other; the byte one has to go, or
the language guide has to name it.

The same function counts a negative index from the end (`xs[-1]` is the last byte), while `[i64]` stops at "index is -1 but length is 3".

A repair has to keep the byte loops fast: `xs[i]` in `for i in 0..xs.len()` should not get a check per read. The pass for that is `bounds_check_elim`
itself, with its loop proofs. Review 108 saw that it leaves one check in each of three hot `[i64]` loops, on release as well; why the proof does not
hold there, and what the whole pipeline does, was not measured.
