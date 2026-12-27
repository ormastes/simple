# Native: `[f, [1]]` with an unannotated float list `f` reads the 1 near 0

**Status:** verification_pending (W10-F fixed in `float_list_literal_v1.spl`, 2026-12-27; awaiting rebuilt Stage-4 RC native proof)
**Severity:** P1
**Found:** 2026-12-25

HIR knows no type for `val f = [0.5]` at the later literal `[f, [1]]`, so the 1 stays an integer: near 0 natively, 1 in the interpreter. With a parameter or a declared `f: [f64]` it is 1.0.

```simple
fn main():
    val f = [0.5]
    val g = [f, [1]]
    print "{g[1][0]}"
```

```text
native: 0.000...
interpreter: 1
expected: 1.0
```

Measured 2026-12-25 beside the repair of native_integer_beside_plain_float_in_list_reads_near_zero_2026-12-24.
