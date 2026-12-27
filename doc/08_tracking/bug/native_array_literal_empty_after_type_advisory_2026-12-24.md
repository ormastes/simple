# Native: an array literal becomes empty when an element raises a type advisory

Status: CLOSED (2026-12-27)
**Date:** 2026-12-24

```
fn c(d: list) -> text:
    val xs: [i64] = [d.first()!, d[1]]
    "{xs[0]} {xs[1]}"
print c([200, 8, 48])      # native: stops at the bounds check of xs[0], interpreter: 200 8
```

`[d.first(), d[1]]` does the same. Lowering reports no fatal error. In the LLVM text the array is the constant 0: a null handle of
length 0. Its `len()` is then 0 as well, without a message (read from the guard, not run). `[d[0], 2]` into `[i64]`, and `[xs.first(), xs[1]]` with
`xs: [i64]`, are right.

`H(items: [1, 33])` with `struct H: items: list` also gives a list of length 0 without a message, and `h.items[1]` stops at the bounds
check. Probably the same cause; not checked.

Measured on release 2f27e95dcbb and on the merge of `work/rel100-list-any-land-c21f` with it: the same.

Likely cause, read and not proven by a change: `lower_array_lit` (method_calls_literals.spl) returns `emit_const_int(0)` when
`self.errors.len()` grew while an element was lowered. Lowering the type `Any` adds the warning `E-MIR-TYPE-Any`, which is not fatal,
to that list. Eight more places in 50.mir compare the length in the same way.

Repair: compare the number of fatal errors, or keep advisories in the list of their own that mir_lowering_types.spl already has.
