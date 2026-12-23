# Native: a returned closure reads its text, float or struct parameter wrongly

**Status:** VERIFICATION PENDING (P1, silent wrong value; repaired in source, no Phase 3 binary measured)
**Date:** 2026-12-24

```
fn r(v: text) -> fn(text) -> text: \x: x + v
print r("q")("t")     # tq; native code printed 216705106899729q
```

With `-> fn(f64) -> f64: \x: x + 1.5` native code gave 2.0 for 2.0, and with a struct parameter `\p: p.c` read the first field. The same on release
00494a06746. After an explicit `return \x: ...` it was right: only the tail of a function did not hand on the declared type. The same fault with a name first:
`val g = \x: x + v` and then `g` in the tail, after `return`, as an argument, in a field or in a typed binding.

**Repair:** a function declared `-> fn(..) -> R` gives that type to its tail, as `return` does. A lambda without parameter types that was bound to a name is
lifted again with the types of the slot it fills; it keeps the captured values of the place where it was bound.
Spec: `test/01_unit/compiler/mir/closure_returned_param_native_spec.spl`.

**Still open:** a `var` that holds the lambda, or a second name for one, stops the build ("indirect callable lacks a proven function signature"). `var f = \x: x + 1`, then `f = dbl`, then `f(5)` silently calls the first function (6, wanted 10); release does the same. A captured `f64` stops the build ("cannot materialize lambda for
its declared function slot").
