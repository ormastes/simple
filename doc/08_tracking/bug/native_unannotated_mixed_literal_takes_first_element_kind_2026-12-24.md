# Native: an unannotated literal of mixed kinds reads every element as the kind of the first one

**Status:** OPEN (the wrong value is repaired in source, no Phase 3 binary measured; the compile error of decision 37 is still to come)
**Date:** 2026-12-24

```
val d = [1, "x", true]
print "{d[0]} {d[1]} {d[2]}"     # 1 x true; native code printed 1 194258639671969 1
```

The same on release b916df4db01.

**Decision 37 (2026-12-24):** such a literal becomes a compile error that names both kinds and asks for `val d: list = ...`. First step, done here: native code treats
it as a `list`, as the interpreter does, and counts it as `W-ARRAY-MIXED-LITERAL`. Not mixed: `nil` beside a value, an integer beside a float, two integer widths, two
different records. A literal in a slot declared `list` is not counted, also inside a dictionary, tuple, array, optional or result type, behind `??`, in a module value, and beside `==` with a `list`.
Specs: `test/01_unit/compiler/50.mir/mir_verify/mixed_array_literal_advisory_spec.spl`, `test/01_unit/compiler/mir/list_declared_native_spec.spl`.

**Still open:** the error, after one Phase 3 build has shown the count. `[5, (1, "a")]` is counted, but the tuple still prints an address: a tuple is read by its type.
A `list` taken out of an optional, a result or an enum payload (`if val e = d`, `case Ok(e)`) prints `<value:0x1>` for `e[0]` when the element is the integer 1. The literal is right
there; the read is not. The same on release.
