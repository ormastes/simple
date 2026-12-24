# Native: an unannotated literal of mixed kinds reads every element as the kind of the first one

**Status:** OPEN (P1, silent wrong value)
**Date:** 2026-12-24

```
val d = [1, "x", true]
print "{d[0]} {d[1]} {d[2]}"     # 1 x true; native code printed 1 194258639671969 1
```

The same on release b916df4db01. With `val d: list = ...` it is right since the repair of `native_declared_list_local_takes_first_element_kind_2026-12-24`.
Whether such a literal is a `list` or a type error is a language question; native code answers neither and prints an address. Not repaired.
