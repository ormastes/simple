# Native: `enumerate()` on a `list` is refused by lowering

**Status:** OPEN (P2)
**Date:** 2026-12-24

```
fn en(d: list) -> i64:
    var s = 0
    for (i, e) in d.enumerate():
        s += e + i
    s
print en([1, 2, 3])      # interpreter: 9
```

Lowering ends with "unsupported in stage2: array.enumerate() on an array whose element type ...". It is a loud compile error, never a
wrong value. Measured on `work/rel100-list-any-land-c21f`; not run on release.
