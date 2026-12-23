# Native: a field of an object of unknown type reads slot 0

**Status:** OPEN (P1)
**Date:** 2026-12-23

```
class Box:
    n: i64
    s: text
fn second(d: list) -> text:
    "{d[0].s}"
print second([Box(n: 7, s: "x")])      # native: 7, interpreter: x
```

The class of `d[0]` is not known when the code is lowered. Field access falls back to index 0 without a message, so every field but
the first is silently wrong. `val b: Box = d[0]` followed by `b.s` is right.

Wanted: a compile error that names the field and asks for a declared type. A wrong slot is never acceptable.

Measured again on 2026-12-24 on the merge of `work/rel100-list-any-land-c21f` with release 2f27e95dcbb: the same.
