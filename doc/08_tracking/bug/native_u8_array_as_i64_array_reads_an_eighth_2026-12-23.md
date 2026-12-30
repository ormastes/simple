# Native: a `[u8]` accepted as `[i64]` is read as tagged words

**Status:** OPEN (P1), waits for decision 20
**Date:** 2026-12-23

```
fn head(d: [i64]) -> i64:
    d[0]
val u: [u8] = [200, 100, 8]
print "{head(u)}"          # rc.78 native-build: 25
```

The compiler accepts the `[u8]` without a message. The same happens for a struct field declared `[i64]` and for a function
that returns a `[u8]` as `[i64]`. `val w: [i64] = u` reads right. A `[u8]` holds raw bytes and an `[i64]` holds tagged words,
so every multiple of eight is divided by eight. The seed and rc.78 `run` were not compared for the field and the return.

A run-time check on every `[i64]` read would slow all hot loops. The choice is a conversion or a compile error.

A text search of `src/compiler` found no such call, typed `let` or return. Struct field initialisers were not searched.
