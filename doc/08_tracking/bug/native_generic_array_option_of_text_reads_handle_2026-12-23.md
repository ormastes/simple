# Native: `d.first() ?? other` on `[T]` gives a raw handle for text and f64

**Status:** OPEN (P1)
**Date:** 2026-12-23

```
fn first_or<T>(d: [T], other: T) -> T:
    d.first() ?? other
print "{first_or(["ab", "cd"], "z")}"     # native: a number such as 193740606155953
```

`first`, `last` and `get` build an Option in the one erased body. The element was decoded as an integer there; it now keeps its tagged
word, which makes u8, u64 and i64 right (200 was 25). For text and f64 the unwrapped payload still prints as a raw handle.
Measured with this tree's lowering and the C runtime; the seed gives the values. `d[i]` on `[T]` is right for every type.
