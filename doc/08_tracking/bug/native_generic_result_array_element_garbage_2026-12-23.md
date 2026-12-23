# Native: an element of an array that a generic function returns is garbage

**Status:** CLOSED (2026-12-23, fixed)
**Date:** 2026-12-23

```
fn id<T>(x: T) -> T:
    x
val a: [u8] = [200, 1]
val b = id(a)
print "{b[0]} {b.len()}"      # seed 200 2, native 144115188075855880 1
val c: [u8] = id(a)
print "{c[0]}"                # 200, right
```

The same for `[i64]`, and for `val inner = at(n, 0)` with `n: [[u8]]` and `fn at<T>(xs: [T], i: i64) -> T`. rc.78 `native-build`, and the
lowering of this tree and of release 82861d236f7 for `at`. An annotated binding is the workaround.
