# Native: a nested array literal keeps a wide element in a narrow slot

**Status:** OPEN (P2)
**Date:** 2026-12-23

```
fn nest(n: i64) -> i64:
    val xs: [[u8]] = [[n]]
    xs[0][0] as i64
```

An rc.78 `native-build` gives 300 for `n = 300`. A `u8` cannot hold that; the one-level literal `[n]` gives 44, and so
does the self-hosted interpreter for both since 2026-12-23. The cause was not looked for.
