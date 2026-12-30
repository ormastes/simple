# Native: `[l, [2, 3]]` with `l: [i64]?` gives elements of length 0

**Status:** fixed
**Severity:** P1
**Found:** 2026-12-25

`if val v = c[1]: v.len()` gives 0, for `c[0]` too. No message, a wrong value. The interpreter is right.

```simple
fn j(l: [i64]?) -> i64:
    val c = [l, [2, 3]]
    if val v = c[1]: return v.len()
    return -1
fn main(): print "{j(Some([1]))}"
```

```text
native: 0
interpreter: 2
```

Measured 2026-12-25 on cc59b10c83a; in the review of 36dbf25f7f3 (review197-tip.md) the same on 0a26fa6a5e4.
