# Native: `xs.map(f).first()` is refused as an unresolved method

**Status:** OPEN (P2)
**Date:** 2026-12-24

```
fn c() -> i64:
    val ys: [i64] = [4, 5]
    ys.map(\x: x - 1).first() ?? 5      # interpreter: 3
```

Lowering ends with "unresolved method call: first route=runtime-fallback key=::first". It is a loud compile error, never a wrong value.
The same with `d.map(..)` on a `list`. Measured on release 2f27e95dcbb and on the merge of `work/rel100-list-any-land-c21f` with it.

The result of `map` as a receiver carries no array type when `first` is looked up.
