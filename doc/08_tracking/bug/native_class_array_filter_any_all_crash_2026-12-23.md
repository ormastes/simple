# Native: `filter`, `any` and `all` on an array of class objects crash when the lambda reads a field

**Status:** CLOSED (2026-12-23, fixed)
**Date:** 2026-12-23

```
class Box:
    n: i64
val bs: [Box] = [Box(n: 4), Box(n: 5)]
print "{bs.map(\b: b.n)}"                 # [4, 5], right
print "{bs.filter(\b: b.n > 4).len()}"    # SIGSEGV, seed 1
print "{bs.any(\b: b.n == 5)}"            # SIGSEGV, seed true
```

rc.78 `native-build`, and the lowering of this tree and of release 82861d236f7. Place to look: in `method_calls_literals.spl` `map` gives
the untyped lambda parameter the element record; the loops of `filter`, `any` and `all` decode the element as a number. That is read from
the source, not proven. A `[struct]` and a lambda with a typed parameter were not measured.
