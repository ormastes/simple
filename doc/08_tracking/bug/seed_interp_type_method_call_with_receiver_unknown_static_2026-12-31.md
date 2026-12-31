# Seed interpreter: `C.m(c, x)` stops with "unknown static method"

**Status:** open. **Found:** 2026-12-31, tests for the defaults of lambdas.

```simple
class C:
    k: i64
    fn m(x: i64) -> i64: self.k + x
fn main():
    val c = C(k: 1)
    print C.m(c, 2)
```

The JIT and the default mode print 3. The interpreter stops:
`unknown static method m on class C`. Defaults and named arguments after the
receiver work in the JIT since #22711. The modes must agree. Write `c.m(2)`.
