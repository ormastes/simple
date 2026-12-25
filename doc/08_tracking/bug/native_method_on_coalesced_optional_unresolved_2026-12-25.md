# Native: `(q ?? 0).abs()` with a parameter `q: i64?` is refused

**Status:** open
**Severity:** P2
**Found:** 2026-12-25

"unresolved method call: abs route=runtime-fallback"; the interpreter gives the value. `val w = q ?? 0`, then `w.abs()` works.

```simple
fn f(q: i64?) -> i64: (q ?? 0).abs()
fn main():
    print "{f(-3)}"
```

```text
interpreter: 3
native: unresolved method call: abs
```

Measured 2026-12-25 on 36dbf25f7f3, on 7d716533f47 and on their merge.
