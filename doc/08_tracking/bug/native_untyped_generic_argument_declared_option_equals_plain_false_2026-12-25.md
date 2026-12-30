# Native: `same(m, 3)` with a declared `m: i64?` of 3 is false

**Status:** verification_pending
**Severity:** P1
**Found:** 2026-12-25

`fn same<T>(a: T, b: T) -> bool: a == b`: `same(m, 3)` and `same(3, m)` are false natively, true in the interpreter; `same(m, q)` with two options is true in both.

```simple
fn same<T>(a: T, b: T) -> bool: a == b
fn main():
    val m: i64? = 3
    print "{same(m, 3)}"
```

```text
interpreter: true
native: false
```

Measured 2026-12-25 on 36dbf25f7f3, on 7d716533f47 and on their merge. An accessor binding (`val m = xs.get(1)`) is right.
