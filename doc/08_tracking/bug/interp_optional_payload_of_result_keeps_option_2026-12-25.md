# Interpreter: `Ok(p)` with a `p: T?` keeps the option as payload

**Status:** open
**Severity:** P2
**Found:** 2026-12-25

An absent `p` does not stop, native does (decision 34): `Ok(p).is_ok()` is true. `match r.unwrap()` on an enum payload ends with "no match arm matched". A present scalar or text reads right. `simple check` refuses `Ok(p)` unless `p` was tested before.

```simple
fn f(p: i64?) -> Result<i64, text>: Ok(p)
fn main(): print "{f(None).is_ok()}"
```

```text
interpreter: true
native: stops with "unwrap called on None"
expected: stops
```

Measured 2026-12-25 on 27df63463d5.
