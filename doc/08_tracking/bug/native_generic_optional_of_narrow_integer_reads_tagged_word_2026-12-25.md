# Native: `mk(200u8).unwrap()` with `fn mk<T>(x: T) -> T?` reads 1600

**Status:** open
**Severity:** P1
**Found:** 2026-12-25

The option made in the generic body holds the tagged word. An i64 is decoded by `unwrap` and as a list element, a u8 is not: 1600 is 200 * 8. A declared place `val x: u8? = mk(200u8)`, an argument and `a ?? 1u8` are right.

```simple
fn mk<T>(x: T) -> T?: Some(x)
fn main(): print "{mk(200u8).unwrap()}"
```

```text
native: 1600
interpreter: 200
expected: 200
```

Measured 2026-12-25 on 27df63463d5 plus the repair of native_optional_payload_of_result_reads_address_2026-12-25, which leaves it out.
