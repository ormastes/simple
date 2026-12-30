# Native: `Ok(p)`, `Err(p)`, `Some(p)` with a `p: T?` read an address

**Status:** verification_pending
**Severity:** P1
**Found:** 2026-12-25

The payload slot is a plain `T`, but the option object was stored: `unwrap()` gave an address for i64, an empty text, a number near 0 for f64. The same for `Ok(xs.last())`. An absent `p` passed to a plain scalar parameter arrived as 3, and `-mk(4)` or `[mk(4), 1]` with `fn mk<T>(x: T) -> T?` read an address.

```simple
fn ok(p: i64?) -> Result<i64, text>: Ok(p)
fn main(): print "{ok(Some(3)).unwrap()}"
```

```text
native before: an address
interpreter and native now: 3
```

Repaired in the slot hook int_slot_value_v1 (opened_wrapper_v1) and in both argument paths (rt_unwrap_or_trap). Spec test/01_unit/compiler/mir/option_payload_places_native_spec.spl: 18 of 18; the first 16 examples gave 2 of 16 on 27df63463d5.
