# Async specs call the removed `Poll.unwrap()` method (SPL-PAT-001), 2026-12-08

**Status:** FIXED (callers migrated to `poll_unwrap`)

## Symptom

```
SIMPLE_TIMEOUT_SECONDS=900 src/compiler_rust/target/bootstrap/simple run test/01_unit/lib/async/async_primitives_spec.spl
error: semantic: error[SPL-PAT-001]: Option method 'unwrap' requires an optional receiver, found `Poll`
SPEC FILE VERDICT: ... outcome=ERROR declared>=34 executed=0
```

`test/01_unit/lib/async/async_basics_spec.spl` failed the same way
(`outcome=ERROR declared>=25 executed=0`).

## Root cause

The specs were stale. The library deliberately has no `Poll.unwrap()`:
`src/lib/nogc_async_mut/async/poll.spl` (the `impl Poll<T>` block notes)
names `poll_unwrap(p)` as the supported way to get the payload. The method stays
absent while the closure-scale `.unwrap()` rebinding bugs remain open
(`poll_unwrap_second_bind_site_lower_and_check_impl_2026-08-25.md`,
`unwrap_still_rebinds_to_poll_unwrap_at_closure_scale_2026-09-13.md`). The
compiler is right to reject the call. The diagnostic says "Option method", which
is misleading, but it names the real receiver type.

## Fix

Callers now use `poll_unwrap(...)`, imported from `std.nogc_async_mut.async_core`:

- `test/01_unit/lib/async/async_primitives_spec.spl` (3 sites: the guard_future
  and timeout_with_deadline value checks)
- `test/01_unit/lib/async/async_basics_spec.spl` (8 sites: Poll enum,
  from_value, map, then, gather, race)
- `src/lib/nogc_async_mut/async/promise.spl:20`: the docstring example
  `future.poll().unwrap()`

No assertion was changed. Only the way the payload is extracted changed.

## Specs

- Reproducing: `test/01_unit/lib/async/async_primitives_spec.spl`. Result:
  OK, 34/34 passed.
- Generalization (the same pattern elsewhere in the async family):
  `test/01_unit/lib/async/async_basics_spec.spl`. Result: OK, 25/25 passed.
- Control: `test/01_unit/lib/std/async_spec.spl` declares its own local `Poll`
  with an `unwrap` method, so it is not affected. Result: OK, 48/48 passed.

A grep of `src/lib/nogc_async_mut` found no other `.unwrap()` call on a
`std.async.poll.Poll` value. The other `.unwrap()` hits there are on
Option/Result values.

## Unblock condition for re-adding `Poll.unwrap()`

Close the closure-scale `.unwrap()` rebinding bugs named above. Until then,
`poll_unwrap` is the API.
