# Seed types a `x.?` call argument as the optional's class, so overload selection rejects the bool parameter

**Severity:** P2 (every seed native-build with >= 3 uncached modules fails in codegen; worked around in source)
**Status:** closed 2026-12-16 (seed interpreter overload selection re-scores `.?` arguments as presence; source workaround kept)
**Found by:** seed MC/DC probe-closure lane, 2026-12-16

## Observed

Seed `721b345807b9517d`/`1b350d83ff4babb4` (release/1.0.0 d761b50 / bd08580),
`native-build` of the 14-unit MC/DC site-J closure, worker stderr:

```
error: semantic: src/compiler/80.driver/driver_aot_native_output.spl:908:9: ambiguous call to
  `_driver_codegen_pool_lane_reason_v1`: argument of class `BackendSessionOwnedLeaseV2` selects none of the overloads
error: semantic: src/compiler/80.driver/driver_aot_native_output.spl:3283:17: ambiguous call to
  `_driver_codegen_pool_prefetch_v1`: argument of class `BackendSessionOwnedLeaseV2` selects none of the overloads
```

Both calls pass `backend_session.?` (a `bool`) to a `bool` parameter. The
path runs only when `uncached_names.len() >= 3`, so one-module builds never
reached it.

## Workaround (in source)

`driver_aot_native_output.spl` binds `val backend_session_present: bool =
backend_session.?` once and passes the local at all four call sites. With it
the same build links and the binary prints `DONE`.

## Fix needed

Type the `.?` presence operator as `bool` when it is a call argument in the
seed's overload resolution, then the local can be inlined again.
