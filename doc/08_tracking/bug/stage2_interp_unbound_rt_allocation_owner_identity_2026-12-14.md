# Stage 2 interpreter: extern `rt_allocation_owner_identity_v1` has no runtime binding

**Filed:** 2026-12-14 (lane sub4-s2-push-own, Fable final review)
**Status:** open, fix in flight on `work/sub4-s2-me-topup-20261213` (`42e84544b46`)
**Area:** self-hosted backend interpreter extern binding table

`test/01_unit/compiler/backend/interpreter_backend_frame_scope_push_spec.spl`
runs the embedded frontend (`parse_full_frontend` → `HirLowering` →
`InterpreterBackendImpl`) inside the program. On the seed it passes 5/5. Under
Stage 2 `run` it aborts:

```
Runtime error in .../interpreter_backend_frame_scope_push_spec.spl: Interpret error ...:
unbound extern function: rt_allocation_owner_identity_v1 (no runtime binding)
```

Measured on Stage 2 b10f9a6b (built from 322186932cd): rc=1 after 366.7 s,
5.8 GB peak, under `systemd-run --user --scope -p MemoryMax=10G`. Stage 2
648069e fails the same spec earlier, at `struct field assignment through self
is not written back`.

Until the binding lands, that spec is seed-only. The push-alias bug rows cite
the `*_direct_spec` twins as prevention.
