# Stage 2 interpreter: extern `rt_allocation_owner_identity_v1` has no runtime binding

**Filed:** 2026-12-14 (lane sub4-s2-push-own, Fable final review)
**Status:** fix-implemented-verification-pending (2026-12-23: the required spec now stops on another fault, `selfhosted_interp_is_some_nil_receiver_in_hir_lowering_2026-12-23`)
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


## 2026-12-17 Wave 3 L3 verification (`thor` `linux_aarch64`)

- **Status:** `verification_pending`
- `SEED test test/01_unit/compiler/backend/interpreter_run_abi_owner_and_coverage_prevention_spec.spl --mode=interpreter`: 3/3 PASS.
- `SEED test test/01_unit/compiler/backend/interpreter_backend_frame_scope_push_spec.spl --mode=interpreter`: 5/5 PASS.
- `STAGE2` (`805680411c35`) `run` on a standalone `rt_allocation_owner_identity_v1()` probe returns `-1` (valid Session incarnation 1; no `unbound extern function` error).
- `STAGE2 run test/01_unit/compiler/backend/interpreter_backend_frame_scope_push_spec.spl` (484-module embedded compiler closure, required `all_required_routes`): timed out at 180s (`rc=124`, reached 12/484 HIR modules). `STAGE2 run test/01_unit/compiler/backend/interpreter_run_abi_owner_and_coverage_prevention_spec.spl` (204 modules) also timed out at 180s (`rc=124`). `test/02_integration/compiler/allocation_owner_identity_native_probe.spl` fails `assert` under `STAGE2 run` due to `Session=-1` domain and stubbed `rt_transient_array_scope_identity_v1=0` in `interpreter_run_abi.spl:2002`.
- Blocker: execute `interpreter_backend_frame_scope_push_spec.spl` within timeout on a rebuilt Stage-2/RC binary.
