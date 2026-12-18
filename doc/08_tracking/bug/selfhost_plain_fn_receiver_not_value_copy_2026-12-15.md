# Self-hosted engines: plain `fn` receiver is not a value copy

- **Severity:** P2
- **Found:** 2026-12-15, Fable ruling on `immutable_receiver_field_passed_to_me_param_no_diagnostic_2026-12-15`
- **Component:** `src/compiler/70.backend/backend/interpreter_places.spl` (self store gate),
  `src/compiler/70.backend/backend/interpreter_control.spl` (`copyout_place_kind` best-effort self chains),
  native MIR receiver binding (`src/compiler/50.mir/_MirLowering/function_lowering.spl`)
- **Status:** fix-implemented-verification-pending (waiting_verify)

## 2026-12-16 Wave 3 (`rel100-closeout4-w3`, `440f06928e84`)

- Removed the artificial plain-`fn` `self` store rejection in `src/compiler/70.backend/backend/interpreter_places.spl` so plain `fn` receiver mutations stay local value copies via `store_binding`.
- Updated `test/01_unit/compiler/backend/interpreter_backend_walker_slice4_spec.spl` (`"int:1"`) and `test/01_unit/compiler/backend/interpreter_free_me_receiver_copyback_hir_spec.spl`.
- Verified `test/01_unit/compiler/backend/selfhost_plain_fn_receiver_reproducer_spec.spl` (1/1 PASS) and `test/01_unit/compiler/backend/selfhost_plain_fn_receiver_prevention_spec.spl` (2/2 PASS) on `rc-1.0.0-rc.71`. Pending Stage 2 rebuild to run the HIR walker/copyback/oracle specs natively.

## Target semantics (oracle)

A plain `fn` method's `self` is a value copy: anything done to it, or to a field of it
(directly, or through a `me`/`mut` callee), is visible inside the method and never
reaches the caller. Oracle: `test/01_unit/compiler/backend/seed_me_writeback_followups_spec.spl`
and its JIT twin `test/01_unit/compiler/95.interp/interpreter/jit_me_writeback_followups_spec.spl`
(`hop_free_inner`, `hop_deep`, `add_and_hop`, `hop_method`, `hop_free_self`, `hop_mut`, `hop_index`).

## Self-hosted behaviour

- Interpreter: a store through `self` in a non-`me` frame raises
  `struct field assignment through self is not written back`; the copy-back of a free `me`
  callee into `self.field` is best-effort.
- Native: the receiver is bound in place, so callee stores reach the caller.

The compiler now warns on the field-to-free-`me` shape (`W_RECEIVER_COPY_WRITE`), but the
runtime semantics still need to match the oracle. Verify by running the oracle specs under a
Stage 2 `SIMPLE_BIN`.


## 2026-12-17 Wave 3 L3 verification (`thor` `linux_aarch64`)

- **Status:** `verification_pending`
- `SEED test --mode=interpreter`:
  - `test/01_unit/compiler/backend/selfhost_plain_fn_receiver_reproducer_spec.spl`: 1/1 PASS.
  - `test/01_unit/compiler/backend/selfhost_plain_fn_receiver_prevention_spec.spl`: 2/2 PASS.
  - `test/01_unit/compiler/backend/interpreter_backend_walker_slice4_spec.spl`: 10/10 PASS.
  - `test/01_unit/compiler/backend/interpreter_free_me_receiver_copyback_hir_spec.spl`: 4/4 PASS.
  - `test/01_unit/compiler/backend/seed_me_writeback_followups_spec.spl`: 16/39 PASS, 23 FAILED (on Rust seed `f900ca27a82`).
  - `test/01_unit/compiler/95.interp/interpreter/jit_me_writeback_followups_spec.spl`: 0/1 ERROR (`unresolved-symbol` in `--mode=interpreter`).
- `STAGE2` (`805680411c35`) `native-build --entry-closure` of 12-case plain-`fn` receiver oracle probe: **12/12 PASS** (`hop_deep`, `hop_index`, `set_n`, `add`, `add_and_hop`, and `FuRep` container-replacement cases).
- `STAGE2 run` (HIR interpreter) on the same 12-case oracle probe: **5/12 cases diverge** from the oracle (`hop_index` n=0 vs 4, `add` items=0 vs 2, `add_and_hop` items=0/inner_items=0 vs 1/1, `rep.push_then_replace` len=2 vs 3, `rep.push_rhs` len=2 vs 3; plus `hop_free_inner` caller_items=0 vs 1).
- Blocker: fix Stage-2 HIR interpreter shared-container / `hop_index` plain-`fn` receiver isolation divergence and re-run Stage-2 HIR specs.
