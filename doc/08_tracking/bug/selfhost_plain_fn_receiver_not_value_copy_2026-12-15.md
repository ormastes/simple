# Self-hosted engines: plain `fn` receiver is not a value copy

- **Severity:** P2
- **Found:** 2026-12-15, Fable ruling on `immutable_receiver_field_passed_to_me_param_no_diagnostic_2026-12-15`
- **Component:** `src/compiler/70.backend/backend/interpreter_places.spl` (self store gate),
  `src/compiler/70.backend/backend/interpreter_control.spl` (`copyout_place_kind` best-effort self chains),
  native MIR receiver binding (`src/compiler/50.mir/_MirLowering/function_lowering.spl`)
- **Status:** open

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
