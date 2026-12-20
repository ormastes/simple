# Field of an immutable receiver passed to a free `me` function: no diagnostic

- **Severity:** P3
- **Found:** 2026-12-15, Fable review of `work/free-me-copyback-20261215`
- **Component:** call-site checking for `me` receivers; sites in `src/compiler/99.loader/`
- **Status:** CLOSED (PR `#17681` merged `38cb91748345`; re-verified 2026-12-17 at `6770a3497d19566c11888b598e53f28f98192675` on `linux_aarch64`: `test/01_unit/compiler/hir/immutable_receiver_field_to_me_param_spec.spl` 6/6 pass, `test/01_unit/compiler/backend/interpreter_free_me_receiver_positional_hir_spec.spl` 3/3 pass)

## Sites

| Site | Caller | Receiver argument | Callee |
|---|---|---|---|
| `src/compiler/99.loader/loader/object_provider.spl:182` | `fn get_exported_code(self: ObjectProvider, ...)` | `self.obj_taker` | `me objtaker_take_object` |
| `src/compiler/99.loader/loader/object_provider.spl:203` | `fn instantiate_symbol(self: ObjectProvider, ...)` | `self.obj_taker` | `me objtaker_take_with_types` |
| `src/compiler/99.loader/loader/module_loader.spl:782` | `ModuleLoader` method | rvalue `moduleloader_ensure_obj_taker(self)` | `me objtaker_take_with_types` |

## Behaviour

Since free `me` functions are `is_mutable`, the receiver is a write-back place:

- self-hosted interpreter: the copy-back into `self.obj_taker` of an immutable receiver fails
  quietly (`copyout_finish` write-back is best-effort), so **scalar** field stores made by the
  callee are dropped; `Dict` index stores stay visible (shared storage).
- native: the receiver binds in place (no entry copy), so every store is kept.

Fable probe `p/recv.spl`: `stage2_freeme_1b42f6d` prints `a=5 b=5 hits=0 cached=true`; the
release control raised `struct field assignment through self is not written back`.

## Audit of the ObjTaker callees (2026-12-15)

`src/compiler/70.backend/linker/obj_taker.spl:278-492`: the only stores through `self` are
`self.instance_cache[...] = ...` (`:418`, `:447`) and `self.template_cache[...] = ...` (`:492`),
both Dict index stores. `objtaker_instantiate` passes `self.port` and
`self.compiler_ctx.handle` by value to the free fn
`compiler_instantiation_instantiate_template_v1`; there is no `me` call on a nested field.
So the three sites behave the same natively and interpreted today.

## Decision needed

Diagnose a field of an immutable receiver (and an rvalue) passed as a `me` receiver, or make
the callers `me` (ripples to four `val provider` callers in `native_linking.spl` /
`linker_wrapper_lib_support.spl`).

## Fix (2026-12-15, `work/selfhost-receiver-diag-20261215`)

fixed on work/selfhost-receiver-diag-20261215: HIR lowering raises E_IMMUTABLE_WRITE when a Field/Index chain rooted at the receiver of a plain fn method on a value struct is passed as argument 0 of a free me function (local or imported, free_me_function_symbols). Class receivers and rvalues (module_loader.spl:782) are not diagnosed. object_provider.spl instantiate_symbol (no callers) is now me; :182 was already me. Spec hir/immutable_receiver_field_to_me_param_spec red (2 of 4) -> green on the seed. Not covered: UFCS method-call form self.f.take(), bare self passed from a fn method (19 sites).

## Open decision (Fable) - superseded by the ruling below

open decision for Fable: the diagnostic conflicts with the seed follow-up specs test/01_unit/compiler/backend/seed_me_writeback_followups_spec.spl and test/01_unit/compiler/95.interp/interpreter/jit_me_writeback_followups_spec.spl, whose plain fn methods hop_free_inner (:88), add_and_hop (:107) and hop_deep (:120) pass self.inner / self.mid.inner to the free me fu_push and pin local-copy runtime results (:240, :256, :293). Probe through the self-hosted HIR lowering reports exactly 3 E_IMMUTABLE_WRITE for those shapes, so both files stop compiling under a Stage 2 binary; the seed has no twin diagnostic (seed_plain_fn_receiver_hop_propagates_to_caller says the frontend should ideally diagnose). mut parameters (hop_mut :93 fu_mut_bump(self.inner)) are left undiagnosed for the same reason. Imports through module_tldr_registration carry no is_mutable and are not diagnosed; the surface-import arm has no two-module spec.

## Ruling (Fable, 2026-12-15): option B, a warning

Fable ruling option B: a warning, not an error. The check now emits W_RECEIVER_COPY_WRITE ("writes stay in the method's local copy of self; declare the method me to publish") through HirLowering.warning (Recovered diagnostic), so the seed/JIT follow-up specs keep compiling and stay untouched. An element of a self array field (self.boxes[0]) is shared storage and is not warned (seed pins hop_index). Spec immutable_receiver_field_to_me_param_spec: 3/6 red against the error version (0/1 instead of 1/0 and a false positive on self.boxes[0]) -> 6/6 green. Value-copy semantics of plain fn receivers in the self-hosted engines: selfhost_plain_fn_receiver_not_value_copy_2026-12-15. Remaining gaps (mut params, self.f.take(), bare self, tldr imports): receiver_copy_write_warning_gaps_2026-12-15.
