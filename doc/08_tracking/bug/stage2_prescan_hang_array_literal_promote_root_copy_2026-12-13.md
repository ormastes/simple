# Stage 2 struct-receiver probe hangs in `mir_setup:struct_prescan` (promote root copied by #16705)

Status: fix-implemented-verification-pending (option 3, source rewrite; see Fix).
Introduced by seed PR #16705, `36070c45cdf` ("Preserve stored array values
across Cranelift source and destination writes"). Regression of the class fixed
in `stage2_segv_array_literal_snapshot_transient_promote_2026-12-05.md`.

## Symptom

On a Stage 2 built at `b62a815577d` (release/1.0.0), the bootstrap struct-receiver
sanity probe (`scripts/check/check-bootstrap-stage2-struct-receiver.shs`,
native-build of `src/compiler/bootstrap_admission/bootstrap_struct_receiver_guard.spl`,
`--threads 1 --entry-closure`) never finishes. It stalls at `phase=mir
current=mir_setup:struct_prescan` at 100% CPU. The pipeline run was killed after
72 minutes. Some runs instead spend 80-165 s in `phase3:hir:file` and then stall.

Repro rate on aarch64, with the same args and a 90-400 s timeout: `b62a815577d`
Stage 2 hung in 4 of 5 runs. `bd878b80de0` Stage 2 passed 6 of 6, in 16-22 s.

## Root cause

A gdb interrupt of the hung process shows a single thread looping in
`custom_primitive_underlying_type_tag_by_symbol`
(`src/compiler/10.frontend/core/types.spl:1253`). The caller chain is
`mir_method_receiver_is_handle_word_v1` <- `prescan_one_function_v1` <-
`prescan_module_struct_names`. Its loop counter was about 568M.
`rt_array_len(custom_primitive_symbol_ids)` returned -1, and the global's block
held path text (`src/app/gc_async_mut/visibil...`). The module-global array is a
dangling handle, and the scan walks a garbage length.

The disassembly of the loop is identical in both binaries, and `types.spl` is
unchanged in the range. The difference is in `type_pools_promote_hir_owners`
(`types.spl:1911`), which promotes each pool as
`_type_pool_promote_root_i64([custom_primitive_symbol_ids])`:

- `bd878b80de0`: `ldr x19,[global]; rt_array_new; rt_array_push_i64_raw(w, x19); rt_transient_heap_promote(w)`.
  The wrapper aliases the real pool.
- `b62a815577d`: `ldr x0,[global]; rt_array_copy; rt_array_new; push(copy); rt_transient_heap_promote(w)`.
  Only a fresh copy is promoted. It also leaks, because `rt_array_free(root)`
  frees just the wrapper.

A gdb-python trace confirms the effect at runtime. On `bd878` the promote of the
global's handle fires after each SPAB-cache `flat_type_pools_restore` write, and
the header stays `0x2000000002` through `PRESCAN`. On `b62` the promote never
receives the global's handle; at the next `rt_transient_array_scope_end` the
block is reclaimed (header becomes a free-list word, then reused memory).

`36070c45cdf` added `snapshot_stored_array` to every array-typed place element
of an array literal and to dict-literal values (`lowering_expr_collection.rs`).
That contradicts the single-mention-alias rule from the 2026-12-05 fix, which the
self-hosted compiler's promote-root idiom (`helper([place])`) depends on.

## Blast radius

Measured as `rt_array_copy` calls inside the 126 `*promote*` functions of each
Stage 2 binary: `bd878`: 1 (pre-existing, cranelift phi). `b62`: 161, in:

| function | copies |
|---|---|
| `MirLowering.promote_transient_owner` (`[self.<array field>]`) | 78 |
| `decl_pools_promote_transient_owners` | 37 |
| `type_pools_promote_hir_owners` | 23 |
| `parser_pending_pools_promote_transient_owners` | 7 |
| `parser_decls_pools_promote_transient_owners` | 7 |
| `unit_constraint_promote_transient_owner` | 6 |
| `unit_constraint_promote_conflict_queue_transient_owner` | 2 |

Every one of these roots dangles after its scope ends. Field roots are included,
so a seed exemption for `HirExprKind::Global` alone is not enough. The other
stores from the same commit also now copy throughout the seed-built compiler:
`Some(arr)` payloads, dict values, struct constructor arguments and `push`.

## Options (owner decision)

1. **Narrow seed revert.** Drop the array-literal and dict-literal
   `snapshot_stored_array` hooks from `36070c45cdf`, restoring the 2026-12-05
   single-mention-alias rule. This fails `stored_array_values.rs`
   `nested_target_does_not_mutate_source`, `written_field_keeps_snapshot`, and
   the `outer`/`d` checks of `stored_arrays_keep_their_values_after_source_writes`.
2. **Land PR #16816** (write-analysed `stored_array_copy.rs`). It removes
   `snapshot_stored_array` entirely, but has open review findings and states that
   a native Stage 2 A/B is required before redeploy. This probe is that A/B. Run
   it with the gdb trace below.
3. **Source rewrite.** Change the 161 promote-root sites to direct
   `rt_transient_heap_promote(place)` calls, as `parser_promote_transient_owners`
   already does. A literal built with `push` also copies under #16705, so it is
   not an escape.

## Evidence / verification

Every option needs this evidence: on a rebuilt Stage 2, the gdb-python promote
trace shows `PROMOTE-GLOBAL` after each `flat_type_pools_restore` and header
`0x2000000002` at `PRESCAN`, and the probe passes 5 of 5 runs. A seed-side fix
also needs a `stored_array_values.rs` case pinning that a single-mention
module-global and array-field place in a literal keeps identity.

## Fix (option 3, 2026-12-13)

Every promote-root wrapper is now built inside an erased-generic helper, never
as a literal at the call site:

- `promote_and_release_transient_owner_root<T>(mut value: T)`
  (`50.mir/_MirLowering/transient_owner_sffi.spl`), used for all 420
  `self.<field>` roots of `MirLowering.promote_transient_owner`;
- one `_X<T>(mut pool: T)` per frontend module, replacing the concrete
  `[[i64]]` / `[[text]]` / `[[[i64]]]` helpers: `_type_pool_promote_root`,
  `_decl_pool_promote`, `_pd_pool_promote`, `_pending_pool_promote` and
  `_unit_constraint_promote` (23 + 37 + 7 + 7 + 8 sites; the two-element
  `[PENDING_DECL_ATTRS, PENDING_MEMBER_ATTRS]` root became two calls).

Inside the helper the literal element has type `T`, so `snapshot_stored_array`
(which needs an array element type) does not fire. The wrapper semantics are
unchanged: nil, scalar and older-scope values are still skipped as elements.
`mut` keeps the caller's exact value (Bug #167 struct-parameter copy).

Proof with the `b62a815577d` seed (LLVM, aarch64): `[g]` and `[self.items]` emit
`rt_array_copy`; `keep(g)`, `keep(self.items)`, `keep(self.inner)`, a scalar,
an optional and a `self.a.b` chain emit none, and the global handle is pushed
into the wrapper directly (`ldr x19,[g]; rt_array_new; rt_array_push(w, x19)`).
