# Seed interpreter: order-dependent "selects none of the overloads" on cross-module class args (2026-12-06)

Status: fixed (work/fix-seed-dispatch-20261206; see Root cause / Fix /
Tests / Evidence below).

Related: seed_imported_fn_registered_twice_in_function_overloads_2026-11-30.md
(same duplicate-registration family),
provable_class_rejection_rejects_tier_shim_structs_2026-11-28.md (same
rejection site).

## Symptom

`test/01_unit/common/structural/receipt_contract_spec.spl` fails 2 of 64 its
with:

```
semantic: src/lib/common/structural/receipt/receipt_codec.spl:490:7:
ambiguous call to `entity_ref_put`: argument of class `EntityRef` selects
none of the overloads
```

`entity_ref_put` has exactly one definition
(src/lib/common/structural/identity/identity_codec.spl:133), and the argument
(`VerificationReceipt.first_mismatch`) is the same `EntityRef` class from
`std.common.structural.identity.entity_id`. The pure-Simple compiler sources
do not contain this diagnostic; it is emitted only by the Rust seed
interpreter (`interpreter_call/mod.rs::no_matching_overload_error`, via
`provable_class_rejection` when `renamed_classes_present()`).

## Evidence: order-dependent state pollution

- With the spec's normal `it` order, the two its that pass a
  **spec-constructed** `EntityRef` (`fixture_verification_mismatch()` builds
  `entity_ref(2, 7)` in the spec file) fail; the its using
  `verification_receipt_not_run` (whose `entity_ref(0, 0)` is constructed
  inside `receipt_types.spl`) pass.
- Duplicating the mismatch-golden `it` as the FIRST `it` of the spec flips
  the failure set: the early probe and both original mismatch its PASS, and
  the two never-run its FAIL instead. 64/66 pass either way; which 2 fail
  depends purely on execution order.
- `SIMPLE_DEBUG_OVERLOAD_SELECT=1` shows two registrations of the same
  function, one with the owner-flattened parameter type
  (`__spl_flat_entity_id_spl_2fdac9eed4da80c7__EntityRef`, rejects the value)
  and one with the plain name (`EntityRef`, accepts). For the failing call
  only flattened-param candidates are visible to the probe, so
  `provable_class_rejection` reports the spurious rejection
  (`tier_shim_family_equivalent` does not apply: the class lives in
  `src/lib/common/...`, not a runtime-tier dir).
- A minimal spec (same imports, single `it` calling
  `encode_verification_receipt(verification_receipt(... entity_ref(2, 7) ...))`)
  PASSES in isolation; a copy with the full 64-it body fails. The trigger is
  earlier its leaving duplicate/flattened registrations behind, not the
  imports (full-import-header single-it variant passes).

## Repro

1. Run `simple test test/01_unit/common/structural/receipt_contract_spec.spl`
   with a Windows seed (reproduced with
   simple-local-20261205-enumblock10.exe): 62 passed / 2 failed with the
   message above.
2. Copy the spec, insert as the first describe an `it` that asserts
   `wire_to_hex(encode_verification_receipt(fixture_verification_mismatch()))`
   equals `GOLDEN_VERIFICATION_MISMATCH`: the inserted `it` and both original
   mismatch its pass; the two never-run verification its fail instead.

## Expected

One registration per definition (see the 2026-11-30 doc), and
owner-flattened parameter types must not reject a value of the same source
class loaded through a different module path. The pure-Simple self-hosted
compiler is the reference: this spec is expected to pass 64/64 there.

## Root cause (2026-12-06, seed-dispatch lane)

Not an owner-flattening mismatch after all: the rejected value was not an
`entity_id.spl` `EntityRef` under a second identity — it was the OTHER
`EntityRef`, `common/compute/placement_contracts/handles.spl`'s
layout-identical class, constructed by the OTHER `entity_ref` constructor.

`SIMPLE_DEBUG_DUPDISPATCH=1` (plus new `[bind]`/`[bind-layer]` record-side
traces under the same flag) shows the poisoning directly:

```
[bind] importer=receipt_types.spl local=entity_ref -> (entity_id.spl, entity_ref)   # flatten marker: correct
[bind-layer] importer=receipt_types.spl source=entity_id.spl
[bind-layer] importer=receipt_types.spl source=execution/contracts.spl
[bind-layer] importer=receipt_types.spl source=placement_contracts/semantic.spl
[dupdispatch] probe name=entity_ref current=receipt_types.spl
    entry=Some((placement_contracts/handles.spl, "entity_ref"))                     # poisoned
```

`process_use_stmt` (interpreter_module/module_evaluator/evaluation_helpers.rs)
pushed a whole-surface binding LAYER for EVERY import — including selective
`use m.{x}` group imports — and `ModuleBindings::push_layer` evicts the
explicit forward bindings a layer overlaps. `semantic.spl` imports
`handles.{ObjectRef}`, so its runtime surface carries `handles`' transitive
`entity_ref`; the `use ...semantic.{ExecutionMode}` layer therefore evicted
receipt_types' explicit `entity_ref -> entity_id` binding and rebound the
name through `semantic -> handles`. `import_bound_candidate` then bound
receipt_types' `entity_ref(0, 0)` to `handles`' constructor, the value
carried `handles`' `EntityRef` identity, and both `entity_ref_put`
registrations (param typed `entity_id`'s `EntityRef`, flattened or plain)
provably rejected it — the E1003 machinery working as designed on the wrong
binding. Which module's layer landed last depended on which modules earlier
`it`s had caused to be (re)processed, hence the order dependence.

## Fix

`process_use_stmt` now pushes the binding-table layer only for GLOB imports;
a group import records an explicit forward binding (plus env/export entry)
for every named item, aliased or not — the same surface the flatten lane's
import-binding markers record. Whole-surface env/export layers are unchanged
(the documented transitive-closure compatibility behavior,
interpreter_use_unpack_reexports_transitive_closure_2026-10-20); only the
table that drives import-bound call resolution stops leaking.

Companion gap closed by the same change: an entry script evaluated WITHOUT
flattening (`evaluate_module` on the raw AST) has no module path, so its
root `use` statements recorded no bindings at all and fell to the
first-registered tie-break — the layers had been masking that. Entry-level
imports now record under the `<entry>` owner, the same key the flattened
lane's markers and `import_bound_candidate`'s fallback use (both in
`process_use_stmt` and the `interpreter_eval` entry use-arm, function
values included), making the selective-import binding statement-order
independent in both lanes (pinned by
`group_import_binding_is_statement_order_independent`).

One subtlety the nearest-test sweep caught: the group-item loop must NOT
add explicit env/export entries for UNALIASED items — an explicit env entry
snapshots the value, so `use m.{g}` of a mutable module GLOBAL would freeze
the importer's view (`lambda_sees_global_written_after_capture` went
10 vs 12). Only the binding record is new for unaliased items; env/export
entries stay alias-only (the historical behavior), with live resolution
through the env layer.

Diagnostics added while pinning this down (all behind existing debug flags):
`[type-match]` now prints the value's aggregate class identity
(SIMPLE_DEBUG_OVERLOAD_SELECT), and `record_owner_binding` /
`record_owner_binding_layer` trace writes (SIMPLE_DEBUG_DUPDISPATCH).

## Tests

- src/compiler_rust/compiler/tests/group_import_binding_isolation.rs
  (reproducer: later group import must not rebind an earlier import's name;
  prevention: statement-order independence, alias path, all-items binding).
- Reproducing spec (pre-existing, now green):
  test/01_unit/common/structural/receipt_contract_spec.spl.

## Evidence (2026-12-06, Windows)

- `SIMPLE_TEST_RUNNER_RUST=1 <seed> test test/01_unit/common/structural/receipt_contract_spec.spl`
  on seed `simple-local-20261205-lazyjit-beta.exe`: 62 passed / 2 failed
  ("ambiguous call to `entity_ref_put`").
- Same command on the fixed build (debug, this branch): **64 passed / 0
  failed**, order independence covered by
  `group_import_binding_isolation.rs` (both use-statement orders select the
  same definitions).
