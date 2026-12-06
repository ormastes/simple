# Seed interpreter: order-dependent "selects none of the overloads" on cross-module class args (2026-12-06)

Status: open (seed/compiler bug — recorded from the release/1.0.0 Windows
sweep, lane libio; not fixed in the sweep).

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
