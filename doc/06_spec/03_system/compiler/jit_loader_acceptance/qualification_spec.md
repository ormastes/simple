# Qualification and comparison guardrails

**Status:** AUTHORED_UNRUN. **Document kind:** AUTHORED_MANUAL, not generated output.

**Requirements:** REQ-02, REQ-03, REQ-07, REQ-12. **Authored scenarios:** 12; source inventory, not measured/native cases.

**Source:** [qualification_spec.spl](../../../../../test/03_system/compiler/jit_loader_acceptance/qualification_spec.spl).

**Source SHA-256:** `7c18f69ceaf8b49cea3242e177686d152d646d9553f965a06f268813568bb8f3`.

These are production-contract guardrails with explicitly synthetic comparison, target-chain and composition inputs. Reading a real historical SDN file does not promote its claims. Canonical docgen is BLOCKED: one RC71 smoke requested 180 seconds, loaded a 2,110-file closure and reached parsing 10 before supervisor termination (196.295 seconds observed including termination). It produced no manual; stub status is UNKNOWN. The [retained diagnostic receipt](../../../../../doc/09_report/compiler/evidence/jit_loader_acceptance_docgen_2026-12-02.sdn) records the attempt; larger ignored local logs remain at `build/jit-loader-evidence/manual-docgen-smoke-20261202/`.

## Scenarios

### happy contract combines paired time and memory observations

1. Supply explicitly synthetic paired observations to the production comparison API.
   - Expected: valid comparison, ratio sum `1700` permille and `improved=true`. This is arithmetic contract evidence only; no Bun measurements are supplied.

### edge contract refuses a tradeoff exactly at the acceptance boundary

1. Use an exact synthetic ratio sum of two rather than a measured product result.
   - Expected: `2000` permille and `improved=false`; equality with the boundary is not accepted as an improvement.

### error contract rejects different output instead of timing incorrect work

1. Substitute only the candidate checksum in otherwise matched synthetic observations.
   - Expected: invalid comparison with `unmatched-cohort`.

### happy evidence read preserves the actual historical audit scope

1. Read and canonically parse the retained audit through the real shared file owner.
   - Expected fields: schema `jit-loader-runtime-qualification-audit-v1`; `performance_qualification=none`; RC71 digest `3cc67ee38ab1fdf46576b671f47ae6fa429f18d30dd8dc2dacc66ff4490b183f`. Missing/invalid data must fail and return, not substitute an empty passing fixture.

### edge contract rejects a cached candidate paired against an uncached reference

1. Deliberately mismatch synthetic cache conditions in the production comparison helper.
   - Expected: invalid comparison with `unmatched-cohort` for `startup-native-cache` versus `startup-cold`. This provides no HotSpot timing.

### error contract rejects a zero startup sample as missing or invalid work

1. Keep a synthetic failed observation from becoming a zero-duration comparison win.
   - Expected: invalid comparison with `invalid-or-missing-samples` for samples including zero.

### happy graph contract keeps a distinct object and image separate from unknown scope inventory

1. Read the actual matrix without treating its scope rows as execution receipts.
   - Expected: matrix `claim_kind=scope_inventory_not_runtime_admission`.
2. Check synthetic object O to image I relations while retaining the layout refusal.
   - Expected: object and image digests differ; chain diagnostic is empty; full row still refuses with `qualification_layout_validation_unavailable`. Chain coherence is not runtime admission.

### edge contract never upgrades emulated ABI observations to native Fast observations

1. Mix emulated ABI and native Fast provenance in a synthetic object and image chain.
   - Expected: `qualification_abi_evidence_missing`, even when the synthetic Fast record claims one native entry.

### error contract rejects substitution of the emitted object identity

1. Replace the link input with an object absent from the synthetic emission graph.
   - Expected: `qualification_emission_evidence_missing`.

### happy contract evaluates a matching plugin composition fixture

1. Exercise existing binding predicates with explicitly synthetic component and signature inputs.
   - Expected: `admitted=true` and `closed_verification=true` for the matching fixture. These Booleans describe the contract result, not an authenticated real plugin or production closure measurement.

### edge contract requires an explicit composition obligation

1. Omit closure from an otherwise matched synthetic provider binding.
   - Expected: admission false and diagnostic containing `OBLIGATION-MISSING`.

### error contract rejects a signature over another component receipt

1. Substitute the synthetic signature payload while preserving the other binding inputs.
   - Expected: admission false and diagnostic containing `SIGNATURE-BINDING`.

<details>
<summary>Contract owners, retained files and unresolved product qualification</summary>

The scenarios call `perf_joint_compare_v1`, existing execution-qualification diagnostics and `verify_dynamic_composition_v1`. The [shared reader](../../../../../test/helpers/jit_loader_acceptance_v1.spl) uses production file/SDN parsing; it does not authenticate an issuer, artifact or target. Referenced retained inputs are the [historical audit](../../../../../doc/09_report/compiler/jit_loader_runtime_qualification_audit_2026-12-01.sdn) and [scope matrix](../../../../../config/compiler/jit_loader_qualification_matrix_v1.sdn).

No actual Simple/Bun/HotSpot comparison, native target support, real Phase 3/4 closure, debug/release plugin installation, size/startup/RSS result or complete product-positive admission is established. Canonical TODOs 725–732 retain those missing positive gates. Neither source scenario counts nor synthetic signed-looking records can satisfy them.

</details>
