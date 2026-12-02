# Advisory profiles and compiler admission

**Status:** AUTHORED_UNRUN. **Document kind:** AUTHORED_MANUAL, not generated output.

**Requirements:** REQ-04, REQ-09. **Authored scenarios:** 9; source inventory, not execution evidence.

**Source:** [profile_admission_spec.spl](../../../../../test/03_system/compiler/jit_loader_acceptance/profile_admission_spec.spl).

**Source SHA-256:** `603efbc53b500e5776b6db141c73d25ea050c5d10dbb6b70548b19693acc62a3`.

The intended reader is an optimizer/profile maintainer checking that observation never manufactures semantic proof. Actual outputs are unavailable. Canonical docgen is BLOCKED: its one RC71 smoke requested 180 seconds, loaded 2,110 files and reached parsing 10 before termination (196.295 seconds observed including termination). It produced no manual; stub status is UNKNOWN. Local-only receipt: `build/jit-loader-evidence/manual-docgen-smoke-20261202/receipt.sdn` (ignored artifact; not a GitHub link).

The [retained diagnostic receipt](../../../../../doc/09_report/compiler/evidence/jit_loader_acceptance_docgen_2026-12-02.sdn) preserves the actual supervisor result without reclassifying it as generator success.

## Scenarios

### should preserve hot observations for layout while requiring compiler evidence

1. Create a hot source-bearing observation.
2. Retain the observation and select its original source for later validation.
   - Expected: name `observed`, count `21`, exact original source, and one advisory fact, `profile.hot_count`.
3. Require analysis independently of source availability and frequency.
   - Expected: `typed_mir`, `safe_deopt` and `hotspot_semantic_proof` are false; plan reason is `missing typed_mir`; eligibility is false.

### should keep baseline source selection separate from optional optimization

1. Register the original function body with the execution manager.
2. Prepare the original source without claiming a compiled or optimized function.
   - Expected: exact original source, empty specialized source, Interpreted tier, no JIT created and no native function.
3. Refuse optional optimization without a compiler-issued analysis handle.
   - Expected: rebuild eligibility false with `missing compiler analysis handle`.

### should use the same cold-call policy for observations and manager queries

1. Observe seven calls while leaving native compilation below its threshold.
   - Expected: all seven observations remain Interpreted.
2. Compare the bridge and manager with the production shared policy.
   - Expected: the independently specified reason `missing profile.hot_count`; bridge/manager/shared count and threshold agree, manager count is `7`, and no JIT exists.

### should apply the exact hot-count boundary without promoting observations to proof

1. Provide observations immediately below and at the threshold.
2. Select hot layout candidates in their original order.
   - Expected: exactly `boundary`, then `hotter`; below-threshold count `7` is excluded at threshold `8`.
3. Keep the selected candidates advisory.
   - Expected: source-bearing boundary remains ineligible with `missing typed_mir`; source-free hotter has `missing source`.

### should retain hot layout information when source is empty

1. Import a hot observation without a source body.
2. Keep its identity and frequency available without an executable body.
   - Expected: `layout_only`, count `1000`, empty baseline source and one layout candidate.
3. Reject optimization admission with the concrete missing-source reason.
   - Expected: ineligible, `missing source`, and both proof flags false.

### should keep discovered and unknown functions without default analysis proof

1. Record the first call to a function whose source has not been registered.
   - Expected: Interpreted, count `1`, empty source, proof flags false, no JIT created.
2. Reject an unknown function even when heat thresholds are zero.
   - Expected: rebuild and optimization both ineligible with `unknown function`; no selected passes.

### should reject caller proof flags and claimed variable analyses

1. Supply true Boolean claims through both legacy registration surfaces.
2. Require each registration and query to keep compiler evidence unknown.
   - Expected: proof flags remain false; plan facts contain neither `typed_mir` nor `safe_deopt`; optimization is refused with `missing compiler analysis handle`, zero passes and no JIT creation.

### should refuse a claimed specialization that changes the original result

1. Register a different body as a supposedly proven specialization.
2. Retain the hint for inspection while selecting only the original baseline source.
   - Expected: specialized hint remains inspectable, semantic proof stays false, original source is selected, rebuild is ineligible, successful hotspot-plan count stays `0`, and no JIT is created.

### should keep current registered source when stale advisory content is replayed

1. Register the current body before replaying an old source-bearing observation.
2. Preserve current source and refuse to turn replayed observations into proof.
   - Expected: current source unchanged, registered count `0`, both proof flags false; stale observation gives `missing typed_mir`; rebuild gives `missing compiler analysis handle`; no JIT exists.

<details>
<summary>Production calls, setup and limits</summary>

The scenarios call the existing `.sprof` bridge, shared hotspot policy and `TieredJitManager`. Fixed thresholds are Tier 1 `8` and Tier 2 `32`, except the explicit zero-threshold unknown-function boundary. Required reasons and original-source identity are independent oracles; agreement among consumers alone is insufficient.

No fake provider is installed. Baseline source selection does not compile or execute that source. These negative/advisory workflows do not prove compiler-issued valid admission, Tier-2 publication/entry, deoptimization safety, loader/offline-PGO integration, native performance or observation overhead.

</details>
