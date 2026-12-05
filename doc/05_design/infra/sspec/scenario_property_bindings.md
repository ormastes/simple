# SSpec Scenario Property Bindings & Formal Protection Pipeline (`v1`)

**Status:** Implemented on `release/1.0.0`  
**Owners:** `src/lib/nogc_sync_mut/spec/property_link.spl`, `src/compiler/00.common/assurance/scenario_property_v1.spl`, `src/compiler/50.mir/scenario_property_binding_v1.spl`

## Overview

SSpec scenarios declare behavior and attach typed property references without adding new core language keywords. An SSpec case binds properties through `ScenarioPropertyRegistryV1` (`bind_case`, `properties_for_scenario` in `std.nogc_sync_mut.spec.property_link`) backed by a versioned SDN sidecar (`simple.verification.scenario-property/v1`).

Normal compilation remains independent of model checking, whole-repository scans, and Slop viewer code. Formal verification and analytic gates run on demand in SPipe / FV2 and surface results independently:

- `scenario_outcome`: runtime SSpec execution outcome owned by TestDB
- `formal_outcome` (`FormalOutcomeV1`): `Verified | Failed | Unbound | ToolUnavailable | TimedOut | Unsupported | MissingTrace | Stale | ProofAdmitted | Conditional`
- `gate_outcome`: combined SPipe analytic admission verdict

A green SSpec run never overwrites an open formal obligation, and a formal proof failure never disguises a passing runtime execution as a runtime crash.

## Property Model (`simple.verification.scenario-property/v1`)

Each `ScenarioPropertySpecV1` declares:

- **Stable identity & statement**: `property_id`, `owner`, `statement`, `semantic_digest`
- **Property kind (`PropertyKindV1`)**:
  - `InputPremise` (`input_premise`): requires valid caller proof, unrepresentable type constraint, or boundary validation + rejection path
  - `Safety` (`safety`): requires an initializer plus preservation by every relevant writer at a defined stable boundary
  - `Transition` (`transition`): binds pre/post state, action name, error and success paths, stuttering, and linearization/commit point
  - `EnvironmentalAssumption` (`environmental_assumption`): names owner, target profile, waiver/approval basis, and optional runtime monitor
  - `ModelConfig` (`model_config`): captures finite bounds (workers, domain sizes, enabled invariants) for receipt display
  - `ModelOnly` (`model_only`): checked inside the finite model / Lean theory and labeled with explicit finite or axiomatic scope
- **Requested claim (`ClaimClassV1`)**: `ModelOnly`, `RuntimeMonitored`, `ImplementationAssurance`, `SourceRefined`, or `ArtifactVerified`
- **Writer, caller, and profile fields**: `eligible_evidence`, `required_callers`, `required_writers`, `initializer_symbol`, `target_profile`, `monitor_required`, `monitor_enabled`, `waiver_authority`

## Analytic Checks (`scenario_property_binding_v1.spl`)

`evaluate_property_binding_v1` enforces:

1. **Initializer & writer coverage**: a `Safety` property missing `initializer_bound` or missing any writer in `required_writers` fails with explicit attribution (for example: `"Publication.Fresh · no current-revision guard or source proof for the retry writer."`).
2. **Input premise coverage**: missing required caller paths (`bound_callers`) or premise restatement (`restates_premise_internally`) blocks admission.
3. **State projection bindings**: non-`ModelOnly` bindings require a valid `StateProjectionDescriptorV1` matching `owner_state_type == predicate_state_type`.
4. **Comment-only waiver denial**: `comment_waiver_attempted` (for example inline rationale comments) never closes an uncovered writer or missing proof obligation.
5. **Runtime monitor gating**: a `RuntimeMonitored` or `monitor_required` claim requires `monitor_enabled` and `monitor_receipt_active` on the target profile.
6. **Lean axiom & `sorryAx` audit**: invokes `audit_lean_axiom_report(report, expected_roots, allowed_axioms)` so extra axioms or `sorryAx` reject verification.
7. **Receipt freshness (`verification_freshness_v1.spl`)**: `compute_freshness_digest_v1(VerificationFreshnessInputsV1)` covers `property_digest`, `implementation_digest`, `target_profile`, `model_digest`, `config_digest`, `import_digests`, `tool_version`, and `trust_and_mapping_digest`. Any change invalidates prior receipts via `evaluate_receipt_freshness_v1` as `FormalOutcomeV1.Stale` until re-verified.

## TLC Analytic Provider & Trace Replay

- `src/compiler/90.tools/verify/tlc_runner.spl` parses real TLC stdout (`parse_tlc_output_v1`) and runs TLC when `java` + `tla2tools.jar` are available (`run_tlc_model_check_v1`), returning `TlcCheckStatusV1.ToolUnavailable` cleanly without fabricating passes when no JVM/TLA+ toolkit is installed.
- `src/compiler/90.tools/verify/tlc_trace_replay.spl` replays captured `TraceAttemptObservationBundleV1` ordered transitions against `Publication.tla` via `TlaActionMappingV1` and `PublicationCoordinatorV1`, distinguishing finite model passes from counterexamples and incomplete captures (`TraceCaptureCompletenessV1.Partial` / `NotCollected`).
