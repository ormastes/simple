# Plan 8 Wave 6 FV2 Property Bindings & Freshness Gate Specification

> Loads `doc/03_plan/release/1.0.0/plan8_fv2_property_bindings_2026-12-14.sdn`,

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 2 | 2 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Plan 8 Wave 6 FV2 Property Bindings & Freshness Gate Specification

Loads `doc/03_plan/release/1.0.0/plan8_fv2_property_bindings_2026-12-14.sdn`,

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/verify/plan8_fv2_property_bindings_spec.spl` |
| Updated | 2026-12-14 |
| Generator | `simple spipe-docgen` (Simple) |

Loads `doc/03_plan/release/1.0.0/plan8_fv2_property_bindings_2026-12-14.sdn`,
verifies every referenced spec file exists, binds representative properties
into `ScenarioPropertyRegistryV1`, evaluates `evaluate_property_binding_v1`,
and confirms fail-closed rejection on omitted writers, `sorryAx`,
`ModelOnly`->`SourceRefined` escalation, and all 8 `VerificationFreshnessInputsV1` mutations.

## Scenarios

### Plan 8 Wave 6 FV2 Property Bindings and 8-Input Freshness

#### loads plan8_fv2_property_bindings SDN, registers properties, and verifies clean SourceRefined binding

- Read plan8_fv2_property_bindings_2026-12-14.sdn and check all spec paths exist
   - Expected: file_exists(sdn_path) is true
   - Expected: rows.len() equals `8`
   - Expected: file_exists(r[2]) is true
   - Expected: reg.properties_for_scenario("BOR-12.move_and_revive").len() equals `1`
   - Expected: reg.properties_for_scenario("CACHE-01.freshness_no_stale_hit").len() equals `1`
- Evaluate clean SourceRefined binding for CACHE.Freshness -> Verified
   - Expected: evaluate_property_binding_v1(cache_prop, clean_ev).formal_outcome == FormalOutcomeV1.Verified is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 58 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Read plan8_fv2_property_bindings_2026-12-14.sdn and check all spec paths exist")
val sdn_path = "doc/03_plan/release/1.0.0/plan8_fv2_property_bindings_2026-12-14.sdn"
expect(file_exists(sdn_path)).to_equal(true)
val rows = _parse_sdn_rows(file_read(sdn_path), "property_bindings")
expect(rows.len()).to_equal(8)

var reg = ScenarioPropertyRegistryV1.new()
for r in rows:
    expect(file_exists(r[2])).to_equal(true)
    val claim = if r[4] == "SourceRefined": ClaimClassV1.SourceRefined else: ClaimClassV1.ImplementationAssurance
    val prop = ScenarioPropertySpecV1(
        property_id: r[0], owner: r[5],
        kind: PropertyKindV1.Safety, claim_class: claim,
        statement: r[3], semantic_digest: sha256_text(r[3]),
        eligible_evidence: ["lean", "guard"],
        required_callers: r[8].split("+"),
        required_writers: r[7].split("+"),
        initializer_symbol: r[6],
        target_profile: "windows-x86_64-msvc",
        monitor_required: false, monitor_enabled: true, waiver_authority: ""
    )
    reg = reg.bind_case(r[1], r[3], prop, sdn_path)

expect(reg.properties_for_scenario("BOR-12.move_and_revive").len()).to_equal(1)
expect(reg.properties_for_scenario("CACHE-01.freshness_no_stale_hit").len()).to_equal(1)

step("Evaluate clean SourceRefined binding for CACHE.Freshness -> Verified")
val cache_prop = reg.properties_for_scenario("CACHE-01.freshness_no_stale_hit")[0]
val phash = sha256_text("CacheIdentity.freshness_sound:v1")
val clean_ev = SourceBindingEvidenceV1(
    property_id: "CACHE.Freshness",
    owner_symbol_id: "sym:publication",
    feature_cell: "cache",
    layer_cell: "verify",
    source_locator: "src/compiler/90.tools/verify/verification_freshness_v1.spl:43",
    expected_proposition_hash: phash,
    actual_proposition_hash: phash,
    theorem_name: "CacheIdentity.freshness_sound",
    theorem_present: true,
    axiom_report: "'CacheIdentity.freshness_sound' depends on axioms: [propext]",
    state_projection: Some(StateProjectionDescriptorV1(
        predicate_symbol_id: "sym:fresh_invariant_scan",
        predicate_name: "fresh_invariant_scan",
        param_count: 0, return_type_name: "bool",
        read_only: true, reads_explicit_state: true,
        owner_state_type: "PublicationCoordinatorV1",
        predicate_state_type: "PublicationCoordinatorV1"
    )),
    bound_callers: ["evaluate_receipt_freshness_v1"],
    restates_premise_internally: false,
    initializer_bound: true,
    bound_writers: ["start_worker", "change_revision", "finish_worker"],
    observed_writers: ["start_worker", "change_revision", "finish_worker"],
    monitor_receipt_active: true,
    comment_waiver_attempted: false,
    tlc_only_evidence: false
)
expect(evaluate_property_binding_v1(cache_prop, clean_ev).formal_outcome == FormalOutcomeV1.Verified).to_equal(true)
```

</details>

#### fails closed on missing writer, sorryAx, TLC-only SourceRefined escalation, and 8 freshness mutations

- Check missing writer -> Unbound, sorryAx -> ProofAdmitted, TLC-only SourceRefined -> Unsupported
   - Expected: evaluate_property_binding_v1(spec, base_ev).formal_outcome == FormalOutcomeV1.Verified is true
   - Expected: evaluate_property_binding_v1(spec, missing_w).formal_outcome == FormalOutcomeV1.Unbound is true
   - Expected: evaluate_property_binding_v1(spec, sorry_ev).formal_outcome == FormalOutcomeV1.ProofAdmitted is true
   - Expected: evaluate_property_binding_v1(spec, tlc_ev).formal_outcome == FormalOutcomeV1.Unsupported is true
- Verify all 8 VerificationFreshnessInputsV1 fields invalidate stale digests
   - Expected: evaluate_receipt_freshness_v1(d0, f0).0 == FormalOutcomeV1.Verified is true
   - Expected: evaluate_receipt_freshness_v1(d0, fm).0 == FormalOutcomeV1.Stale is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 67 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Check missing writer -> Unbound, sorryAx -> ProofAdmitted, TLC-only SourceRefined -> Unsupported")
val spec = ScenarioPropertySpecV1(
    property_id: "BOR.MoveRevive", owner: "sym:borrow_flow",
    kind: PropertyKindV1.Safety, claim_class: ClaimClassV1.SourceRefined,
    statement: "OwnershipFlow.move_and_revive_sound",
    semantic_digest: sha256_text("OwnershipFlow.move_and_revive_sound"),
    eligible_evidence: ["lean", "guard"],
    required_callers: ["check_hir_ownership_module_v1"],
    required_writers: ["hir_ownership_read_v1", "hir_ownership_block_v1"],
    initializer_symbol: "HirOwnershipFactsV1.create",
    target_profile: "windows-x86_64-msvc",
    monitor_required: false, monitor_enabled: true, waiver_authority: ""
)
val phash = sha256_text("OwnershipFlow.move_and_revive_sound:v1")
val base_ev = SourceBindingEvidenceV1(
    property_id: "BOR.MoveRevive", owner_symbol_id: "sym:borrow_flow",
    feature_cell: "borrow", layer_cell: "55.borrow",
    source_locator: "src/compiler/55.borrow/borrow_check/hir_ownership.spl:78",
    expected_proposition_hash: phash, actual_proposition_hash: phash,
    theorem_name: "OwnershipFlow.move_and_revive_sound", theorem_present: true,
    axiom_report: "'OwnershipFlow.move_and_revive_sound' does not depend on any axioms",
    state_projection: Some(StateProjectionDescriptorV1(
        predicate_symbol_id: "sym:own_ok", predicate_name: "ownership_state_sound",
        param_count: 0, return_type_name: "bool",
        read_only: true, reads_explicit_state: true,
        owner_state_type: "HirOwnershipFactsV1", predicate_state_type: "HirOwnershipFactsV1"
    )),
    bound_callers: ["check_hir_ownership_module_v1"], restates_premise_internally: false,
    initializer_bound: true,
    bound_writers: ["hir_ownership_read_v1", "hir_ownership_block_v1"],
    observed_writers: ["hir_ownership_read_v1", "hir_ownership_block_v1"],
    monitor_receipt_active: true, comment_waiver_attempted: false, tlc_only_evidence: false
)
expect(evaluate_property_binding_v1(spec, base_ev).formal_outcome == FormalOutcomeV1.Verified).to_equal(true)

var missing_w = base_ev
missing_w.bound_writers = ["hir_ownership_read_v1"]
expect(evaluate_property_binding_v1(spec, missing_w).formal_outcome == FormalOutcomeV1.Unbound).to_equal(true)

var sorry_ev = base_ev
sorry_ev.axiom_report = "'OwnershipFlow.move_and_revive_sound' depends on axioms: [sorryAx]"
expect(evaluate_property_binding_v1(spec, sorry_ev).formal_outcome == FormalOutcomeV1.ProofAdmitted).to_equal(true)

var tlc_ev = base_ev
tlc_ev.tlc_only_evidence = true
expect(evaluate_property_binding_v1(spec, tlc_ev).formal_outcome == FormalOutcomeV1.Unsupported).to_equal(true)

step("Verify all 8 VerificationFreshnessInputsV1 fields invalidate stale digests")
val f0 = VerificationFreshnessInputsV1(
    property_digest: "p", implementation_digest: "i", target_profile: "t",
    model_digest: "m", config_digest: "c", import_digests: ["d"],
    tool_version: "v", trust_and_mapping_digest: "tm"
)
val d0 = compute_freshness_digest_v1(f0)
expect(evaluate_receipt_freshness_v1(d0, f0).0 == FormalOutcomeV1.Verified).to_equal(true)
var muts: [VerificationFreshnessInputsV1] = [
    VerificationFreshnessInputsV1(property_digest: "p2", implementation_digest: "i", target_profile: "t", model_digest: "m", config_digest: "c", import_digests: ["d"], tool_version: "v", trust_and_mapping_digest: "tm"),
    VerificationFreshnessInputsV1(property_digest: "p", implementation_digest: "i2", target_profile: "t", model_digest: "m", config_digest: "c", import_digests: ["d"], tool_version: "v", trust_and_mapping_digest: "tm"),
    VerificationFreshnessInputsV1(property_digest: "p", implementation_digest: "i", target_profile: "t2", model_digest: "m", config_digest: "c", import_digests: ["d"], tool_version: "v", trust_and_mapping_digest: "tm"),
    VerificationFreshnessInputsV1(property_digest: "p", implementation_digest: "i", target_profile: "t", model_digest: "m2", config_digest: "c", import_digests: ["d"], tool_version: "v", trust_and_mapping_digest: "tm"),
    VerificationFreshnessInputsV1(property_digest: "p", implementation_digest: "i", target_profile: "t", model_digest: "m", config_digest: "c2", import_digests: ["d"], tool_version: "v", trust_and_mapping_digest: "tm"),
    VerificationFreshnessInputsV1(property_digest: "p", implementation_digest: "i", target_profile: "t", model_digest: "m", config_digest: "c", import_digests: ["d2"], tool_version: "v", trust_and_mapping_digest: "tm"),
    VerificationFreshnessInputsV1(property_digest: "p", implementation_digest: "i", target_profile: "t", model_digest: "m", config_digest: "c", import_digests: ["d"], tool_version: "v2", trust_and_mapping_digest: "tm"),
    VerificationFreshnessInputsV1(property_digest: "p", implementation_digest: "i", target_profile: "t", model_digest: "m", config_digest: "c", import_digests: ["d"], tool_version: "v", trust_and_mapping_digest: "tm2")
]
for fm in muts:
    expect(evaluate_receipt_freshness_v1(d0, fm).0 == FormalOutcomeV1.Stale).to_equal(true)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 2 |
| Active scenarios | 2 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>
