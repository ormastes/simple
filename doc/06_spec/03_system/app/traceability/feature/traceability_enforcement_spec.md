# Traceability Enforcement & Pilot Queue Controller Qualification

> Follows the `queue_ctrl_pilot` feature from Draft `D1` and Research `R1` through

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 5 | 5 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Traceability Enforcement & Pilot Queue Controller Qualification

Follows the `queue_ctrl_pilot` feature from Draft `D1` and Research `R1` through

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Requirements | doc/04_architecture/caret_suite_traceability_proposal_2026-12-05.md |
| Plan | doc/03_plan/sys_test/caret_traceability_enforce_and_view.md |
| Design | doc/05_design/infra/traceability_enforcement_v2.md |
| Research | doc/04_architecture/caret_suite_traceability_proposal_2026-12-05.md |
| Source | `test/03_system/app/traceability/feature/traceability_enforcement_spec.spl` |
| Updated | 2026-12-05 |
| Generator | `simple spipe-docgen` (Simple) |

Follows the `queue_ctrl_pilot` feature from Draft `D1` and Research `R1` through
`spipe artifact ensure`, SCV & CI delta enforcement, external clause provenance,
and formal invariant writer coverage (`TRACE-FORMAL`), while confirming unrelated
warm builds pay zero documentation-scanning cost.

## Scenarios

### Traceability enforcement end-to-end journeys

#### governs concurrent spipe artifact creation and rejects ad-hoc files across SCV and CI (J01, J02)

- govern concurrent spipe artifact creation and reject ad hoc file
   - Expected: first.1.human_id equals `REQ-QUEUE-0042`
   - Expected: second.1.status equals `existing`
   - Expected: second.1.human_id equals `first.1.human_id`
   - Expected: settled.1.alias_of equals `Some(prov.1.human_id)`
   - Expected: scv_bad.verdict.diagnostics[0].code equals `TRACE-PATH`


<details>
<summary>Executable SSpec</summary>

Runnable source: 30 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("govern concurrent spipe artifact creation and reject ad hoc file")
var state = spipe_allocator_new_v1("QUEUE", 42)
val req = TraceArtifactEnsureRequestV1(
    feature: "queue_ctrl", kind: TraceArtifactKindV2.Requirement,
    owner: "agt-1", purpose: "reset idle", request_key: "key-q1", parent_id: None, mode: "online"
)
val first = spipe_artifact_ensure_v1(state, req).unwrap()
state = first.0
val second = spipe_artifact_ensure_v1(state, req).unwrap()
expect(first.1.human_id).to_equal("REQ-QUEUE-0042")
expect(second.1.status).to_equal("existing")
expect(second.1.human_id).to_equal(first.1.human_id)

val prov = spipe_artifact_ensure_v1(state, TraceArtifactEnsureRequestV1(
    feature: "queue_ctrl", kind: TraceArtifactKindV2.Requirement,
    owner: "agt-2", purpose: "split req", request_key: "key-q2", parent_id: None, mode: "provisional"
)).unwrap()
state = prov.0
val settled = spipe_settle_provisional_v1(state, prov.1.human_id).unwrap()
expect(settled.1.alias_of).to_equal(Some(prov.1.human_id))

val idx = _pilot_index()
val scv_bad = scv_trace_enforce_eval_v1(idx, [], TraceEnforceDeltaV1(
    snapshot_id: "rev:2", base_snapshot_id: "rev:1",
    added_paths: ["doc/05_design/adhoc_second_reset.md"],
    modified_paths: [], deleted_paths: [], renamed_pairs: [], policy_or_schema_changed: false
), true)
expect(scv_bad.freeze_allowed).to_be(false)
expect(scv_bad.verdict.diagnostics[0].code).to_equal("TRACE-PATH")
expect(scv_bad.verdict.diagnostics[0].repair_target).to_contain("queue_ctrl.md")
```

</details>

#### rejects deleted targets with incoming links and missing index states (J03, J12)

- enforce dangling reference and missing evidence in scv and ci
   - Expected: del_verdict.exit_code equals `1`
   - Expected: del_verdict.diagnostics[0].code equals `TRACE-REF`
   - Expected: inc_verdict.exit_code equals `2`
   - Expected: inc_verdict.status equals `incomplete`


<details>
<summary>Executable SSpec</summary>

Runnable source: 18 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("enforce dangling reference and missing evidence in scv and ci")
val table = trace_default_prefix_table_v1()
val idx = _pilot_index()
val del_verdict = trace_enforce_eval_delta_v1(table, idx, [], TraceEnforceDeltaV1(
    snapshot_id: "rev:2", base_snapshot_id: "rev:1",
    added_paths: [], modified_paths: [], deleted_paths: ["doc/05_design/queue_ctrl.md"],
    renamed_pairs: [], policy_or_schema_changed: false
), true)
expect(del_verdict.exit_code).to_equal(1)
expect(del_verdict.diagnostics[0].code).to_equal("TRACE-REF")

val missing = trace_registry_index_empty_v1(false)
val inc_verdict = trace_enforce_eval_delta_v1(table, missing, [], TraceEnforceDeltaV1(
    snapshot_id: "rev:2", base_snapshot_id: "rev:1",
    added_paths: [], modified_paths: [], deleted_paths: [], renamed_pairs: [], policy_or_schema_changed: false
), true)
expect(inc_verdict.exit_code).to_equal(2)
expect(inc_verdict.status).to_equal("incomplete")
```

</details>

#### binds PDF clauses and rejects stale or credit-claiming manuals (J04)

- validate external pdf clause provenance and generated manual digest
   - Expected: trace_clause_edition_diff_v1([old_c], [new_c]) equals `["OBL-Q1"]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 22 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("validate external pdf clause provenance and generated manual digest")
val old_c = ExternalClauseProvenanceV1(
    clause_record_id: "CL-1", spec_edition: "2.2", spec_digest: "sha256:11",
    clause_id: "5.21.1", page_number: 184, extractor_tool: "nvme_import", extractor_version: "1.0",
    uncertainty: "", access_restricted: true, obligation_id: "OBL-Q1", ac_id: "AC-QUEUE-01",
    scenario_id: "S1", strength: ClauseExtractionStrengthV1.ManualReviewed
)
val new_c = ExternalClauseProvenanceV1(..old_c, spec_edition: "2.3", spec_digest: "sha256:22")
expect(trace_clause_edition_diff_v1([old_c], [new_c])).to_equal(["OBL-Q1"])

val source = "test/03_system/app/traceability/feature/traceability_enforcement_spec.spl"
val valid_manual = GeneratedManualBindingV1(
    manual_path: "doc/06_spec/03_system/app/traceability/feature/traceability_enforcement_spec.md",
    anchor: "#s1-reset-idle",
    source_spec_path: source,
    source_spec_digest: "sha256:" + file_hash_sha256(source).unwrap(),
    generator_id: "spipe-docgen",
    generator_version: "1.0.0",
    generated_digest: "sha256:man",
    grants_acceptance_credit: false
)
expect(trace_manual_roundtrip_check_v1(valid_manual, "sha256:man").is_ok()).to_be(true)
expect(trace_manual_roundtrip_check_v1(GeneratedManualBindingV1(..valid_manual, grants_acceptance_credit: true), "sha256:man").is_err()).to_be(true)
```

</details>

#### flags an uncovered reset writer on pilot queue_ctrl FSM even when functional reset passes (J09)

- reject uncovered state writer in pilot queue controller fsm
   - Expected: clean_reset.state equals `QueueCtrlStateV1.Idle`
   - Expected: abort_reset.state equals `QueueCtrlStateV1.Idle`
   - Expected: bad_res.trace_formal_code equals `TRACE-FORMAL`
   - Expected: bad_res.four_way.model_checked equals `passed`
   - Expected: bad_res.four_way.assertion_emitted equals `uncovered`
   - Expected: good_res.trace_formal_code equals ``
   - Expected: good_res.four_way.theorem_proved equals `proved`
   - Expected: good_res.four_way.assertion_emitted equals `emitted`
   - Expected: good_res.four_way.assertion_exercised equals `exercised`


<details>
<summary>Executable SSpec</summary>

Runnable source: 52 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("reject uncovered state writer in pilot queue controller fsm")
var q = queue_ctrl_init_v1()
q = queue_ctrl_apply_cmd_v1(q, QueueCtrlCmdV1.Enqueue).unwrap()
val clean_reset = queue_ctrl_reset_v1(q)
expect(clean_reset.state).to_equal(QueueCtrlStateV1.Idle)
expect(queue_ctrl_invariant_ok_v1(clean_reset)).to_be(true)

val abort_reset = queue_ctrl_force_abort_reset_v1(q)
expect(abort_reset.state).to_equal(QueueCtrlStateV1.Idle)
expect(queue_ctrl_invariant_ok_v1(abort_reset)).to_be(false)

val prop = _pilot_prop_spec()
val uncovered_ev = SourceBindingEvidenceV1(
    property_id: "PROP-IDLE-INV-01",
    owner_symbol_id: "QueueCtrlV1",
    feature_cell: "queue_ctrl",
    layer_cell: "10.app_ctrl",
    source_locator: "src/app/queue_ctrl_pilot/controller_v1.spl:72",
    expected_proposition_hash: "sha256:p1",
    actual_proposition_hash: "sha256:p1",
    theorem_name: "queue_reset_idle_thm",
    theorem_present: true,
    axiom_report: "'queue_reset_idle_thm' does not depend on any axioms",
    state_projection: None,
    bound_callers: [],
    restates_premise_internally: false,
    initializer_bound: true,
    bound_writers: ["queue_ctrl_reset_v1"],
    observed_writers: ["queue_ctrl_reset_v1", "queue_ctrl_force_abort_reset_v1"],
    monitor_receipt_active: false,
    comment_waiver_attempted: false,
    tlc_only_evidence: false
)
val bad_res = evaluate_property_binding_v2(
    prop, uncovered_ev, PropertyClassV2.StateInvariant,
    Some(VhdlAssertionBindingV1(clock_edge: "rising", reset_polarity: "active_high", sampling_phase: "posedge", profile: "sim", atomic_multi_write_preserved: true)),
    true, false
)
expect(bad_res.trace_formal_code).to_equal("TRACE-FORMAL")
expect(bad_res.eval_v1.uncovered_writers).to_contain("queue_ctrl_force_abort_reset_v1")
expect(bad_res.four_way.model_checked).to_equal("passed")
expect(bad_res.four_way.assertion_emitted).to_equal("uncovered")

val covered_ev = SourceBindingEvidenceV1(
    ..uncovered_ev,
    bound_writers: ["queue_ctrl_reset_v1", "queue_ctrl_force_abort_reset_v1"]
)
val good_res = evaluate_property_binding_v2(prop, covered_ev, PropertyClassV2.StateInvariant, None, true, true)
expect(good_res.trace_formal_code).to_equal("")
expect(good_res.four_way.theorem_proved).to_equal("proved")
expect(good_res.four_way.assertion_emitted).to_equal("emitted")
expect(good_res.four_way.assertion_exercised).to_equal("exercised")
```

</details>

#### skips doc scanning completely on unrelated warm source builds (J13)

- verify zero doc scan cost on unrelated warm build
   - Expected: warm.exit_code equals `0`
   - Expected: warm.docs_opened equals `0`
   - Expected: warm.processes_spawned equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("verify zero doc scan cost on unrelated warm build")
val table = trace_default_prefix_table_v1()
val idx = _pilot_index()
val warm = trace_enforce_eval_delta_v1(table, idx, [], TraceEnforceDeltaV1(
    snapshot_id: "rev:2", base_snapshot_id: "rev:1",
    added_paths: [], modified_paths: ["src/compiler/50.mir/mir_lowering_stmts.spl"],
    deleted_paths: [], renamed_pairs: [], policy_or_schema_changed: false
), false)
expect(warm.exit_code).to_equal(0)
expect(warm.fast_path_skipped).to_be(true)
expect(warm.docs_opened).to_equal(0)
expect(warm.processes_spawned).to_equal(0)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 5 |
| Active scenarios | 5 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


## Related Documentation

- **Requirements:** `doc/04_architecture/caret_suite_traceability_proposal_2026-12-05.md`
- **Plan:** `doc/03_plan/sys_test/caret_traceability_enforce_and_view.md`
- **Design:** `doc/05_design/infra/traceability_enforcement_v2.md`
- **Research:** `doc/04_architecture/caret_suite_traceability_proposal_2026-12-05.md`


</details>
