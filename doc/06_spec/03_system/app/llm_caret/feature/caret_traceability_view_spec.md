# Caret Traceability View End-to-End Journeys

> Verifies shared selection, upstream/downstream navigation, per-backend public-surface

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 2 | 2 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Caret Traceability View End-to-End Journeys

Verifies shared selection, upstream/downstream navigation, per-backend public-surface

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Requirements | doc/04_architecture/caret_suite_traceability_proposal_2026-12-05.md |
| Plan | doc/03_plan/sys_test/caret_traceability_enforce_and_view.md |
| Design | doc/05_design/app/llm_caret/caret_traceability_view_v2.md |
| Research | doc/04_architecture/caret_suite_traceability_proposal_2026-12-05.md |
| Source | `test/03_system/app/llm_caret/feature/caret_traceability_view_spec.spl` |
| Updated | 2026-12-05 |
| Generator | `simple spipe-docgen` (Simple) |

Verifies shared selection, upstream/downstream navigation, per-backend public-surface
denominators, MDSOC overlays with canonical module deduplication, FSM state/pair
coverage, late-attempt isolation, and BugDB regression recurrence across Caret TUI,
GUI, Slop, and IDE host.

## Scenarios

### Caret Traceability View system journeys

#### navigates REQ -> Draft/Research and preserves selection stack across TUI & GUI (J05, J08)

- select requirement in caret and trace back to draft and research
   - Expected: sel.entity_id equals `D1`
   - Expected: sel.entity_id equals `REQ-QUEUE-0042`
   - Expected: linux_cov.eligible_denominator equals `3`
   - Expected: freebsd_cov.eligible_denominator equals `2`
   - Expected: trace_coverage_status_v1(linux_cov) equals `TraceCoverageStatusV1.Gap`
   - Expected: trace_coverage_status_v1(freebsd_cov) equals `TraceCoverageStatusV1.Met`


<details>
<summary>Executable SSpec</summary>

Runnable source: 27 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("select requirement in caret and trace back to draft and research")
var sel = trace_selection_new_v1("simple", "rev:f289", "g-019", "REQ-QUEUE-0042", TraceNodeKind.Requirement, "agt-1")
sel = trace_selection_push_frame_v1(sel, "D1", TraceNodeKind.Research, None, None)
expect(sel.entity_id).to_equal("D1")
sel = trace_selection_pop_frame_v1(sel)
expect(sel.entity_id).to_equal("REQ-QUEUE-0042")

val linux_cov = trace_public_surface_coverage_v1("linux", ["submit", "reset", "err_drain"], ["submit", "reset"], "rev:f289", TraceCaptureCompletenessV2.Complete)
val freebsd_cov = trace_public_surface_coverage_v1("freebsd", ["submit", "reset"], ["submit", "reset"], "rev:f289", TraceCaptureCompletenessV2.Complete)
expect(linux_cov.eligible_denominator).to_equal(3)
expect(freebsd_cov.eligible_denominator).to_equal(2)
expect(trace_coverage_status_v1(linux_cov)).to_equal(TraceCoverageStatusV1.Gap)
expect(trace_coverage_status_v1(freebsd_cov)).to_equal(TraceCoverageStatusV1.Met)

val fsm = trace_fsm_coverage_v1(2, 4, 3, 1, 4, "rev:f289", TraceCaptureCompletenessV2.Complete, "")
val bundle = view_host_input_for_selection_v2(
    sel, _view_graph("rev:f289"), [], [linux_cov, fsm.values_record, fsm.states_record, fsm.pairs_record],
    [], [], [], "", TracePageCompletenessV1.Complete, "", "."
)
val tui = render_tui_trace_workbench_v2(
    compute_layout(120, 24, CompactView.Trace, 1),
    TuiTraceInputV2(left_tab: WorkbenchLeftTab.Trace, right_tab: WorkbenchRightTab.Evidence, bundle: bundle, tree_rows: ["D1", "R1", "REQ-QUEUE-0042"], selected_row_idx: 2)
).join("\n")
val gui = render_gui_evidence_panel_v2(bundle)
expect(tui).to_contain("4/12")
expect(gui).to_contain("4/12")
expect(gui).to_contain("2/3")
```

</details>

#### displays MDSOC overlays, capture completeness, canonical dedup, late-run isolation, and BugDB recurrence (J06, J07, J10, J11)

- inspect mdsoc matrix overlays and capture completeness in caret
   - Expected: sel.snapshot_id equals `rev:f289`
   - Expected: kept.len() equals `1`
   - Expected: slop_trace_dedup_executed_modules_v1(kept).len() equals `1`


<details>
<summary>Executable SSpec</summary>

Runnable source: 41 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("inspect mdsoc matrix overlays and capture completeness in caret")
var sel = trace_selection_new_v1("simple", "rev:f289", "g-019", "S2", TraceNodeKind.TestCase, "agt-1")
sel.pin_mode = TraceRevisionPinModeV1.PinnedSnapshot
sel = trace_selection_switch_agent_v1(sel, "agt-2", "rev:stale")
expect(sel.snapshot_id).to_equal("rev:f289")

val shared = MatrixModuleEntryV1(canonical_id: "mod:ring_v1", title: "ring", declared: true, changed: true, executed: true, arch_violation: false, failed_check: false, source_locator: "ring.spl")
val mat_cur = ScenarioMatrixProjectionV1(
    scenario_id: "S2", attempt_id: "att-41", revision_id: "rev:f289",
    backend: "interp", target: "linux", capture_completeness: TraceCaptureCompletenessV1.NotCollected,
    test_outcome: "pass", formal_status: "passed",
    features: ["queue_ctrl", "cmd_sched"], layers: ["00.common"],
    cells: [
        FeatureLayerCellV1(feature_id: "queue_ctrl", layer_id: "00.common", hit_status: CellHitStatusV1.NotCollected, modules: [shared]),
        FeatureLayerCellV1(feature_id: "cmd_sched", layer_id: "00.common", hit_status: CellHitStatusV1.NotCollected, modules: [shared])
    ],
    unique_executed_ids: ["mod:ring_v1"], transitions: [], page_complete: false, diagnostics: []
)
val mat_old = ScenarioMatrixProjectionV1(..mat_cur, attempt_id: "att-09", revision_id: "rev:old")
val kept = slop_trace_filter_attempts_for_selection_v1(sel, [mat_old, mat_cur], "agt-2")
expect(kept.len()).to_equal(1)
expect(slop_trace_dedup_executed_modules_v1(kept).len()).to_equal(1)

var ledger = DefectLifecycleLedgerV1.new()
ledger = ledger.record_finding("BUG-Q1", "R-INV", DefectClassV1.FormalGap, "mod:ring_v1", "queue-ctrl", "ctrl.spl:72", "uncovered reset", [])
ledger = ledger.resolve_with_disposition("BUG-Q1", FindingDispositionV1.BehaviorCorrection, "sha256:fix1", "att-20", "pass", "S2", true, true)
ledger = ledger.record_finding("BUG-Q1", "R-INV", DefectClassV1.FormalGap, "mod:ring_v1", "queue-ctrl", "ctrl.spl:72", "reopened regression", [])

val bundle = view_host_input_for_selection_v2(
    sel, _view_graph("rev:f289"), [], [], kept,
    slop_defect_entries_to_trace_summaries_v1(ledger.entries), [],
    "", TracePageCompletenessV1.Partial, "offset:50", "."
)
val host_out = view_host_render_evidence_lines_v2(bundle).join("\n")
val sidebar = render_gui_trace_sidebar_v2(bundle, ["S2"])
val panel = render_gui_evidence_panel_v2(bundle)
expect(host_out).to_contain("PARTIAL_PAGE cursor=offset:50")
expect(host_out).to_contain("defects_reopened: 1 (recurrences=1)")
expect(sidebar).to_contain("Partial (offset:50)")
expect(panel).to_contain("not_collected")
expect(panel).to_contain("data-unique-modules='1'")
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


## Related Documentation

- **Requirements:** `doc/04_architecture/caret_suite_traceability_proposal_2026-12-05.md`
- **Plan:** `doc/03_plan/sys_test/caret_traceability_enforce_and_view.md`
- **Design:** `doc/05_design/app/llm_caret/caret_traceability_view_v2.md`
- **Research:** `doc/04_architecture/caret_suite_traceability_proposal_2026-12-05.md`


</details>
