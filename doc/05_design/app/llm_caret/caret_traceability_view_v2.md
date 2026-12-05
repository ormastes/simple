# Detail Design: Caret Traceability View v2

**Date:** 2026-12-05
**Status:** Design Proposed (Remade for Carbon Parallel Delivery)
**Baseline Branch:** `release/1.0.0` (`f289027dc`, synced from `70539ada9444`)
**Primary Decision Authority:** [caret_suite_traceability_proposal_2026-12-05.md](../../04_architecture/caret_suite_traceability_proposal_2026-12-05.md)
**Related Authorities (Preserved):**
- [caret_workbench_ui.md](./caret_workbench_ui.md)
- [traceability_cli_sdn_v1.md](../traceability_cli_sdn_v1.md)
- [traceability_enforcement_v2.md](../infra/traceability_enforcement_v2.md)
**UI Mockups:**
- TUI Mockups: [caret_traceability_view_tui.md](./caret_traceability_view_tui.md)
- GUI Mockups: [caret_traceability_view_gui.md](./caret_traceability_view_gui.md)
**Carbon Agent Plan:** [caret_traceability_enforce_and_view_carbon.md](../../03_plan/agent_tasks/caret_traceability_enforce_and_view_carbon.md)

---

## 1. Purpose & Existing `release/1.0.0` Seams

Caret Traceability View answers three reviewer questions inside the existing Caret Workbench (`GUI` and `TUI`) and `Slop` using **one shared selection state** and **one shared query verdict**:

1. **Why does this behavior exist?** (Draft -> Research/PDF Clause -> Concrete REQ -> AC)
2. **Which code and public interfaces implement it?** (ADR -> Design -> Symbols/State Writers -> MDSOC Feature x Layer)
3. **What evidence verifies it on this revision and target?** (SSpec Acceptance -> Unit Branch/Range -> Integration Public Surface -> RTL/Formal -> BugDB Recurrence)

### 1.1 Inspected Code Anchors Extended

| Component | Existing Module on `release/1.0.0` | Current Behavior | v2 Extension |
|---|---|---|---|
| Workbench extension | [caret_workbench_ext.spl](../../../src/lib/editor/extensions/builtin/caret_workbench_ext.spl) | Contributes `caret.agents` container, `trace.explorer` (`trace.explorer_provider`), and `builtin://trace.explorer.screen.sdn`. | Add commands `trace.open_evidence`, `trace.pin_revision`, `trace.repair_artifact`, and `trace.inspect_attempt` routed through shared command dispatcher. |
| IDE trace host | [trace_view_host.spl](../../../src/app/editor/trace_view_host.spl) | `view_host_load_input()` loads worktree requirements with `quals: []` (structural only) and `TraceViewInput` checks `source_present` & `expected_generation`. | Wire `view_host_load_input_for_selection(selection)` to TestDB (`query_evidence_testdb_v1.spl`), BugDB (`defect_lifecycle_v1.spl`), Coverage (`TraceCoverageRecordV1`), and Formal (`SpipePropertyReportV1`). |
| TUI workbench | [tui_layout.spl](../../../src/app/llm_caret/workbench/tui_layout.spl), `tui_view.spl` | Full mode (`>= 100x24`): left column (`roster`, `details`, `composer`), right (`active`, `previews`), bottom `status`. Compact (`80x24`): `Session \| Agents \| Compose`. | Add `[Agents \| Trace]` tab state in left column, `[Session \| Evidence]` workspace switch on right, and `Trace` / `Evidence` views in `CompactView`. |
| GUI workbench | [gui_page.spl](../../../src/app/llm_caret/workbench/gui_page.spl), `gui_layout.spl` | Uses `_wb_escape`, `SessionLookup` (explicit `Option<SessionView>` workaround), icon+text+color status, `"Unavailable"`/`"Not reported"` rule, read-only preview cards. | Extend with Trace tree, Evidence workspace, Feature Lifecycle table, Requirement Inspector, MDSOC overlay grid, Timeline/Formal drawer, and Bug Review panel while preserving `SessionLookup` safety. |
| Requirement vs Scenario Matrix | [query_matrix_v1.spl](../../../src/lib/common/traceability/query_matrix_v1.spl), [query_scenario_matrix_v1.spl](../../../src/app/traceability/query_scenario_matrix_v1.spl) | `TraceMatrixResultV1` counts **requirements** per `(row, col)`; `ScenarioMatrixProjectionV1` counts **executed modules** per `(feature, layer)` for an attempt. | Display both with **explicit distinct denominators** — never merge requirement counts and module hit counts into one percentage. |
| Defect lifecycle | [defect_lifecycle_v1.spl](../../../src/app/slop/defect_lifecycle_v1.spl) | `DefectLifecycleLedgerV1` links findings -> `affected_scenarios` -> `validation_attempt_id` -> `recurrence_count` -> `reopened`. | Expose BugDB + `DefectLifecycleLedgerV1` projection to both Caret Evidence pane and `simple trace` queries. |
| CLI & MCP parity | [query_cmds_main_v1.spl](../../../src/app/traceability/query_cmds_main_v1.spl), [main_lazy_trace_tools.spl](../../../src/app/mcp/main_lazy_trace_tools.spl) | Both run `trace_cmd_execute_v1`; MCP also exposes `simple_test_query`. | Add `trace_selection_query_v2` in `app.traceability` so GUI, TUI, Slop, CLI, and MCP render identical IDs, counts, provenance, and missing items. |

---

## 2. Shared Selection & Generation State Machine (`TraceSelectionV1`)

All surfaces (Caret GUI, Caret TUI, Slop, SPipe links, and MCP `simple_trace`) bind to one canonical `TraceSelectionV1` value stored in `std.common.traceability`:

```simple
pub enum TraceRevisionPinModeV1:
    FollowAgentWorktree           # updates when selected agent/worktree changes
    PinnedSnapshot                # stays locked on (snapshot_id, graph_generation_id)

pub struct TraceSelectionFilterV1:
    feature_key: text             # "" = all registered features (paged)
    target_profile: text          # "" = default host profile
    only_gaps: bool
    show_inferred_edges: bool

pub struct TraceSelectionFrameV1:
    entity_id: text
    entity_kind: TraceNodeKind
    snapshot_id: text
    attempt_id: text?
    step_index: i64?
    filters: TraceSelectionFilterV1

pub struct TraceSelectionV1:
    repository_id: text
    snapshot_id: text
    graph_generation_id: text
    entity_id: text
    entity_kind: TraceNodeKind
    worktree_or_agent_id: text
    pin_mode: TraceRevisionPinModeV1
    attempt_id: text?
    step_index: i64?
    target_profile: text
    filters: TraceSelectionFilterV1
    back_stack: [TraceSelectionFrameV1]
```

### 2.1 Concurrency, Staleness, and Missing-Source Invariants

1. **Late / Old-Revision Attempt Arrival:**
   - When a TestDB / formal / CI run completes for `(attempt_snapshot_id, attempt_agent_id)` that differs from `(selection.snapshot_id, selection.worktree_or_agent_id)` (or when `pin_mode == PinnedSnapshot` and `attempt_snapshot_id != selection.snapshot_id`):
   - **Rule:** Persist the arriving attempt into the Attempt History index ONLY. Do **NOT** mutate `selection.snapshot_id`, `selection.attempt_id`, or the active Evidence view. Surface a non-intrusive history badge (`"New attempt recorded on <rev>; pinned view preserved"`).
2. **Atomic Generation Swap & Refresh Failure:**
   - A background graph refresh builds a complete `TraceGraph` generation in memory and swaps `graph_generation_id` atomically.
   - If a refresh fails or is cancelled, Caret retains the last complete generation with an explicit `STALE (showing gen <id>; refresh failed: <reason>)` banner — never a half-populated tree.
3. **Pinned Source Verification (`trace_source_blobs_present`):**
   - Historical sources are read from the selected `snapshot_id` (git blob / SCV snapshot), not silently from the current dirty worktree when pinned to a past commit.
   - Missing or hash-mismatched blobs render `TraceViewState.SourceMissing` with the expected `(path, blob_id)` and a recovery action.
4. **Pagination Completeness:**
   - Every scoped tree, matrix, and list carries `TracePageCompletenessV1` (`Complete` vs `Partial`) + `next_cursor`. Partial pages display an explicit `"Partial page (showing N of M / cursor=...)"` footer and never claim `100%` completeness.

---

## 3. Eight Core Surfaces (Data Contract & Interaction)

### Surface 1: Left Control Column — `[Agents | Trace]`
- **Top mode switcher:** `Agents` | `Trace` (shared across TUI & GUI).
- **Scope strip:** Active worktree/agent selector + `[Follow | Pin <rev>]` toggle + namespace completeness indicator (`Registered: K features | Page: Complete/Partial`).
- **Trace Tree:** Collapsible feature nodes expanding into 8 deterministic child buckets:
  1. `Drafts` (`DraftRequirement`)
  2. `Research & Clauses` (`ResearchFinding` + `ExternalClauseProvenanceV1`)
  3. `Requirements & ACs` (`Requirement` -> `AcceptanceCriterion`)
  4. `Architecture & Design` (`ArchitectureDecision`, `DesignDoc`, MDSOC `Component`/`Layer`)
  5. `Acceptance SSpecs & Manuals` (`AcceptanceSpec`, `GeneratedManual`)
  6. `Unit / Integration / RTL` (`UnitSpec`, `IntegrationSpec`, `RtlSpec`)
  7. `Bugs & Findings` (`BugRecord`, `DefectLifecycleEntryV1`)
  8. `Formal Models & Writers` (`FormalModel`, bound state writers)
- Clicking any node updates `TraceSelectionV1.entity_id` and opens the Evidence tab on the right (while `Session` remains one keystroke/click away).

### Surface 2: Right Workspace — `[Session | Evidence]`
- Preserves the live `smux` active agent **Session** tab untouched.
- Adds **Evidence** tab displaying the projection for the active `TraceSelectionV1`.
- **Back Navigation:** Pushing a drill-down frame onto `back_stack` and pressing `Back` restores the exact prior `(entity_id, snapshot_id, attempt_id, step_index, filters)`.
- **Inline Repair Actions:** Any `TRACE-*` diagnostic renders an actionable button/command:
  - `TRACE-PATH` -> `Open Existing Owner (<path>#<anchor>)` or `Run spipe artifact ensure`
  - `TRACE-EVIDENCE` -> `Run Applicable Suite (<exact command>)`
  - `TRACE-FORMAL` -> `Jump to Uncovered State Writer (<path>:<line>)`

### Surface 3: Feature Lifecycle Table
One feature per row with **8 explicit metric columns** (every cell renders `numerator/denominator (target) [unknown=U]`; missing inventory renders `"Unknown"` — never `"0"`):
1. `Approved REQs`
2. `Specified ACs`
3. `Passed Acceptance`
4. `Unit Branch / Value`
5. `Public Integration Contracts`
6. `Open Bugs`
7. `Formal Proof Obligations`
8. `Last Eligible Revision`

### Surface 4: Requirement Inspector
- **Upstream Panel:** Linked `DraftRequirement` (showing original intent vs narrowed/split promises), `ResearchFinding` nodes (including rejected alternatives), and `ExternalClauseProvenanceV1` (PDF edition, digest, clause ID, page, extraction strength).
- **Downstream Panel:** Linked `AcceptanceSpec` scenarios, `ArchitectureDecision`, `DesignDoc`, implementing symbols/ports/writers, `TraceCoverageRecordV1` gaps, and `BugRecord` / `DefectLifecycleEntryV1` entries.
- **Edge Provenance:** Selecting any relationship edge displays `confidence` (`Declared` | `Extracted` | `Inferred`), `extraction_rule_id`, `authority_id`, `source_path:span`, and `revision_id`.
- **Bounded Navigation:** Forward/reverse graph steps bounded by `TraceNodeLimitV1` / `TracePageLimitV1` with explicit continuation cursor.

### Surface 5: Scenario -> MDSOC Matrix
- **Axes:** Feature × Layer table for one selected `attempt_id` (`ScenarioMatrixProjectionV1`), keeping `TraceMatrixResultV1` (requirement denominator) visibly separate from `ScenarioMatrixProjectionV1` (executed module hits).
- **5 Independent Overlays per Cell** (each rendered with distinct icon + text label, never color alone):
  1. `Declared` (`[D]`)
  2. `Changed` (`[Δ]`)
  3. `Observed` (`[●]`)
  4. `Failed-Check` (`[✗]`)
  5. `Arch-Violation` (`[!]`)
- **Canonical Deduplication:** When two features execute or share one canonical `module_id`, both cells link to that canonical module, while the aggregate `unique_executed_ids` count includes it **once**.
- **Step Attribution:** Selecting a `step_index` in the Timeline filters/highlights **only** module hits attributable to that step.

### Surface 6: Timeline & Formal Details
- **Ordered Given/When/Then Transitions:** Displays step index, transition text, expected vs observed output, assertions, and runtime capture status.
- **Capture Completeness Distinction (Mandatory):**
  - `CaptureOff` -> `"Capture disabled — hits not collected"`
  - `Partial` -> `"Partial capture — N hits recorded; completeness incomplete"`
  - `Complete` with 0 hits -> `"No hit within complete capture"`
- **Independent Formal Statuses:** Displays `model_checked`, `theorem_proved`, `assertion_emitted`, and `assertion_exercised` separately from scenario pass/fail, with counterexample replay traces and uncovered writer diagnostics (`TRACE-FORMAL`) linked to source lines.

### Surface 7: Bug & Change Review
- Starting from a changed `module_id` or `BugRecord`:
  - Shows `query_reverse_module_impact_v1` affected public interfaces and scenarios.
  - Clearly tags **Inferred impact** (`TraceEdgeConfidenceV2.Inferred`) separately from **Observed runtime hits** (`Executed`).
  - Displays BugDB history: prior `fix_revision`, `validation_attempt_id`, `recurrence_count`, `reopened` flag, and preventive regression test ID — surfacing when a counterexample reproduces an already-closed bug from its affected AC.

### Surface 8: CLI / MCP / SPipe Parity
- `simple trace list|show|refs|missing|matrix|links|explain|diff|report|audit` and MCP `simple_trace` / `simple_test_query` call the exact same pure query functions in `std.common.traceability` and `app.traceability`.
- Machine output defaults to **SDN**; human tables render from the SDN result; **no client computes its own verification verdict**.

---

## 4. Carbon DOD Rendering & Performance Contracts

- **Integer-indexed view projection:** `TraceExplorerModelV2` flattens visible tree rows and matrix cells into dense indexed slices (`[TraceTreeRowV2]`, `[TraceMatrixCellViewV2]`) keyed by integer indices rather than scanning the full graph on cursor move or tab switch.
- **Bounded neighbourhood:** Detail queries cap traversal at `limit <= 200` (default `100`) with explicit `TraceCursorV1`.
- **No synchronous heavy IO on UI thread:** Snapshot reads, blob verification (`file_read_regular_no_follow_bounded`), and TestDB queries run through cancellable snapshot requests; switching selection cancels stale source-preview reads cleanly.
- **Workaround preservation:** GUI HTML projection continues using explicit lookup structs (like `SessionLookup` in `gui_page.spl`) where generic `Option<Struct>` compiler resolution issues remain active, until the underlying compiler fix is verified.
