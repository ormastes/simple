<!-- codex-design -->
# Agent Tasks: Caret Traceability Enforcement & View (Carbon Parallel Lanes)

**Status:** Wave 0 Ready / Contracts Defined (2026-12-05)
**Base Branch:** `release/1.0.0` (`f289027dc`)
**Proposal Authority:** [caret_suite_traceability_proposal_2026-12-05.md](../../04_architecture/caret_suite_traceability_proposal_2026-12-05.md)
**Detail Designs:**
- Enforcement: [traceability_enforcement_v2.md](../../05_design/infra/traceability_enforcement_v2.md)
- Caret View Core: [caret_traceability_view_v2.md](../../05_design/app/llm_caret/caret_traceability_view_v2.md)
- TUI Mockups: [caret_traceability_view_tui.md](../../05_design/app/llm_caret/caret_traceability_view_tui.md)
- GUI Mockups: [caret_traceability_view_gui.md](../../05_design/app/llm_caret/caret_traceability_view_gui.md)
**System Test Plan:** [caret_traceability_enforce_and_view.md](../sys_test/caret_traceability_enforce_and_view.md)

---

## 1. Carbon DOD & Delivery Principles

1. **Pilot-First Vertical Slice:** Qualify **one complete pilot feature** (`queue_ctrl` — small queue/controller with public command, reset path, and 3-state FSM) end-to-end across Caret GUI/TUI, SPipe, SCV, CI, coverage, and Lean/TLC/MIR invariants before repository-wide indexing.
2. **Table-Driven Zero-Scan Enforcement:** Pure-common Carbon DOD kernel (`src/lib/common/traceability/enforce/`, `simple_common` pack) uses sorted prefix tables (`TracePrefixTableV1`) and CSR reverse-dependency indexes. Unrelated warm builds perform **0 doc reads** and spawn **0 extra processes**.
3. **Single Query & Verdict Owner:** GUI, TUI, Slop, CLI, MCP (`simple_trace`), SCV, and CI consume the exact same pure query and diagnostic contracts (`TRACE-PATH`, `TRACE-ID`, `TRACE-REF`, `TRACE-STAGE`, `TRACE-EVIDENCE`, `TRACE-FORMAL`).
4. **Carbon Versioned Lib Pack Discipline:** Any public surface change in `src/lib/common` (`simple_common`) or `src/compiler/*` (`compiler_front`, `compiler_mir`) bumps `config/build/carbon_lib_packs.sdn` and passes `sh scripts/build/build-carbon-libs.shs --check-versions --base origin/release/1.0.0`.
5. **Honest Evidence & Capture Semantics:** Keep requirement matrix vs scenario->MDSOC denominators distinct; distinguish `CaptureOff`, `Partial`, and `NoHitWithinCompleteCapture`; generated manuals earn zero independent acceptance credit.

---

## 2. Coordination Rules, Stop Guard & Sidecar Policy

- **Isolated worktrees:** Every lane works in `/tmp/trc-<lane>` on `work/trace-<lane>-20261205` branched from fresh `origin/release/1.0.0`, targeting PR `--base release/1.0.0`. Never touch `/home/yoon/dev/simple`.
- **Ownership tags:** `trace-caret:<wave>:<lane>`. Zero overlapping file edits across parallel lanes within any wave.
- **Merge owner:** Root coordinator owns wave gating, Carbon version bumps, PR merge ordering, and cross-lane integration verification.
- **Final independent reviewer:** Highest-capability reviewer verifies exact diffs, `sh scripts/audit/direct-env-runtime-guard.shs --working/--staged`, `find doc/06_spec -name '*_spec.spl' | wc -l == 0`, `build-carbon-libs.shs --check-versions`, incremental == full audit equality, and warm-build benchmarks.
- **Lower-model sidecar policy:**
  - **`N/A`** for Wave 0 contract freezes, Wave 2 SCV/CI trust boundaries (`BASE`-only policy checks), and Wave 4 MIR/formal soundness (`scenario_property_binding_v1.spl`, `formal_receipt.spl`).
  - **Optional** (e.g., Codex Spark / Claude Haiku / Claude Sonnet) for Wave 1 fixture scaffolding or Wave 3 UI layout helpers ONLY after Wave 0 freezes shared interfaces, and ONLY accepted after root highest-capability review.
- **Stop guard:** Max **6** verify/fix cycles total (max **3** per lane). Each retry must change code or produce new evidence; never re-run already-passing suites on a loop.

---

## 3. Wave 0 Frozen Shared Interfaces & SSpec Contracts

Before Wave 1 parallel fan-out starts, `TRC-W0` freezes these exact symbols in `src/lib/common/traceability/`:

1. **Types & Enums (`model_v2.spl`, `enforce_types_v1.spl`, `selection_v1.spl`, `coverage_v1.spl`):**
   - `TraceLifecycleStageV2`, `TraceArtifactKindV2`, `TraceArtifactRecordV2`, `TraceEdgeConfidenceV2`, `TraceRelationshipV2`
   - `TraceTestLevelV2`, `TraceObligationV2`, `TraceExclusionV2`, `TraceCaptureCompletenessV2`, `TraceAttemptV2`
   - `ClauseExtractionStrengthV1`, `ExternalClauseProvenanceV1`, `GeneratedManualBindingV1`
   - `TraceArtifactEnsureRequestV1`, `TraceArtifactEnsureResultV1`
   - `TraceEnforceDeltaV1`, `TraceEnforceCacheKeyV1`, `TraceEnforceVerdictV1`
   - `TraceCoverageRecordV1`, `PropertyClassV2`
   - `TraceRevisionPinModeV1`, `TraceSelectionFilterV1`, `TraceSelectionFrameV1`, `TraceSelectionV1`
2. **Pure Functions (`enforce/` & `selection_v1.spl`):**
   - `trace_prefix_classify_v1(table, path)`
   - `trace_enforce_eval_delta_v1(index, baseline, delta)`
   - `trace_enforce_cache_key_v1(snapshot, policy_ver, registry_ver, digests, parent_gen)`
   - `trace_selection_push_frame_v1(sel, entity_id, kind)` / `trace_selection_pop_frame_v1(sel)`
   - `trace_coverage_format_v1(rec)`
3. **Frozen SSpec `step("...")` & Fail-Fast Helpers:**
   - Steps:
     - `"select requirement in caret and trace back to draft and research"`
     - `"govern concurrent spipe artifact creation and reject ad hoc file"`
     - `"validate external pdf clause provenance and generated manual digest"`
     - `"enforce dangling reference and missing evidence in scv and ci"`
     - `"inspect mdsoc matrix overlays and capture completeness in caret"`
     - `"reject uncovered state writer in pilot queue controller fsm"`
     - `"verify zero doc scan cost on unrelated warm build"`
   - Unimplemented SSpec setup/oracle helpers MUST call `fail("traceability pilot oracle not implemented")` (never silent pass).

---

## 4. Parallel Carbon Waves & Exclusive File-Ownership Matrix

### Wave 0 — Baseline, Pilot Inventory & Frozen Contracts

| Lane ID | Focus | Exclusive Owned Files | Lower-Model Sidecars | Verification Gate |
|---|---|---|---|---|
| `TRC-W0` | Pilot baseline (`queue_ctrl`), read-only `feature_db.sdn` import mapping, warm-build baseline, frozen v2 common contracts, `carbon_lib_packs.sdn` bump | `src/lib/common/traceability/model_v2.spl`, `src/lib/common/traceability/enforce_types_v1.spl`, `src/lib/common/traceability/selection_v1.spl`, `src/lib/common/traceability/coverage_v1.spl`, `src/lib/common/traceability/__init__.spl`, `config/build/carbon_lib_packs.sdn`, `config/traceability/policy.sdn`, `config/traceability/namespaces.sdn`, `config/traceability/legacy_baseline.sdn`, `doc/08_tracking/trace/features/queue_ctrl_pilot.sdn`, `test/01_unit/lib/common/traceability/model_v2_spec.spl` | `N/A` | `model_v2_spec.spl` + existing `traceability` unit specs pass; `build-carbon-libs.shs --check-versions` passes; reproducible pilot inventory SDN emitted. |

### Wave 1 — Govern Creation & Registry Scope (Parallel After `TRC-W0` Merges)

| Lane ID | Focus | Exclusive Owned Files | Lower-Model Sidecars | Verification Gate |
|---|---|---|---|---|
| `TRC-L1A` | `spipe artifact ensure`, atomic/leased/provisional ID allocator, aliases & tombstones | `src/app/spipe/artifact_ensure/main.spl`, `src/app/spipe/artifact_ensure/allocator_v1.spl`, `src/app/spipe/artifact_ensure/registry_store_v1.spl`, `src/app/spipe/main.spl`, `test/01_unit/app/spipe/artifact_ensure_spec.spl` | Optional for fixture cases after W0 freeze | Two concurrent requests for same key return single canonical ID; offline provisional IDs settle without collision; retired IDs never recycled. |
| `TRC-L1B` | Carbon DOD pure-common enforcement kernel (`prefix_table`, `registry_index`, `delta_eval`, `cache_key`, `diagnostics`) | `src/lib/common/traceability/enforce/prefix_table_v1.spl`, `src/lib/common/traceability/enforce/registry_index_v1.spl`, `src/lib/common/traceability/enforce/delta_eval_v1.spl`, `src/lib/common/traceability/enforce/cache_key_v1.spl`, `src/lib/common/traceability/enforce/diagnostics_v1.spl`, `test/01_unit/lib/common/traceability/enforce_delta_spec.spl` | `N/A` | Zero-IO fast-path skips unrelated edits; emits exact `TRACE-PATH`/`ID`/`REF`/`STAGE`; legacy baseline rejects only new/regressed debt. |
| `TRC-L1C` | Trusted namespace registry, paged snapshot scope (`query_scope_v1`), exact CI snapshot inventories, generalized PDF/manual provenance | `src/app/traceability/snapshot/query_scope_v1.spl`, `src/app/traceability/query_snapshot_v1.spl`, `src/app/traceability/snapshot/clause_provenance_v1.spl`, `src/app/traceability/snapshot/manual_roundtrip_v1.spl`, `test/01_unit/app/traceability/query_scope_paged_spec.spl` | Optional for PDF/manual fixture inputs | Removes 1-file hardcode cleanly; paged closure reports `Complete`/`Partial`; manual round-trip grants 0 acceptance credit; edition bump invalidates only dependent obligations. |

### Wave 2 — Enforce Landing in SCV, CI & Merge Queue (Parallel After Wave 1 Merges)

| Lane ID | Focus | Exclusive Owned Files | Lower-Model Sidecars | Verification Gate |
|---|---|---|---|---|
| `TRC-L2A` | SCV record/freeze enforcement adapter (staged bytes + native SCV delta without `.git`) | `src/app/scv/trace_enforce_adapter_v1.spl`, `src/app/scv/main.spl`, `test/02_integration/app/scv/trace_enforce_scv_spec.spl` | `N/A` | Blocks violations before SCV freeze; private preview marks `Incomplete` when index absent; works without `.git`. |
| `TRC-L2B` | Required PR CI + `merge_group` + exact-blob BASE-policy validator (`sparse-checkout` safe) | `scripts/check/trace-enforce-gate.shs`, `scripts/check-workspace-root-guard.shs`, `.github/workflows/required-gates.yml`, `test/01_unit/scripts/trace_enforce_gate_test.shs` | `N/A` | Raw push bypassing local hooks fails in CI (`exit 1`/`2`); `merge_group` catches cross-PR ID/path collisions; BASE policy rejects self-authorized PRs. |
| `TRC-L2C` | Warm-build benchmark harness & incremental == full audit equality verifier | `scripts/check/bench-trace-enforce-warm-build.shs`, `src/app/traceability/audit_equality_v1.spl`, `test/02_integration/app/traceability/incremental_full_equality_spec.spl` | `N/A` | Unrelated warm build records `0` added processes & `0` doc reads; incremental delta verdict equals cold full audit. |

### Wave 3 — Connect Caret View, Slop, CLI & MCP (Parallel After Wave 1 Merges; Integrates Wave 2 Diagnostics)

| Lane ID | Focus | Exclusive Owned Files | Lower-Model Sidecars | Verification Gate |
|---|---|---|---|---|
| `TRC-L3A` | Shared `TraceSelectionV1` service, TestDB/BugDB evidence wiring, CLI/MCP single-verdict parity | `src/app/editor/trace_view_host.spl`, `src/app/traceability/ide_view_provider.spl`, `src/app/traceability/ide_view_render.spl`, `src/app/traceability/query_cmds_main_v1.spl`, `src/app/mcp/main_lazy_trace_tools.spl`, `test/02_integration/app/traceability/caret_evidence_parity_spec.spl` | `N/A` | Identical IDs, counts, provenance, stale/missing-source banners across CLI, MCP, and IDE host; late old-revision attempts never clobber pinned selection. |
| `TRC-L3B` | Caret TUI Trace & Evidence surfaces + `CompactView` extension + collision-free keys | `src/app/llm_caret/workbench/tui_layout.spl`, `src/app/llm_caret/workbench/tui_view.spl`, `src/app/llm_caret/workbench/tui_trace_view.spl`, `test/01_unit/app/llm_caret/tui_trace_view_spec.spl` | Optional for box-drawing fixture helpers | Renders wide (`>=100x24`) & compact (`80x24`) Trace/Evidence views with TUI captures; zero key collisions with `smux` `Ctrl+B`. |
| `TRC-L3C` | Caret GUI Trace & Evidence surfaces + extension manifest + Slop shared view bindings | `src/app/llm_caret/workbench/gui_page.spl`, `src/app/llm_caret/workbench/gui_layout.spl`, `src/app/llm_caret/workbench/gui_trace_view.spl`, `src/lib/editor/extensions/builtin/caret_workbench_ext.spl`, `src/app/slop/trace_bridge_v1.spl`, `test/01_unit/app/llm_caret/gui_trace_view_spec.spl` | Optional for HTML card render tests | Preserves `_wb_escape` & `SessionLookup`; renders all 8 surfaces; keeps separate REQ vs MDSOC denominators; read-only previews. |

### Wave 4 — Coverage Engine, Formal Bindings & Pilot Qualification (Parallel After Wave 2 & Wave 3 Merge)

| Lane ID | Focus | Exclusive Owned Files | Lower-Model Sidecars | Verification Gate |
|---|---|---|---|---|
| `TRC-L4A` | 6-level coverage inventory/target calculator + TestDB receipt binding + RTL/VHDL state×input | `src/lib/common/traceability/coverage_eval_v1.spl`, `src/app/traceability/coverage_collector_v1.spl`, `src/app/test_runner_new/coverage_receipt_v1.spl`, `test/01_unit/lib/common/traceability/coverage_eval_v1_spec.spl` | `N/A` | Missing inventory = `Unknown`; 2-bit×3-state FSM reports `4/4`, `1/3`, `4/12`; backend API change updates only that target's denominator. |
| `TRC-L4B` | Lean/TLA+/VHDL property classification, MIR invariant generation, premise discharge, pilot `queue_ctrl` FSM + End-to-End SPipe Suite | `src/compiler/50.mir/scenario_property_binding_v1.spl`, `src/compiler/00.common/assurance/formal_receipt.spl`, `src/app/queue_ctrl_pilot/**`, `test/03_system/app/llm_caret/feature/caret_traceability_view_spec.spl`, `test/03_system/app/traceability/feature/traceability_enforcement_spec.spl`, `doc/06_spec/03_system/app/llm_caret/feature/caret_traceability_view_spec.md`, `doc/06_spec/03_system/app/traceability/feature/traceability_enforcement_spec.md` | `N/A` | Uncovered reset/state writer triggers `TRACE-FORMAL` in Caret & CI even when functional tests pass; corrected candidate qualifies all 13 journeys + generated manuals. |

### Wave 5 — Repository Expansion, Scale Benchmark & Release Qualification (After Wave 4 Merges)

| Lane ID | Focus | Exclusive Owned Files | Lower-Model Sidecars | Verification Gate |
|---|---|---|---|---|
| `TRC-W5` | Register remaining feature namespaces incrementally, run repo-scale incremental == full audit, synchronize guides & skills | `config/traceability/namespaces.sdn`, `doc/07_guide/infra/traceability_enforcement.md`, `.agents/skills/**`, `.claude/skills/**`, `.codex/skills/**`, `doc/08_tracking/trace/pilot_qualification_receipt.sdn` | `N/A` | Incremental == full audit across repository; warm-build & CI `< 60s` fast-lane budgets pass; all docs/skills consistent. |

---

## 5. Merge Order & Mandatory Per-PR Verification Gates

1. **Strict Merge Order:** `TRC-W0` -> Wave 1 (`TRC-L1A`, `TRC-L1B`, `TRC-L1C`) -> Wave 2 (`TRC-L2A`, `TRC-L2B`, `TRC-L2C`) & Wave 3 (`TRC-L3A`, `TRC-L3B`, `TRC-L3C`) -> Wave 4 (`TRC-L4A`, `TRC-L4B`) -> Wave 5 (`TRC-W5`).
2. **Mandatory Checks Before Every PR Merge (`--base release/1.0.0`):**
   - `bin/simple test <touched specs> --mode=interpreter` (and compiled/JIT checks for compiler/MIR changes).
   - `sh scripts/build/build-carbon-libs.shs --check-versions --base origin/release/1.0.0`.
   - `sh scripts/audit/direct-env-runtime-guard.shs --working` and `--staged`.
   - `find doc/06_spec -name '*_spec.spl' | wc -l` MUST output `0`.
   - For Wave 2+: `sh scripts/check/trace-enforce-gate.shs` and `sh scripts/check/bench-trace-enforce-warm-build.shs` pass.
   - Zero `pass_todo`, zero `expect(true).to_equal(true)`, and generated `doc/06_spec/...` manuals verified readable without opening source specs.
