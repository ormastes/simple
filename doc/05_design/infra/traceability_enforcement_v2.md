# Detail Design: Traceability Enforcement v2 (Carbon DOD)

**Date:** 2026-12-05
**Status:** Design Proposed (Remade for Carbon Parallel Delivery)
**Baseline Branch:** `release/1.0.0` (`f289027dc`, synced from `70539ada9444`)
**Primary Decision Authority:** [caret_suite_traceability_proposal_2026-12-05.md](../../04_architecture/caret_suite_traceability_proposal_2026-12-05.md)
**Related Authorities (Preserved):**
- [traceability.md](../../04_architecture/infra/traceability.md)
- [spipe_complete_lifecycle.md](../../04_architecture/spipe_complete_lifecycle.md)
- [traceability_conventions_v1.md](./traceability_conventions_v1.md)
- [traceability_document_declarations_v1.md](./traceability_document_declarations_v1.md)
- [traceability_graph_codec_v1.md](./traceability_graph_codec_v1.md)
- [traceability_qualification_v1.md](./traceability_qualification_v1.md)
**Sibling Designs & Plans:**
- Caret View Core: [caret_traceability_view_v2.md](../app/llm_caret/caret_traceability_view_v2.md)
- Carbon Agent Plan: [caret_traceability_enforce_and_view_carbon.md](../../03_plan/agent_tasks/caret_traceability_enforce_and_view_carbon.md)
- System Test Plan: [caret_traceability_enforce_and_view.md](../../03_plan/sys_test/caret_traceability_enforce_and_view.md)

---

## 1. Purpose, Non-Goals, and Existing Code Anchors

This document specifies the **data contracts, algorithms, module boundaries, Carbon DOD fast-path engine, coverage/formal gates, and adapter hooks** for enforcing Simple traceability across Caret/LSP, SCV, CI (`required-gates.yml`), merge/landing (`merge_group`), and analytic/release audits without regressing unrelated warm builds.

### 1.1 Existing Modules Preserved and Extended

| Area | Existing Owner on `release/1.0.0` | Current Gap | Design Action (v2) |
|---|---|---|---|
| Pure TraceGraph model | [model.spl](../../../src/lib/common/traceability/model.spl), [trace_ids_v1.spl](../../../src/lib/common/traceability/trace_ids_v1.spl) | Missing typed external PDF clause provenance, generated manual round-trip digests, explicit coverage denominator/target records, and enforcement delta/diagnostic carrier. | Additive v2 schemas in `std.common.traceability` preserving all v1 readers and `simple_common` pack purity. |
| Snapshot scope & authorities | [query_scope_v1.spl](../../../src/app/traceability/snapshot/query_scope_v1.spl) | Hardcodes `trace_query_default_declarations_v1()` to 1 file (`simple_traceability_sdn_slop.sdn`), 1 origin (`intent:traceability`), and a 256-path closure ceiling. | Replace single-file default with a trusted namespace/owner registry + paged per-feature partitions with explicit `TracePageCompletenessV1`. |
| Snapshot builder & CLI/MCP | [query_snapshot_v1.spl](../../../src/app/traceability/query_snapshot_v1.spl), [query_cmds_main_v1.spl](../../../src/app/traceability/query_cmds_main_v1.spl) | Spec-root sidecar scanning is restricted to `worktree`; `git_commit` / `git_index` snapshots lack exact declaration/SSpec inventories for CI. | Supply exact-snapshot declaration + SSpec inventories from `git_index` / `git_commit` / SCV delta streams. |
| Legacy inventories | [feature_db.sdn](../../../doc/08_tracking/feature/feature_db.sdn) | Contains empty/placeholder paths in research/requirements/design/spec/test columns. | Import read-only with `TraceOriginKind.Convention` / `Explicit` provenance; surface unresolved fields explicitly, never invent clean status. |
| PDF & generated manual | [main.spl](../../../src/app/nvme_spec_import/main.spl), `src/app/nvme_spec_import/gen_scenarios.spl` | Domain-specific to NVMe firmware specs. | Generalize into `ExternalClauseProvenanceV1` + `GeneratedManualBindingV1` checked by CI digest comparison. |
| Creation governance | `src/app/spipe/` | No idempotent allocator (`spipe artifact ensure`), no offline leased/provisional ID reconciliation. | Add `src/app/spipe/artifact_ensure/` owning reservation, aliases, renames, tombstones, and provisional settlement. |
| Enforcement hooks | [check-workspace-root-guard.shs](../../../scripts/check-workspace-root-guard.shs), [check-req-traceability.shs](../../../scripts/check/cert/check-req-traceability.shs), [required-gates.yml](../../../.github/workflows/required-gates.yml), `src/app/scv/` | Workspace guard checks layout only; cert REQ checker is regex-only without semantic/snapshot authority; `required-gates.yml` lacks `merge_group` and trace delta gate. | Route all 5 gates through one Carbon DOD pure-common validator kernel (`src/lib/common/traceability/enforce/`). |
| MIR / formal binding | [scenario_property_binding_v1.spl](../../../src/compiler/50.mir/scenario_property_binding_v1.spl), [formal_receipt.spl](../../../src/compiler/00.common/assurance/formal_receipt.spl) | `SourceBindingEvidenceV1` evaluates writer coverage, Lean/TLC receipts, and diagnostics, but lacks temporal/executable-subset classification, VHDL clock/reset sampling metadata, and independent 4-way display projection. | Extend with `PropertyClassV2`, executable check emission bindings, assumption discharge ledger, and `TRACE-FORMAL` projection. |

### 1.2 Hard Invariants

1. **SDN by default:** Every policy file, namespace registry, reservation log, cache key, diagnostic bundle, and CLI/MCP machine payload uses SDN. JSON is only an explicit interoperability wrapper (e.g., MCP `tools/call` transport).
2. **Candidate cannot authorize itself:** Policy, namespace delegations, root exemptions, and legacy-debt baselines MUST be read strictly from the trusted BASE policy (or signed release policy), never from the candidate PR diff.
3. **Fail closed on incompleteness:** Missing index, corrupt cache, budget overflow, or unreadable blob yields exit `2` (`Incomplete`) in mandatory CI/release gates — never exit `0`.
4. **Zero warm-build tax:** Ordinary `simple compile` / `simple build` / `simple native-build` MUST NOT launch documentation scanners, open `.md` files, or spawn extra processes.

---

## 2. Versioned Schemas & Identity Contracts (`std.common.traceability`)

All types below live in `src/lib/common/traceability/` (`simple_common` pack in [carbon_lib_packs.sdn](../../../config/build/carbon_lib_packs.sdn)) and remain pure (no FS, process, clock, or network IO).

### 2.1 Artifact, Relationship, Obligation, and Attempt Records (v2)

```simple
pub enum TraceLifecycleStageV2:
    Draft
    Research
    RequirementApproved
    AcceptanceSpecified
    DesignReady
    Verified
    Retired

pub enum TraceArtifactKindV2:
    Feature
    DraftRequirement
    ResearchFinding
    Requirement
    AcceptanceCriterion
    AcceptanceSpec
    ArchitectureDecision
    DesignDoc
    GeneratedManual
    UnitSpec
    IntegrationSpec
    RtlSpec
    BugRecord
    FormalModel

pub struct TraceArtifactRecordV2:
    stable_id: text               # e.g. "ART-QUEUE-0012" (never recycled)
    human_id: text                # e.g. "REQ-QUEUE-0042" or "PROV-agentA-01J..."
    kind: TraceArtifactKindV2
    owner: text                   # feature/component owner id
    stage: TraceLifecycleStageV2
    feature_keys: [text]          # grouping keys; NOT unique REQ identities
    snapshot_id: text
    content_digest: text          # "sha256:<hex>"
    path: text
    anchor: text                  # section anchor "#..." for multi-record docs
    aliases: [text]               # prior human_ids / paths kept alive after split/move
    tombstone: bool

pub enum TraceEdgeConfidenceV2:
    Declared                      # Explicit SPipe / manifest declaration
    Extracted                     # Parsed `@req`, SSpec AST, compiler symbol map
    Inferred                      # Impact heuristic — NEVER qualifies coverage

pub struct TraceRelationshipV2:
    from_id: text
    to_id: text
    relation: TraceRelation       # reuses v1 enum (Specifies, DecomposesTo, ...)
    confidence: TraceEdgeConfidenceV2
    extraction_rule_id: text
    source_path: text
    source_span: text
    authority_id: text
    revision_id: text
    unresolved: bool
    conflict_reason: text

pub enum TraceTestLevelV2:
    Acceptance
    UnitBranch
    UnitValueRange
    RtlVhdl
    IntegrationPublicSurface
    FormalProperty

pub struct TraceObligationV2:
    obligation_id: text
    ac_id: text
    level: TraceTestLevelV2
    target_profile: text          # e.g. "linux-x86_64", "vhdl-sim", "all"
    required_cases: [text]
    required_bins: [text]
    required_properties: [text]
    policy_revision: text
    exclusions: [TraceExclusionV2]

pub struct TraceExclusionV2:
    target_id: text
    reason: text
    reviewer_id: text
    expires_snapshot_id: text?

pub enum TraceCaptureCompletenessV2:
    Complete
    Partial
    Off

pub struct TraceAttemptV2:
    attempt_id: text
    scenario_or_case_id: text
    parameter_id: text
    snapshot_id: text
    definition_digest: text       # digest of SSpec/test AST + oracle
    target_profile: text
    backend: text
    configuration: text
    outcome: text                 # "pass" | "fail" | "error" | "skipped" | "unsupported"
    capture_completeness: TraceCaptureCompletenessV2
    artifact_digests: [text]
```

### 2.2 External PDF Clause Provenance & Generated Manual Contracts

Generalizes `src/app/nvme_spec_import/` into reusable contracts:

```simple
pub enum ClauseExtractionStrengthV1:
    ManualReviewed
    GeneratedScaffold
    ExecutableOracle
    ObservedAttempt

pub struct ExternalClauseProvenanceV1:
    clause_record_id: text
    spec_edition: text            # e.g. "NVMe-Base-2.3"
    spec_digest: text             # sha256 of extracted source text/PDF
    clause_id: text               # section/table/field identifier
    page_number: i64              # -1 when unknown
    extractor_tool: text
    extractor_version: text
    uncertainty: text             # "" when exact; non-empty flags OCR/table ambiguity
    access_restricted: bool       # true when raw spec stays outside repo
    obligation_id: text
    ac_id: text
    scenario_id: text
    strength: ClauseExtractionStrengthV1

pub struct GeneratedManualBindingV1:
    manual_path: text
    anchor: text
    source_spec_path: text
    source_spec_digest: text
    generator_id: text
    generator_version: text
    generated_digest: text
    grants_acceptance_credit: bool  # ALWAYS false (enforced by validator)
```

**Invariants enforced on PDF & generated manuals:**
- `GeneratedManualBindingV1.grants_acceptance_credit` MUST be `false`; setting `true` emits `TRACE-EVIDENCE`.
- An assertion checking only that a generated `.md` manual contains a token earns `ClauseExtractionStrengthV1.GeneratedScaffold` at most, never `ExecutableOracle`.
- When `spec_digest` or `clause_id` changes on an edition update, only obligations/ACs linked to changed or removed `clause_id` values are marked `NeedsReview`; prior `TraceAttemptV2` records remain readable for historical queries.
- CI regenerates affected manuals from versioned SSpec and compares normalized output digest against `generated_digest`.

---

## 3. SPipe Lifecycle, `spipe artifact ensure`, and Anti-Ad-Hoc Governance

### 3.1 Lifecycle Stage & Promotion Gates

| Stage | Required Inputs / Links | Promotion Gate Checked by Validator |
|---|---|---|
| **Draft** | Feature key, owner, original intent, open question, revision | Must have `owner != ""` and >= 1 open question to enter `Research`. Allowed to be untested. |
| **Research** | Finding linked to draft question or `ExternalClauseProvenanceV1`; alternatives + rationale | Must record `source_locator` and `conclusion`. Rejected findings MUST stay persisted (`stage = Retired` / `disposition = Rejected`) rather than deleted. |
| **Concrete REQ / Feature** | Concrete `REQ-*` refining >= 1 draft and citing Findings that changed the decision | Requires measurable ACs, `owner`, and `origin`. Split emits new IDs retaining `DecomposesTo` / `Supersedes`; merge retains links to **every** predecessor. |
| **Early Acceptance SSpec** | Named scenario IDs connected to individual ACs (written before harness exists) | Each applicable AC has >= 1 scenario with observable precondition, action, and oracle; error/boundary cases included where applicable. **One stable scenario ID survives** both contract creation and later red->green execution. |
| **Architecture / Design** | ADR + MDSOC component/layer + symbol/port/state/writer bindings | Required architectural + formal obligations resolved. New discovery reopens REQ at a bumped revision (invalidating only dependent scenarios/edges). |
| **BDD Integration / Unit & Impl** | Public-boundary integration cases + unit branch/value/transition cases + TestDB attempts | Meets applicable coverage targets & evidence policy at pinned `(snapshot_id, target_profile, configuration)`. |
| **Bug & Prevention** | Repro observation, affected AC/interface/module, fix revision, preventive test/rule, validation attempt | `fixed`, `verified`, `closed`, `reopened` tracked separately; original failing attempt and `recurrence_count` never erased. |

### 3.2 `spipe artifact ensure` Protocol

**CLI / Service Contract:**

```simple
pub struct TraceArtifactEnsureRequestV1:
    feature: text
    kind: TraceArtifactKindV2
    owner: text
    purpose: text
    request_key: text             # idempotency key (e.g. "queue-reset-v1")
    parent_id: text?              # existing doc/req when allocating a section
    mode: text                    # "online" | "leased" | "provisional"

pub struct TraceArtifactEnsureResultV1:
    status: text                  # "existing" | "reserved" | "provisional"
    stable_id: text
    human_id: text                # e.g. "REQ-QUEUE-0042" or "PROV-agt1-01J..."
    canonical_path: text
    section_anchor: text
    template_id: text
    alias_of: text?
```

**Deterministic Rules:**
1. **Idempotency:** Lookup `(feature, kind, request_key)` and `(owner, purpose)` in the namespace registry first. Retries return the exact prior `TraceArtifactEnsureResultV1` with `status = "existing"`.
2. **Section vs New File:** Default is **append/allocate a section** inside the existing canonical owner document (`# <human_id>: <purpose>`). Creating a new file is permitted ONLY when `config/traceability/policy.sdn` marks `(kind, feature)` as file-scoped (e.g. a new ADR or first feature design doc at `doc/05_design/<domain>/<feature>.md`) with distinct `owner` and `purpose`.
3. **Atomic Online vs Offline Allocation:**
   - **Online:** Single reservation authority atomically issues the next `REQ-<NS>-NNNN` monotonically per namespace and records `(request_key, stable_id, human_id)`. Retired IDs become tombstones and are **never recycled**.
   - **Offline / Multi-branch:** Agents MUST NOT compute `max(existing) + 1` from a shared Git base (unsafe across concurrent branches). Instead, `spipe artifact ensure` either allocates from a disjoint **leased block** (e.g., `REQ-QUEUE-0900..0949` bound to `agent_lease_id`) or emits a unique **provisional ID** (`PROV-<agent_tag>-<ulid_short>`).
   - **Landing Settlement:** Before PR merge / landing, provisional IDs are resolved transactionally into canonical `REQ-<NS>-NNNN` IDs, all references in the PR tree are rewritten, and `Aliases` edges retain `PROV-* -> REQ-*`. Unresolved `PROV-*` at landing fails with `TRACE-ID`.

### 3.3 Folder Policy & Legacy Debt Baseline (`config/traceability/policy.sdn`)

Governed roots (starting incrementally with registered namespaces):
- `doc/01_research/{local,domain}/`
- `doc/02_requirements/{feature,nfr}/`
- `doc/04_architecture/`
- `doc/05_design/`
- `doc/06_spec/` (generated/manual `.md` and evidence assets ONLY; zero `*_spec.spl`)
- `test/{01_unit,02_integration,03_system}/`
- `doc/08_tracking/trace/`

**Legacy Debt Baseline (`config/traceability/legacy_baseline.sdn`):**
- Records exact `(rule_id, path, record_id, violation_sha256)` tuples for pre-existing debt.
- **New debt or regressions** (a previously clean path violating, or a new violation fingerprint on a baselined file) MUST fail.
- As records migrate, the baseline shrinks monotonically; adding entries to `legacy_baseline.sdn` requires designated policy-owner approval.

---

## 4. Carbon DOD Enforcement Kernel & Fast-Path Architecture

### 4.1 Pure-Common Kernel Layout (`simple_common`)

Under `src/lib/common/traceability/enforce/`:
- `prefix_table_v1.spl` — precompiled sorted prefix table (`TracePrefixTableV1`) classifying any repo-relative path in `O(log R)` / trie step as `IgnoredBuild`, `UnrelatedCode`, `GovernedSource`, `GovernedSpec`, `GovernedDoc`, `GeneratedManual`, or `PolicyConfig`.
- `registry_index_v1.spl` — flat integer-indexed SoA arrays for `artifacts`, `human_id -> idx`, `path -> [idx]`, `aliases`, `tombstones`, and `reverse_deps` (CSR adjacency offsets).
- `delta_eval_v1.spl` — evaluates `TraceEnforceDeltaV1` (added/modified/renamed/deleted paths + changed policy/registry flags) in incremental mode without scanning untouched documents.
- `cache_key_v1.spl` — computes deterministic `TraceEnforceCacheKeyV1` and validates atomic generation headers.
- `diagnostics_v1.spl` — emits deterministic SDN diagnostics (`TRACE-PATH`, `TRACE-ID`, `TRACE-REF`, `TRACE-STAGE`, `TRACE-EVIDENCE`, `TRACE-FORMAL`) with repair payloads.

```simple
pub struct TraceEnforceDeltaV1:
    snapshot_id: text
    base_snapshot_id: text
    added_paths: [text]
    modified_paths: [text]
    deleted_paths: [text]
    renamed_pairs: [(text, text)]   # (old_path, new_path)
    policy_or_schema_changed: bool

pub struct TraceEnforceCacheKeyV1:
    snapshot_id: text
    tree_id: text
    policy_version: text
    registry_version: text
    schema_version: text
    checker_version: text
    artifact_digests_sha256: text
    dep_membership_sha256: text
    parent_generation_id: text
```

### 4.2 Fast-Path Algorithm & Complexity

1. **Path Triage (Zero Document IO):** Run `TracePrefixTableV1` over the changed paths in `TraceEnforceDeltaV1`.
   - If every changed path maps to `UnrelatedCode` with no tracked trace/symbol/interface dependency and `policy_or_schema_changed == false`: return `Clean (fast-path skip)` immediately with **0 doc reads, 0 sub-processes**.
   - If a changed `GovernedSource` file exports a public interface or owns a bound state writer: enqueue *only* its reverse-dependent obligations/scenarios via CSR `reverse_deps` (invalidates evidence/formal bindings asynchronously; does **not** scan docs during compile/link).
2. **Governed Document / Spec / Policy Validation:**
   - For each added, copied, or renamed destination under governed roots: verify folder rule, naming pattern, `spipe artifact ensure` registration, and uniqueness against `human_id` / `path` / `aliases` / `tombstones` (including negative lookups where a newly added file collides with an existing owner).
   - For each deleted or renamed-away source: follow CSR `reverse_deps` to verify zero dangling incoming references (`TRACE-REF`).
   - If `policy_or_schema_changed == true` or dependency closure exceeds `MAX_DELTA_CLOSURE` (default `1024` records): escalate explicitly to full audit or return `Incomplete` (never silent partial `Clean`).
3. **Cache Publication & Trust Isolation:**
   - Publish generations atomically (`write temp -> fsync -> atomic rename` in adapter).
   - A cache entry created in a dirty worktree MUST NOT satisfy `--staged`, `git_commit`, or CI checks; CI reconstructs `TraceEnforceCacheKeyV1` from exact Git blobs.

### 4.3 Five Adapters Sharing One Rule Engine

| Gate Adapter | Trigger & Owner | Snapshot Source | Behavior on Missing Index / Violation |
|---|---|---|---|
| **1. Caret / LSP** | On doc/spec create, rename, metadata edit (`src/app/editor/`) | Worktree buffer + local registry cache | Instant `TRACE-PATH` / `TRACE-ID` / `TRACE-REF` diagnostic + quick action ("Open existing owner" or `spipe artifact ensure`). |
| **2. SCV** | At `scv record` / `scv freeze` (`src/app/scv/trace_enforce_adapter_v1.spl`) | Existing SCV changed-path delta; staged bytes when staged; native SCV delta when `.git` absent | Blocks freeze on known violations; private preview marks `Incomplete` if index missing. |
| **3. Required PR CI** | `required-gates.yml` fast lane (`scripts/check/trace-enforce-gate.shs`) | Exact `git show BASE:..` & `HEAD:..` blobs (works under sparse checkout!) | Reads policy/registry strictly from **BASE**; rejects self-authorized policy changes and new debt (`exit 1` or `exit 2`). |
| **4. Merge / Landing** | GitHub `merge_group` event in `required-gates.yml` | Exact combined merge-group candidate tree | Re-evaluates ID uniqueness, provisional ID settlement, and reverse references so two separately valid PRs cannot collide at landing. |
| **5. Analytic / Release** | Release qualification / scheduled audit (`simple trace audit`) | Full pinned snapshot + TestDB + BugDB + Lean/TLC receipts | Full inventory reconciliation, generated-manual digest check, formal writer coverage, and incremental-vs-full equality verification. |

### 4.4 Warm-Build Budget & Measurement Plan

Ordinary compile/link (`simple compile`, `simple build`, `simple native-build`) **never invokes** the documentation validator. SCV capture uses in-process `TracePrefixTableV1` filtering only.

**Mandatory Benchmark Matrix (`scripts/check/bench-trace-enforce-warm-build.shs`):**

| Scenario | Measured Metrics | Acceptance Target |
|---|---|---|
| 1. No-op warm build | Median & p95 wall time, added processes, docs opened, CPU ms, peak RSS | `0` added processes, `0` docs opened, `<= baseline noise` |
| 2. One unrelated `.spl` source edit | Same 5 metrics | `0` added processes, `0` docs opened, `<= baseline noise` |
| 3. Governed doc edit (e.g. `doc/02_requirements/...`) | Same 5 metrics | Only touched doc + reverse-dep closure opened; `< 1s` SCV delta |
| 4. Policy / registry edit (`config/traceability/policy.sdn`) | Same 5 metrics | Explicit escalation to full index rebuild; reported separately |
| 5. Concurrent agent snapshots (shared cache vs isolated trees) | Same 5 metrics | Zero cross-snapshot cache poisoning |

*(CI fast lane budget for PRs: total `fast-gates` incremental trace step `< 15s` inside the `< 60s` fast-lane target.)*

---

## 5. Coverage Model & Target Policy

Every coverage metric produces a `TraceCoverageRecordV1`:

```simple
pub struct TraceCoverageRecordV1:
    level: TraceTestLevelV2
    metric_name: text             # e.g. "ac_mapped", "branch_hit", "fsm_state_cmd_pair"
    target_ratio_permille: i64    # e.g. 1000 = 100.0%, -1 if policy-exempt
    eligible_denominator: i64     # -1 means "Unknown (missing inventory)"
    observed_numerator: i64
    excluded_count: i64
    exclusions: [TraceExclusionV2]
    source_revision: text
    completeness: TraceCaptureCompletenessV2
    reduced_domain_note: text     # non-empty when reduced model; blocks full-width credit
```

**Rules across all 6 levels:**
1. **Missing inventory -> `Unknown`** (`eligible_denominator = -1`), never `0/0` or `0%`.
2. **Zero applicable obligations (`eligible_denominator == 0`)** keeps raw counts (`0/0`) AND requires explicit `NonApplicable` rationale (`exclusions`).
3. **Levels & Targets:**
   - **Acceptance:** `100%` of applicable ACs mapped to named scenarios with executable oracles and current passing attempts. Clause->AC mapping coverage tracked separately from scenario pass rate.
   - **Unit Branch:** Per-feature threshold on reachable decision outcomes per `(module, configuration)`; designated critical branches require `100%` or reviewed unreachable proof. MC/DC reported as a distinct metric when policy requires it.
   - **Unit Value / Range:** Legal partitions, min/max boundaries, `min-1`/`max+1` out-of-range, enum variants, reserved bit patterns, and required cross-products; `Sampled` and `ExactFinite` labels kept distinct.
   - **RTL / VHDL:** Small domains target `100%` of applicable values, reachable FSM states, legal transitions (requiring observed source -> destination transition), and designated `state x input` pairs, with explicit reset polarity, clock edge, sampling phase, simulator/config, capture mode, and `X`/`Z` policy. Wide datapaths use explicit partitions / formal properties / reduced models with `reduced_domain_note` preventing full-width exhaustive credit.
     - *Worked check:* A 2-bit command exercised at all 4 values in `Idle` on a 3-state FSM yields **`4/4` binary input values, `1/3` states, and `4/12` state-command pairs**.
   - **Integration (`IntegrationPublicSurface`):** Inventory the complete **target-visible public surface** (exported commands, ports, protocol messages) per target/backend; enumerate success, error, ordering, reset, and interop contracts; target **`100%`** exercised through the public boundary with an external oracle. Adding an error path on one backend increases that backend's denominator without mutating other backends.
   - **Formal:** Count required properties, source bindings, writers, assumption discharges, and model/proof receipts.

---

## 6. Lean, TLA+, VHDL, and Executable Property Binding

Extends [scenario_property_binding_v1.spl](../../../src/compiler/50.mir/scenario_property_binding_v1.spl) and [formal_receipt.spl](../../../src/compiler/00.common/assurance/formal_receipt.spl):

1. **Property Classification (`PropertyClassV2`):** `Precondition`, `StateInvariant`, `TransitionRule`, `Postcondition`, `Temporal` (liveness/fairness). Each property carries `property_id`, `proposition_sha256`, `assumptions`, and `state_abstraction_id`.
2. **Executable Subset Lowering:**
   - Simple MIR emits checked entry preconditions, postconditions, and post-init / complete-transition state invariants (`emit_checked_invariant_v2`), preserving multi-write atomic blocks (invariants fire after the atomic transition commits, never mid-update).
   - VHDL binding records `clock_edge` (`rising`/`falling`), `reset_polarity` (`active_high`/`active_low`), `sampling_phase`, and `profile` (`sim`/`synth`).
   - General `Temporal` properties **never** silently degrade into single-state instantaneous assertions; they require TLC (`model_checked`) or explicit runtime trace monitor (`monitor_active`).
3. **Assumption Visibility:** Every proof premise in `TrustManifestV1` / `bound_callers` must map to a caller guarantee, boundary validator, active monitor, or reviewed `environment_assumption` visible at the implementation boundary (`restates_premise_internally == true` remains rejected).
4. **4 Independent Statuses (Never Collapsed):**
   - `model_checked` (TLC config, explored bounds, fairness, counterexample trace + concrete projection replay)
   - `theorem_proved` (Lean theorem name, `expected_proposition_hash == actual_proposition_hash`, `TrustAuditStatus` clean)
   - `assertion_emitted` (MIR/VHDL check generated across all initializers and state writers)
   - `assertion_exercised` (runtime attempt observed executing the emitted check under instrumented/analytic profile)
5. **Gating:** In assurance-enabled profiles, any uncovered state writer, uncovered reset path, stale Lean proposition hash, missing required monitor, or unsupported temporal translation emits `TRACE-FORMAL` at the owning symbol (`source_locator`) and blocks verification. Heavyweight instrumentation remains opt-in outside analytic/instrumented profiles.

---

## 7. Canonical Diagnostic & Exit-Code Contract

All adapters emit the same structured SDN diagnostic codes:

| Code | Trigger | Required Repair Payload |
|---|---|---|
| `TRACE-PATH` | Illegal filename, disallowed root, or duplicate canonical doc | `rule_id`, `proposed_path`, `existing_owner_path`, `existing_section`, `action: "open_existing" \| "spipe_artifact_ensure"` |
| `TRACE-ID` | Duplicate, invented, retired (tombstoned), or unsettled `PROV-*` ID at landing | `bad_id`, `collision_or_tombstone_target`, `action: "resolve_reservation" \| "apply_alias"` |
| `TRACE-REF` | Dangling or conflicting relationship after move, delete, or split | `surviving_source`, `missing_target`, `affected_downstream_ids` |
| `TRACE-STAGE` | Promotion missing required research finding, acceptance scenario, ADR, or design binding | `current_stage`, `target_stage`, `outstanding_obligations`, `owner` |
| `TRACE-EVIDENCE` | Stale digest, incomplete capture, target mismatch, missing oracle, or generated-manual credit attempt | `expected_digest_or_target`, `observed_digest_or_target`, `exact_run_command` |
| `TRACE-FORMAL` | Uncovered state writer, uncovered reset path, stale theorem hash, or missing premise discharge | `symbol_id`, `source_locator`, `uncovered_writers`, `affected_property_ids` |

**Exit Codes (matching [query_cmds_main_v1.spl](../../../src/app/traceability/query_cmds_main_v1.spl)):**
- `0` — Complete and clean (for the requested profile/scope).
- `1` — Complete evaluation with >= 1 trace/coverage/formal violation or unknown ID.
- `2` — Incomplete graph/index, uncertified profile, policy/infrastructure error, or budget overflow (**`2` always overrides `1`**).
