# Detail Design: Simple Tracking Database v2

**Date:** 2026-12-13
**Feature ID:** `tracking_database_v2`
**Architecture:** [tracking_database_v2.md](../04_architecture/tracking_database_v2.md)
**Canonical Spec:** [tracking_db_v2.md](infra/tracking/tracking_db_v2.md)
**Acceptance Policy:** [tracking_acceptance_policy.md](../07_guide/infra/tracking/tracking_acceptance_policy.md)

---

## 1. Pure Taxonomy (`src/lib/common/database/tracking_taxonomy.spl`)

### 1.1 Closed Enums & Structs
- `TrackingKind`: `Bug | Todo | Feature | Task`
- `TrackingApplicability`: `Common | PlatformSpecific | MultiPlatform | ConfigurationSpecific | EnvironmentSpecific | NotApplicable | Unknown`
- `TrackingScopeConfidence`: `Unreviewed | Candidate | Reviewed`
- `TrackingSelectorDim` (14 dims): `HostOs | TargetOs | HostArch | TargetArch | Abi | ObjectFormat | Execution | Backend | Stage | MemoryProfile | Environment | Toolchain | Provider | Device`
- `TrackingPlatform`: `Linux | Windows | Macos | Freebsd | Simpleos | Baremetal | Web | Unknown` (aliases: `win32` -> `windows`, `darwin` -> `macos`, `sosix` -> `simpleos`)
- `TrackingArch`: `X86_64 | Aarch64 | Riscv64 | Arm32 | X86_32 | Riscv32 | Wasm32 | Wasm64 | Unknown` (aliases: `amd64`/`x64` -> `x86_64`, `arm64` -> `aarch64`, `rv64`/`rv64gc` -> `riscv64`, `armv7` -> `arm32`, `x86`/`i686` -> `x86_32`, `rv32` -> `riscv32`)
- `TrackingComponentFamily` (18 families): `Language | Compiler | Interpreter | Jit | Loader | Linker | Runtime | CoreLib | Platform | Simpleos | Toolchain | Testing | DeveloperTools | AppLib | Apps | Infrastructure | Docs | Unknown`
- `TrackingComponent`: `{ family: TrackingComponentFamily, child: text }` (`<family>`, `<family>.<child>`, or `<family>.<child1>.<child2>`, lowercase `[a-z0-9_]`; `unknown` forbids children)
- `TrackingWorkKind` (16 kinds): `Implementation | Verification | Investigation | Research | Design | TestDevelopment | Refactor | Performance | Documentation | Migration | Integration | Maintenance | ReleaseQualification | Triage | Mixed | Unknown`
- `TrackingClaimState` (6 states): `Unclaimed | Claimed | AwaitingVerifier | Released | Done | Stale`
- `TrackingEstimateMetric` (6 metrics): `Active | Machine | Lead | ActualActive | ActualMachine | ActualElapsed`
- `TrackingEstimateState` (4 states): `Unknown | Estimated | Measured | NotApplicable`
- `TrackingEstimateConfidence` (4 levels): `Low | Medium | High | Unknown`
- `TrackingUnknownReason` (8 reasons): `Untriaged | RootCauseUnknown | MissingArtifact | UnavailableHost | NovelWork | EstimateNotReviewed | Other | NoneValue`
- `TrackingEffortEstimate` & `TrackingClassification`

### 1.2 Estimate Invariants (`tracking_validate_estimate`)
1. `item_id`, `estimate_id`, and `phase` MUST be non-empty.
2. `Unknown` and `NotApplicable` MUST have `low_min == None`, `likely_min == None`, and `high_min == None`.
3. `Estimated` and `Measured` MUST have all three integer bounds satisfying `0 <= low_min <= likely_min <= high_min`.
4. Any `0` bound requires non-empty `basis_ref`.

---

## 2. Closure Policy & Estimate Rollup (`src/lib/common/database/tracking_policy_v2.spl`)

### 2.1 Policy & Verdict Types
- `TrackingAcceptancePolicy`: `OneEligible | AllRequiredRoutes | SpecificEnv | ArtifactReview`
- `TrackingReceiptOutcome`: `Pass | Fail | Skip | Timeout | NotRun | Stale | Invalid`
- `TrackingDispositionKind`: `Fixed | Completed | Verified | Duplicate | Obsolete | Invalid | Wontfix | Superseded`
- `TrackingClosureVerdictV2`:
  - Allowed: `AllowedCommonGlobal`, `AllowedRouteComplete`, `AllowedNonFixTerminal`
  - Refused/Pending: `NeedsTriage`, `RefusedUnreviewedScope`, `RefusedWrongRoute`, `RefusedWrongPlatform`, `RefusedMissingEvidence`, `RefusedContradictoryFailure`, `RefusedInvalidReceipt`, `VerificationPending`

### 2.2 Core Policy Functions
- `tracking_policy_classify(c)`: requires non-empty `item_id`; when `applicability == Common` and `confidence == Reviewed`, requires non-empty `review_ref` and `root_owner_ref`.
- `tracking_policy_validate_scope(c, selectors)`: `Unknown`/`Common`/`NotApplicable` allow zero selectors; all other applicabilities require `>= 1` selector and reject `""`, `"unknown"`, and `"*"` values.
- `tracking_policy_evaluate_acceptance(c, selectors, criteria, receipts, disposition)`: executes the 7-step §9 evaluation pipeline and returns `TrackingClosureEvaluationV2` with `release_qualification_independent: true`.
- `tracking_policy_estimate_remaining(estimates, blocked_ids, total_items)`: returns `TrackingEstimateRollup` tracking `active_known_count`, `active_unknown_count`, `machine_known_count`, `machine_unknown_count`, `blocked_unknown_lead_count`, and summed minute bounds separately.

---

## 3. SDN Side-Table Codecs & Storage (`src/lib/nogc_sync_mut/database/tracking_v2_tables.spl`, `tracking_classification.spl`)

### 3.1 Table Headers (8 Side Tables per Kind)
```sdn
<kind>_classification |<id_col>, applicability, component_id, work_kind, confidence, root_owner_ref, review_ref, assessed_at, assessed_by|
<kind>_scope_selectors |<id_col>, group_id, dimension, value|
<kind>_affected_components |<id_col>, component_id|
<kind>_acceptance |<id_col>, criterion_id, test_ref, route_ref, policy, requirement_ref|
<kind>_effort |<id_col>, estimate_id, phase, metric, state, low_min, likely_min, high_min, confidence, unknown_reason, basis_ref, assessed_at, assessed_by|
<kind>_acceptance_receipts |<id_col>, criterion_id, receipt_id, result, executed_count, environment_id, execution_mode, backend, stage, source_sha, artifact_digest, evidence_ref, recorded_at|
<kind>_disposition |<id_col>, disposition, accepted_receipt_set, decision_ref, decided_at, decided_by|
<kind>_blockers |<id_col>, blocker_id, kind, target_ref, resume_condition, recorded_at|
```

### 3.2 Locked Byte-Preserving Write Protocol (`batch_write_side_tables_preserving_bytes`)
1. Pre-validate single-line safety (`_tv2t_safe` / `_tcls_field_safe`) and schema/estimate constraints before acquiring locks.
2. Acquire `FileLock.for_file(path)` (`5000 ms` timeout).
3. Fail closed if `<path>.wal` exists and is non-empty.
4. Read raw file, run `csm_verify(path, original)`, reject `CSM_CORRUPT` or policy-listed `CSM_MISSING`.
5. Parse DB and confirm every `replace_ids` item exists in `primary_table_names`.
6. Replace or append only the target side-table rows while preserving every existing primary/sibling line and CRLF/LF style byte-for-byte.
7. If sealed, call `csm_seal_add` before `file_atomic_write(path, updated)` and `csm_seal_prune` after publish.

---

## 4. Canonical v2 CLI Surface (`simple tracking ...`)

All subcommands emit **SDN by default** (`--format=sdn`), with `--format=json` and `--format=markdown` as explicit options:
- `simple tracking list` — filter by `--tracker`, `--scope`, `--component`, `--include-affected`, `--kind` (work kind), `--estimate`, `--priority`, `--status`
- `simple tracking show <tracker> <id>` — inspect item + all v2 side tables + effective verdict explanation (`--explain-closure` via `tracking_policy_explain_decision`)
- `simple tracking classify <tracker> <id>` — update `<kind>_classification` + `<kind>_scope_selectors` + `<kind>_affected_components` (`--scope`, `--component`, `--work-kind`, `--confidence`, `--owner`, `--review`, `--selector`, `--affected`)
- `simple tracking estimate <tracker> <id>` — append `<kind>_effort` minute estimate (`--unknown --reason <r>` or `--minutes <low:likely:high> --confidence <c>`, optional `--basis`)
- `simple tracking acceptance <tracker> <id>` — upsert `<kind>_acceptance` criterion (`--criterion`, `--policy`, `--test`, `--route`, `--req`)
- `simple tracking verify <tracker> <id>` — append `<kind>_acceptance_receipts` row (`--criterion`, `--receipt`, `--result`, `--executed`, `--env`, `--mode`, `--backend`, `--stage`, `--source-sha`, `--evidence`)
- `simple tracking close <tracker> <id>` — evaluate §9 policy (`--dry-run` supported) and persist `<kind>_disposition` (`--disposition`, `--decision`/`--review`) + terminal status iff `allowed_*`
- `simple tracking stats` — output `TrackingEstimateRollup` (`--include-estimates`) + scope/component/work-kind breakdowns
- `simple tracking migration` — preview or materialize non-reviewed candidate rows from legacy metadata (`--dry-run` / `--apply-candidates`, `--tracker`, `--priority`, `--open-only`, `--report-out`)
