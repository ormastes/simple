# Feature Requirements: Simple Tracking Database v2

**Date:** 2026-12-13
**Feature ID:** `tracking_database_v2`
**Authoritative Spec:** [tracking_db_v2.md](../../05_design/infra/tracking/tracking_db_v2.md)
**Acceptance Policy:** [tracking_acceptance_policy.md](../../07_guide/infra/tracking/tracking_acceptance_policy.md)

---

## Functional Requirements (`REQ-TRK2-001`..`REQ-TRK2-014`)

- **`REQ-TRK2-001` (Frozen Base Row Contract):**
  Keep all four primary tracking tables strictly width-frozen: `bugs_active`/`bugs` (10 cols), `todos` (11 cols), `features` (27 cols), and `tasks` (7 cols). Never append v2 columns directly to primary tables.
- **`REQ-TRK2-002` (7 Applicability Scopes & 3 Confidences):**
  Provide `TrackingApplicability` (`common`, `platform_specific`, `multi_platform`, `configuration_specific`, `environment_specific`, `not_applicable`, `unknown`) and `TrackingScopeConfidence` (`unreviewed`, `candidate`, `reviewed`). Require non-empty `review_ref` and `root_owner_ref` whenever `applicability == common` and `confidence == reviewed`.
- **`REQ-TRK2-003` (14 Structured Selector Dimensions & Normalization):**
  Provide `TrackingSelectorDim` (`host_os`, `target_os`, `host_arch`, `target_arch`, `abi`, `object_format`, `execution`, `backend`, `stage`, `memory_profile`, `environment`, `toolchain`, `provider`, `device`) with canonical OS (`linux`, `windows`/`win32`, `macos`/`darwin`, `freebsd`, `simpleos`/`sosix`, `baremetal`, `web`) and arch (`x86_64`/`amd64`/`x64`, `aarch64`/`arm64`, `riscv64`/`rv64`/`rv64gc`, `arm32`/`armv7`, `x86_32`/`x86`/`i686`, `riscv32`/`rv32`, `wasm32`, `wasm64`) alias normalization. Reject empty, `"unknown"`, and `"*"` selector values, and require `>= 1` selector for `platform_specific`, `multi_platform`, `configuration_specific`, and `environment_specific`.
- **`REQ-TRK2-004` (18 Component Families & Affected Components):**
  Provide `TrackingComponentFamily` (`language`, `compiler`, `interpreter`, `jit`, `loader`, `linker`, `runtime`, `core_lib`, `platform`, `simpleos`, `toolchain`, `testing`, `developer_tools`, `app_lib`, `apps`, `infrastructure`, `docs`, `unknown`) and `TrackingComponent` (`<family>` or `<family>.<child>` up to 2 lowercase `[a-z0-9_]` segments; `unknown` forbids children; `/` normalizes to `.`), plus `<kind>_affected_components` for secondary impacted components.
- **`REQ-TRK2-005` (16 Work Kinds & 6 Claim States):**
  Provide `TrackingWorkKind` (`implementation`, `verification`, `investigation`, `research`, `design`, `test_development`, `refactor`, `performance`, `documentation`, `migration`, `integration`, `maintenance`, `release_qualification`, `triage`, `mixed`, `unknown`) and `TrackingClaimState` (`unclaimed`, `claimed` [aliases `fixing`, `working`], `awaiting_verifier` [alias `waiting_verify`], `released`, `done`, `stale`).
- **`REQ-TRK2-006` (Minute-Based Effort Estimation & Empty-Numeric Rules):**
  Provide `<kind>_effort` (13 cols) supporting 6 metrics (`active`, `machine`, `lead`, `actual_active`, `actual_machine`, `actual_elapsed`), 4 states (`unknown`, `estimated`, `measured`, `not_applicable`), 4 confidences (`low`, `medium`, `high`, `unknown`), and 8 `unknown_reason` values (`""`, `untriaged`, `root_cause_unknown`, `missing_artifact`, `unavailable_host`, `novel_work`, `estimate_not_reviewed`, `other`). Enforce empty `low_min`/`likely_min`/`high_min` for `unknown` and `not_applicable`, `0 <= low_min <= likely_min <= high_min` for `estimated`/`measured`, and non-empty `basis_ref` when any minute field is `0`.
- **`REQ-TRK2-007` (8 Uniform SDN Side Tables per Tracker):**
  Persist v2 metadata in `<kind>_classification` (9 cols), `<kind>_scope_selectors` (4 cols), `<kind>_affected_components` (2 cols), `<kind>_acceptance` (6 cols), `<kind>_effort` (13 cols, append-only), `<kind>_acceptance_receipts` (13 cols, append-only), `<kind>_disposition` (6 cols), and `<kind>_blockers` (6 cols), plus `<kind>_environments` for `bug` and `todo`.
- **`REQ-TRK2-008` (Bug Shard Registration & Frozen Legacy Preservation):**
  Register all 8 `bug_*` v2 tables alongside `bug_environments` and legacy tables in `bug_shard_tables()` (19 tables total). Writing bug v2 metadata touches only `doc/08_tracking/bug/db/<bug_id>.sdn` and its `.csm` sidecar, leaving `bug_db.sdn` byte-identical.
- **`REQ-TRK2-009` (Locked Byte-Preserving Side-Table Writes & Atomic Seals):**
  Provide `batch_write_side_tables_preserving_bytes` and `upsert_side_classification_preserving_bytes` for unsharded DBs (`todo_db.sdn`, `feature_db.sdn`, `task_db.sdn`): acquire `FileLock`, fail closed on non-empty `.wal` or corrupt/missing-policy `.csm`, verify primary item IDs exist, splice only target side-table rows preserving all other bytes and line endings, write `.csm` seal before `file_atomic_write`, and prune old seals after publish.
- **`REQ-TRK2-010` (Lossless Non-Reviewed Legacy Candidate Projection):**
  Project v2 candidates (`project_{bug,todo,feature,task}_v2_candidate`, `default_unknown_effort_candidate`) from `bug_scope`, `todos.area`, `features.component`/`group`, `tasks.category`, and source paths without mutating files on disk. Never auto-promote unclassified or `shared-layer` paths to `applicability=common, confidence=reviewed`.
- **`REQ-TRK2-011` (§9 Acceptance & Common One-Lane Closure Evaluator):**
  Implement `tracking_policy_evaluate_acceptance` enforcing non-fix terminal dispositions (`duplicate`, `obsolete`, `invalid`, `wontfix`, `superseded` -> `allowed_non_fix_terminal`), `unknown` applicability (`needs_triage`), non-`reviewed` confidence (`refused_unreviewed_scope`), empty criteria (`refused_missing_evidence`), any `fail` receipt (`refused_contradictory_failure`), `multi_platform` upgrade to `all_required_routes`, platform/route/receipt validation (`refused_wrong_platform`, `refused_wrong_route`, `refused_invalid_receipt`, `verification_pending`), and `allowed_common_global` / `allowed_route_complete` with `release_qualification_independent = true`.
- **`REQ-TRK2-012` (Estimate Rollups Separating Known vs Unknown):**
  Implement `tracking_policy_estimate_remaining` returning `TrackingEstimateRollup` with separate counts (`active_known_count`, `active_unknown_count`, `machine_known_count`, `machine_unknown_count`, `blocked_unknown_lead_count`) and summed minute bounds (`low_min`, `likely_min`, `high_min`) without substituting `0` for `unknown` items.
- **`REQ-TRK2-013` (Fail-Closed Side-Table Validation):**
  Extend `validate_classification_table` / `validate_v2_aux_tables` across `BugDatabase`, `TodoDatabase`, `FeatureDatabase`, and `TaskDatabase` to reject column mismatches, invalid enum/component/estimate/receipt tokens, multi-line fields, and orphan `<kind>_id` references.
- **`REQ-TRK2-014` (Canonical v2 CLI & SDN Default Output):**
  Support the canonical v2 CLI subcommands (`simple tracking list`, `show`, `classify`, `estimate`, `acceptance`, `verify`, `close`, `stats`, `migration`) alongside compatibility commands (`export`, `import`, `sync`, `check`, `add-feature`) using SDN as the default structured output (`--format=sdn`), with explicit `--format=json` and `--format=markdown` options.
