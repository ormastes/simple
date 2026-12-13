# Local Research: Simple Tracking Database v2

**Date:** 2026-12-13
**Feature ID:** `tracking_database_v2`
**Sidecar Exploration:** `N/A` (coherent single-domain schema/library lane directly audited and reviewed)
**Canonical Spec:** [tracking_db_v2.md](../../05_design/infra/tracking/tracking_db_v2.md)

---

## 1. Current Tracking Databases and Frozen Base Row Contracts

The repository maintains four primary work-item SDN/text trackers under `doc/08_tracking/` plus dedicated test telemetry (`doc/08_tracking/test/test_db.sdn`):

| Tracker | Database File | Frozen Primary Table & Columns | Existing Metadata / Side Tables |
|---|---|---|---|
| Bug | `doc/08_tracking/bug/bug_db.sdn` (frozen) + `doc/08_tracking/bug/db/<id>.sdn` shards | `bugs_active`, `bugs` (10 cols: `id, severity, status, title, file, line, reproducible_by, created_at, updated_at, valid`) | `bug_descriptions`, `bug_investigation_logs`, `bug_fix_strategies`, `bug_difficulty`, `bug_fix_claims`, `bug_scope`, `bug_token_usage`, `bug_closure`, `bug_environments` |
| TODO | `doc/08_tracking/todo/todo_db.sdn` (`.csm` sidecar-sealed) | `todos` (11 cols: `id, keyword, area, priority, description, file, line, issue, blocked, status, valid`) | `todo_work_claims`, `todo_environments` |
| Feature | `doc/08_tracking/feature/feature_db.sdn` | `features` (27 cols: `id, group, device, component, title, description, status, priority, source_file, requirement, research, plan, architecture, design, system_spec, spec_doc, implementation, unit_tests, integration_tests, guide, external_system, external_id, external_url, last_synced_at, created_at, updated_at, valid`) | `feature_intake` |
| Task | `doc/08_tracking/task/task_db.sdn` | `tasks` (7 cols: `id, category, name, description, priority, status, valid`) | None |

---

## 2. Codebase Anchors and Library Layering

1. **Canonical Lifecycle (`src/lib/common/database/tracking_lifecycle.spl`):**
   - Defines closed `TrackingStatus` (`open`, `in_progress`, `blocked`, `verification_pending`, `deferred`, `closed`) plus `tracking_closure_reason` and `tracking_status_is_terminal`.
   - Zero I/O imports so both `nogc_sync_mut` and `nogc_async_mut` (and Rust/shell twins) share one canonical status vocabulary.
2. **Completion Token Receipts (`src/lib/common/database/bug_tokens.spl`):**
   - Defines `BugTokenCategory` (`compiler`, `runtime`, `library`, `application`, `os`, `test`, `other`) with `bug_token_category_for_path(path)` mapping `src/compiler`, `src/runtime`, `src/lib`, `src/app`, `src/os`, `test/`.
3. **Database Loaders/Writers (`src/lib/nogc_sync_mut/database/`):**
   - `core.spl`: `SdnDatabase`, `SdnTable`, `SdnRow`, `StringInterner`, `sdn_row_keep_opaque_tail`.
   - `csm_seal.spl`: Sidecar `.csm` seals (`xxh3` per `config/check/sdn_seal_policy.sdn`), `csm_verify`, `csm_load_body`, `csm_seal_add`, `csm_seal_prune`.
   - `checker.spl`: `DbIssue`, `check_duplicate_ids`, `check_required_fields`, `check_empty_required`, `check_enum_values`, `check_orphan_refs`.
   - `bug.spl`: Per-bug shard loader/writer (`bug_shard_tables`, `load_bug_database_checked`, `BugDatabase.save`). **Audit gap resolved by v2:** `bug_environments` is written by `scripts/check/bug-claim.shs` and present in live shards, and v2 adds the 8 canonical `bug_*` side tables (`bug_classification`, `bug_scope_selectors`, `bug_affected_components`, `bug_acceptance`, `bug_effort`, `bug_acceptance_receipts`, `bug_disposition`, `bug_blockers`), all 19 registered in `bug_shard_tables()`.
   - `todo.spl`, `feature.spl`, `feature_request_rows.spl`, `task.spl`: Read/validate/append wrappers; `nogc_async_mut/database/` re-exports `bug.spl` and `todo.spl`.
4. **CLI & Generators (`src/app/`):**
   - `src/app/tracking/main.spl`: `export`, `import`, `sync`, `check`, `add-feature` (target v2 CLI surface adds `list`, `show`, `classify`, `estimate`, `acceptance`, `verify`, `close`, `stats`, `migration`).
   - `src/app/bug_add/main.spl`: `simple bug-add`.
   - `src/app/bug_gen/main.spl`, `src/app/todo_gen/main.spl`, `src/app/feature_gen/main.spl`: Report generators (`recent_bugs.md`, `doc/TODO.md`, `feature.md`, `lifecycle_feature.md`).
5. **Library Unit Manifest Gate (`scripts/check/check-lib-unit-graph.shs`, `scripts/check/gen-lib-unit-manifests.shs`):**
   - `src/lib/common/database` and `src/lib/nogc_sync_mut/database/*.spl` belong to unit `std-database-sql` (`src/lib/unit_manifests/database-sql/simple.sdn`).
   - Adding files under `src/lib/nogc_sync_mut/database/` requires regenerating manifests via `sh scripts/check/gen-lib-unit-manifests.shs`.
   - Pure domain modules (`src/lib/common/database/`) must never import `nogc_*`, `app.*`, GUI, or LLM layers.
6. **Invariants Enforced by Existing Gates:**
   - `scripts/check/check-bug-db-table-shape.shs`: Enforces exact primary table widths (`bugs`/`bugs_active` = 10 columns).
   - `scripts/check/check-tracking-db-unique-ids.shs`: Scans `bugs`/`bugs_active` and `todos` primary IDs; enforces shard row IDs equal shard stem.
   - `scripts/check/check-bug-difficulty-coverage.shs`: Requires non-closed bugs to have a `bug_difficulty` row (`1..5`).
   - `src/app/feature_gen/main.spl` and `src/lib/nogc_sync_mut/database/feature_request_rows.spl`: Enforce exact 27-column `features` header.
   - `src/compiler_rust/driver/src/{feature_db,bug_db,todo_db,task_db}.rs`: Rust bootstrap seed readers expect existing primary table column widths.

---

## 3. Fragmented Metadata in v1

Across the four trackers in v1, scope, component, work kind, effort, and acceptance proof were either fragmented or absent:

1. **Applicability & Selectors:**
   - `bug_scope` mixes root scope with platform tokens (`shared-layer`, `windows-reachable`, `platform-only:windows`, `platform-only:arm64`, `platform-only:riscv64`, `compiler`) without confidence (`unreviewed`/`candidate`/`reviewed`) or structured selector dimensions (`abi`, `backend`, `stage`, `execution`, `memory_profile`, `toolchain`, `provider`, `device`).
   - `bug_environments` stores `found_env` / `reproduction_env` strings (`"windows-x86_64"`, `"linux-aarch64"`, `"unknown"`) without linking to structured acceptance criteria or receipts.
   - `features.device` duplicates `features.group`; `todos` and `tasks` have no applicability field.
2. **Component:**
   - `bug_scope.root_layer` holds arbitrary paths or layer names; `BugTokenCategory` only has 7 coarse buckets; `todos.area` uses free-form tags; `features.component` contains prose strings; `tasks.category` uses single tokens.
   - v2 unifies onto 18 `TrackingComponentFamily` roots with optional `<family>.<child>` (`1..2` lowercase `[a-z0-9_]` segments) plus a separate `<kind>_affected_components` side table for secondary impacts.
3. **Work Kind:**
   - Not explicitly modeled; conflated with DB kind (`bug` vs `todo` vs `feature` vs `task`). v2 introduces 16 orthogonal `TrackingWorkKind` values (`implementation`, `verification`, `investigation`, `research`, `design`, `test_development`, `refactor`, `performance`, `documentation`, `migration`, `integration`, `maintenance`, `release_qualification`, `triage`, `mixed`, `unknown`).
4. **Effort Estimation:**
   - `bug_difficulty` uses a coarse 1–5 scale; `todos`, `features`, and `tasks` have no effort model.
   - v2 preserves `bug_difficulty` untouched and introduces minute-based `<kind>_effort` (`active`, `machine`, `lead`, `actual_active`, `actual_machine`, `actual_elapsed`) with explicit states (`unknown`, `estimated`, `measured`, `not_applicable`), confidence, unknown reasons, and empty-numeric rules for `unknown`/`not_applicable`.
5. **Acceptance & Closure Policy:**
   - No shared machine-checked rule existed to answer when a single-host pass closes a `common` item globally vs when `platform_specific` / `multi_platform` / `configuration_specific` / `environment_specific` routes are required.

---

## 4. Conclusion

Keeping primary base rows strictly width-frozen (`10`, `11`, `27`, `7` columns) and introducing the 8 uniform SDN side tables (`*_classification`, `*_scope_selectors`, `*_affected_components`, `*_acceptance`, `*_effort`, `*_acceptance_receipts`, `*_disposition`, `*_blockers`) — sharded per bug alongside `bug_environments` and updated atomically via locked byte-preserving `.csm`-verified splices on unsharded DBs — enables full v2 classification, minute estimation, and §9 one-lane closure evaluation without breaking any legacy reader or creating merge contention.
