# Tracking Acceptance & Closure Policy (§9 & §10)

**Status:** Normative Policy Guide
**Date:** 2026-12-13
**Schema Spec:** [tracking_db.md](../../../05_design/infra/tracking/tracking_db.md)
**Policy Implementation:** [tracking_policy_v2.spl](../../../../src/lib/common/database/tracking_policy_v2.spl)

---

## 1. Purpose

This guide defines the **normative closure and acceptance policy (§9)** for every work-item tracker (`bug`, `todo`, `feature`, `task`) and the **normative repo workflow block (§10)** mirrored into `AGENTS.md`, `GEMINI.md`, and agent skill files.

Core invariant:
> **A single-lane pass closes an item globally if and only if root applicability is explicitly `reviewed` as `common` and no contradictory failure exists; it NEVER silently waives independent release qualification suites on other platforms.**

---

## 2. Step-by-Step Closure Decision Procedure (§9)

All automated and manual closures MUST evaluate `tracking_policy_evaluate_acceptance(classification, selectors, criteria, receipts, disposition)` in this exact order:

1. **Step 1 — Non-Fix Terminal Disposition Check:**
   - If `disposition` is `duplicate`, `obsolete`, `invalid`, `wontfix`, or `superseded`:
     - Return **`allowed_non_fix_terminal`**.
     - These dispositions are **not** counted as verified fixes; any residual acceptance criteria on surviving work MUST be transferred separately.
     - **Split-repo `superseded` provenance & root-cause ownership (§6):** Compiler, toolchain, bootstrap seed, runtime, shared `src/lib/` stdlib, and `ormastes/simple`-owned P5 CI records **stay in `ormastes/simple`**; product-only items move to their canonical satellite repo (`ormastes/simple-os`, `ormastes/simple-ide`, `ormastes/simple-browser`, `ormastes/simple-caret-suite`, `ormastes/simple-spostgre`, `ormastes/svllm`, `ormastes/simple-erp`, `ormastes/simple-payment`, `ormastes/simple-restaurant`, `ormastes/simple.nvim`) via `simple tracking migrate-repo --mode=<plan|export|supersede>` ([repo_split_db_migration.md](repo_split_db_migration.md); receipt e.g. `doc/03_plan/infra/ecosystem_presentation/repo_split_db_migration_receipt_2026-12-22.sdn`). Donor rows preserve original IDs as `status=closed` + `*_disposition=superseded` tombstones pointing to the destination repo's immutable 40-hex GitHub blob URL (`https://github.com/ormastes/<dest_repo>/blob/<40-hex-sha>/doc/08_tracking/...`; for bugs, `.../doc/08_tracking/bug/db/<id>.sdn` enforced fail-closed by `scripts/check/check-bug-close-evidence.shs`; for features, also populate `external_system=github`, `external_id=<dest_repo>:<id>`, `external_url`).
2. **Step 2 — Applicability Triage Gate:**
   - If `classification.applicability == unknown`:
     - Return **`needs_triage`** (`missing_criteria: ["triage:applicability"]`).
     - An item with `unknown` applicability CANNOT be closed under `fixed`, `completed`, or `verified`, even if one host passed.
3. **Step 3 — Scope Review Confidence Gate:**
   - If `classification.confidence != reviewed` (`unreviewed` or `candidate`):
     - Return **`refused_unreviewed_scope`** (`missing_criteria: ["review:scope"]`).
     - Candidate/migrated projections MUST be explicitly reviewed (and `common` + `reviewed` MUST carry non-empty `review_ref` and `root_owner_ref`).
4. **Step 4 — Acceptance Criteria Presence Gate:**
   - If `criteria` is empty:
     - Return **`refused_missing_evidence`** (`missing_criteria: ["acceptance:none"]`).
5. **Step 5 — Contradictory Failure Gate:**
   - Scan ALL receipts. If ANY receipt has `result == fail`:
     - Return **`refused_contradictory_failure`**.
     - A reproducible failure on any platform/route blocks closure even if another lane passed. The owner MUST either fix the failing route or reclassify/split the item (e.g., close the `common` part and file a `platform_specific` follow-up, or reclassify as `multi_platform`).
6. **Step 6 — Per-Criterion Policy & Receipt Matching:**
   - **Multi-platform upgrade:** If `applicability == multi_platform` and `criterion.policy == one_eligible`, upgrade the effective policy to **`all_required_routes`**.
   - **Valid passing receipt check (`_tpol_receipt_is_valid_pass`):**
     - `result == pass` (note: `skip`, `timeout`, `not_run`, `stale`, `invalid` never satisfy acceptance).
     - `source_sha != ""` and `evidence_ref != ""`.
     - For execution policies (`one_eligible`, `all_required_routes`, `specific_env`): `executed_count > 0` and `environment_id != ""`.
     - For `artifact_review`: `source_sha != ""` and `evidence_ref != ""` suffice (`executed_count` may be `0`).
   - **Selector group matching (`_tpol_receipt_matches_group`):**
     - Match `host_os`, `target_os`, `host_arch`, `target_arch` against `receipt.environment_id`; `execution` against `receipt.execution_mode`; `backend` against `receipt.backend`; `stage` against `receipt.stage`; other dimensions against any matching receipt field.
   - **Refusal priority if any criterion is unsatisfied:**
     1. **`refused_wrong_platform`** (OS/arch mismatch)
     2. **`refused_wrong_route`** (execution/backend/stage/config mismatch)
     3. **`refused_invalid_receipt`** (missing `source_sha`, `evidence_ref`, `environment_id`, or `executed_count <= 0`)
     4. **`verification_pending`** (no valid receipt recorded yet for required criterion/group)
7. **Step 7 — Final Allowed Verdict & Release Independence:**
   - If `applicability == common`:
     - Return **`allowed_common_global`** with `covered_by_common: ["covered_by_common_receipt:<criterion_id>:<environment_id>", ...]` and **`release_qualification_independent: true`**.
   - Otherwise (`platform_specific`, `multi_platform`, `configuration_specific`, `environment_specific`, `not_applicable`):
     - Return **`allowed_route_complete`** with **`release_qualification_independent: true`**.

---

## 3. Normative §9 Decision Matrix

| Disposition | Applicability | Confidence | Criteria | Receipts State | Verdict (`TrackingClosureVerdictV2`) | Can Close? |
|---|---|---|---|---|---|---|
| `duplicate \| obsolete \| invalid \| wontfix \| superseded` | Any | Any | Any | Any | `allowed_non_fix_terminal` | **Yes** (non-fix terminal) |
| `fixed \| completed \| verified` | `unknown` | Any | Any | Any | `needs_triage` | **No** |
| `fixed \| completed \| verified` | Not `unknown` | `unreviewed \| candidate` | Any | Any | `refused_unreviewed_scope` | **No** |
| `fixed \| completed \| verified` | Not `unknown` | `reviewed` | Empty (`0`) | Any | `refused_missing_evidence` | **No** |
| `fixed \| completed \| verified` | Not `unknown` | `reviewed` | `>= 1` | Any receipt has `result == fail` | `refused_contradictory_failure` | **No** |
| `fixed \| completed \| verified` | `platform_specific \| multi_platform \| ...` | `reviewed` | `>= 1` | Only wrong OS/arch passed | `refused_wrong_platform` | **No** |
| `fixed \| completed \| verified` | `configuration_specific \| ...` | `reviewed` | `>= 1` | Wrong backend/execution/stage | `refused_wrong_route` | **No** |
| `fixed \| completed \| verified` | Any non-`unknown` | `reviewed` | `>= 1` | Pass missing `sha`/`evidence`/`env` or `executed_count <= 0` | `refused_invalid_receipt` | **No** |
| `fixed \| completed \| verified` | Any non-`unknown` | `reviewed` | `>= 1` | No valid passing receipt for required route(s) | `verification_pending` | **No** |
| `fixed \| completed \| verified` | `common` | `reviewed` | `>= 1` | Eligible lane(s) pass; no `fail` receipt | `allowed_common_global` | **Yes** (`release_qualification_independent=true`) |
| `fixed \| completed \| verified` | `platform_specific \| configuration_specific \| environment_specific \| not_applicable` | `reviewed` | `>= 1` | Declared selector group(s) pass; no `fail` receipt | `allowed_route_complete` | **Yes** (`release_qualification_independent=true`) |
| `fixed \| completed \| verified` | `multi_platform` | `reviewed` | `>= 1` | ALL declared selector groups pass (`all_required_routes`); no `fail` receipt | `allowed_route_complete` | **Yes** (`release_qualification_independent=true`) |

---

## 4. Closure Evidence Minimum & Invalidation Rules

### 4.1 Minimum Closure Evidence
- **Classification minimum:** `applicability != unknown`, `confidence == reviewed`, valid `component_id` (18 families), valid `work_kind` (16 kinds). When `applicability == common`, `review_ref` and `root_owner_ref` MUST both be non-empty.
- **Criterion minimum:** At least one `<kind>_acceptance` row linking `criterion_id`, `policy`, and `test_ref` or `requirement_ref`.
- **Receipt minimum:** At least one matching `<kind>_acceptance_receipts` row with:
  - `result = pass`
  - `source_sha` = exact verified Git/JJ commit SHA (non-empty)
  - `evidence_ref` = path/URI to retained log, SSpec run, or artifact receipt (non-empty)
  - For execution policies (`one_eligible`, `all_required_routes`, `specific_env`): `executed_count > 0` and non-empty `environment_id`.

### 4.2 Invalidation Rules
1. **Contradictory Failure:** Any `fail` receipt recorded anywhere immediately invalidates closure (`refused_contradictory_failure`) until the underlying cause is fixed or the item is explicitly split/reclassified.
2. **Non-Passing Outcomes:** `skip`, `timeout`, `not_run`, `stale`, and `invalid` NEVER satisfy an acceptance criterion.
3. **Zero-Execution / Unprovenance Receipts:** Receipts with `executed_count <= 0` (under execution policies), missing `source_sha`, missing `evidence_ref`, or missing `environment_id` fail as `refused_invalid_receipt`.
4. **Scope / Code Drift:** Editing the item's `applicability` or selector groups, or landing new commits that invalidate the tested `source_sha`, marks prior receipts `stale` until re-verified.
5. **Release Qualification Independence:** `allowed_common_global` closes the individual tracking item under the common-fix lane, **never** waives platform-specific release qualification suites (Linux, Windows, macOS, FreeBSD, SimpleOS) required by `/release`.

### 4.3 Storage Seals, Sharding & Gate Invariants
- **Bug DB (`doc/08_tracking/bug/`):** `bug_db.sdn` is **frozen legacy forever** (never append, edit, or prune). Canonical mutable records live in per-bug shards `doc/08_tracking/bug/db/<bug_id>.sdn` (exactly one `*.xxh3_*.csm` sidecar per shard; reseal via `sh scripts/check/reseal-sdn-crc32.shs doc/08_tracking/bug/db/<bug_id>.sdn`; overrides matching legacy `id` on load per `src/lib/nogc_sync_mut/database/bug.spl`, while canonical totals load `bug_db.sdn` + shard overrides).
- **TODO & Feature DBs:** `doc/08_tracking/todo/todo_db.sdn` carries one `.xxh3_*.csm` sidecar (`reseal-sdn-crc32.shs`); `doc/08_tracking/feature/feature_db.sdn` carries the frozen 27-col `features` table + 8 `feature_*` v2 side tables and currently **no** `.csm` sidecar. **Never renumber or delete** numeric TODO IDs or feature IDs.
- **Required tracking gates:** `scripts/check/check-sdn-crc32-sealed.shs`, `scripts/check/check-sdn-row-shape.shs`, `scripts/check/check-tracking-db-unique-ids.shs`, `scripts/check/check-bug-close-evidence.shs`, `scripts/check/check-bug-status-consistency.shs`, and `scripts/check/bug-db-shard.shs check`.

---

## 5. Canonical §10 Normative Repo Workflow Policy Block

The following normative block is mirrored across `AGENTS.md`, `GEMINI.md`, and repo workflow skills:

```markdown
## Tracking v2 Applicability, Root Component, Work Kind, Estimates & Closure Policy (§10)

- **Classify before closing:** Every tracked work item (`bug`, `todo`, `feature`, `task`) uses v2 side tables (`*_classification`, `*_scope_selectors`, `*_acceptance`, `*_effort`, `*_acceptance_receipts`, `*_disposition`, `*_blockers`) with primary table widths frozen (`bugs` 10, `todos` 11, `features` 27, `tasks` 7).
- **Root applicability & confidence:** Classify root `applicability` (`common`, `platform_specific`, `multi_platform`, `configuration_specific`, `environment_specific`, `not_applicable`, `unknown`) and `confidence` (`unreviewed`, `candidate`, `reviewed`). Never treat unreviewed or shared-looking file paths as `reviewed` `common`; `reviewed` `common` requires non-empty `review_ref` and `root_owner_ref`.
- **Root component & work kind:** Assign a canonical 18-family `component_id` (`<family>` or `<family>.<child>`) and 16-value `work_kind` orthogonal to tracker kind.
- **Honest minute estimates (`unknown` allowed):** Effort uses minute triples (`low_min`, `likely_min`, `high_min`) per `metric` (`active`, `machine`, `lead`, `actual_*`) and `state` (`unknown`, `estimated`, `measured`, `not_applicable`). Keep numeric fields empty when `state` is `unknown` or `not_applicable`; never fabricate placeholder numbers.
- **Common one-lane closure policy (§9):** Fix closure (`fixed`, `completed`, `verified`) requires `confidence=reviewed`, non-`unknown` applicability, `>= 1` acceptance criterion, zero `fail` receipts, and valid passing receipts (`source_sha`, `evidence_ref`, `executed_count > 0`, `environment_id` for execution policies). Reviewed `common` closes globally on one eligible passing lane (`allowed_common_global`) while keeping other-OS release qualification gates independent. See `doc/07_guide/infra/tracking/tracking_acceptance_policy.md`.
```
