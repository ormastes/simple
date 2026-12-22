# Tracking

`doc/08_tracking/` contains live project tracking data. The canonical core
trackers are DB-first and use generated Markdown for review.

| Kind | Source of truth | Generated/readable output | Purpose |
|------|-----------------|---------------------------|---------|
| bug | `bug/db/<bug_id>.sdn` (sealed `*.xxh3_*.csm` shards overriding frozen legacy `bug/bug_db.sdn`) | `bug/recent_bugs.md` | Defects, regressions, release blockers |
| feature | `feature/feature_db.sdn` (27-col `features` + 8 `feature_*` v2 side tables; no `.csm` sidecar) | `feature/feature.md`, status and group pages | Feature requests, current work, done records |
| test | `test/test_db.sdn`, `test/test_db_runs.sdn` | `test/test_result.md` | Test inventory and run history |
| task | `task/task_db.sdn` | `task/task.md` | Human/agent execution work |
| todo | `todo/todo_db.sdn` (single `.xxh3_*.csm` sidecar; never renumber/delete numeric IDs) | `../TODO.md` | Code TODO/FIXME scan results and curated tasks |

Other folders under this tree are supporting evidence or legacy notes. New
tracking categories should be modeled as one of the five core kinds first.

## Feature Done Gate

A feature row may use `status=done` only when the row links the required
pipeline artifacts:

`requirement`, `research`, `plan`, `architecture`, `design`, `system_spec`,
`spec_doc`, `implementation`, `unit_tests`, `integration_tests`, and `guide`.

Run:

```bash
<runtime> lint doc/08_tracking/feature/feature_db.sdn
```

## External Sync

Local SDN/text DBs remain usable offline. GitHub is the primary external task
system and is represented through:

`external_system`, `external_id`, `external_url`, `last_synced_at`

Use explicit commands for external movement:

```bash
bin/simple tracking export --target=github
bin/simple tracking import --target=github
bin/simple tracking sync --target=github --kind=feature
```

Hooks never sync to external systems automatically.

## Tracking Database v2 Classification, Estimates & Acceptance

Every core work-item tracker (`bug`, `todo`, `feature`, `task`) keeps its primary table width strictly frozen (`bugs`/`bugs_active` = 10, `todos` = 11, `features` = 27, `tasks` = 7) and stores v2 metadata across **8 canonical SDN side tables** (`*_classification`, `*_scope_selectors`, `*_affected_components`, `*_acceptance`, `*_effort`, `*_acceptance_receipts`, `*_disposition`, `*_blockers`):

- **Applicability & Confidence (`*_classification` + `*_scope_selectors`):** 7 applicability scopes (`common`, `platform_specific`, `multi_platform`, `configuration_specific`, `environment_specific`, `not_applicable`, `unknown`), 3 scope confidences (`unreviewed`, `candidate`, `reviewed`), and 14 structured selector dimensions (`host_os`, `target_os`, `host_arch`, `target_arch`, `abi`, `object_format`, `execution`, `backend`, `stage`, `memory_profile`, `environment`, `toolchain`, `provider`, `device`).
- **Component (`component_id` + `*_affected_components`):** 18 component families (`language`, `compiler`, `interpreter`, `jit`, `loader`, `linker`, `runtime`, `core_lib`, `platform`, `simpleos`, `toolchain`, `testing`, `developer_tools`, `app_lib`, `apps`, `infrastructure`, `docs`, `unknown`) with `<family>` or `<family>.<child>` naming.
- **Work Kind (`work_kind`):** 16 orthogonal work kinds (`implementation`, `verification`, `investigation`, `research`, `design`, `test_development`, `refactor`, `performance`, `documentation`, `migration`, `integration`, `maintenance`, `release_qualification`, `triage`, `mixed`, `unknown`).
- **Effort (`*_effort`):** Minute-range triples (`low_min`, `likely_min`, `high_min`) across `active`, `machine`, `lead`, and `actual_*` metrics with states `unknown`, `estimated`, `measured`, `not_applicable` (`unknown` and `not_applicable` MUST leave numeric bounds empty).
- **Acceptance & Common One-Lane Closure (§9):** Fix closure requires `confidence=reviewed`, non-`unknown` applicability, `>= 1` criterion, zero `fail` receipts, and valid passing receipts; `reviewed` `common` items close globally on one eligible lane while keeping other-OS release qualification gates independent.

Canonical v2 commands (SDN output by default; `--format=json|markdown` optional):

```bash
bin/simple tracking list --tracker=bug --scope=common --format=sdn
bin/simple tracking show bug <id> --explain-closure
bin/simple tracking classify bug <id> --scope=platform_specific --component=compiler.mir --work-kind=implementation --confidence=reviewed --review=<ref> --selector=primary:target_os=linux --selector=primary:target_arch=aarch64
bin/simple tracking estimate bug <id> --phase=fix --metric=active --minutes=30:60:120 --confidence=medium
bin/simple tracking acceptance bug <id> --criterion=c1 --policy=one_eligible --test=<spec>
bin/simple tracking verify bug <id> --criterion=c1 --receipt=r1 --result=pass --executed=1 --env=linux-x86_64 --mode=interpreter --backend=interpreter --stage=stage3 --source-sha=<sha> --evidence=<ref>
bin/simple tracking close bug <id> --disposition=fixed --decision=<ref>
bin/simple tracking stats --include-estimates --format=sdn
bin/simple tracking migration --tracker=bug --dry-run
```

See [tracking_db.md](../05_design/infra/tracking/tracking_db.md) for the authoritative 16-section specification and [tracking_acceptance_policy.md](../07_guide/infra/tracking/tracking_acceptance_policy.md) for the §9 closure matrix.

## Sharded Storage, Seals & Split-Repo Ownership

- **Bug DB (`bug/`):**
  - `bug/bug_db.sdn` is **frozen legacy forever** — never append, edit, or prune rows there.
  - **Canonical mutable records:** per-bug shards `bug/db/<bug_id>.sdn`, each sealed with **exactly one** `*.xxh3_*.csm` sidecar. Always reseal edited shards via `sh scripts/check/reseal-sdn-crc32.shs doc/08_tracking/bug/db/<bug_id>.sdn`.
  - **Load & counting:** on load (`src/lib/nogc_sync_mut/database/bug.spl`), each shard overrides any legacy row with the same `id`. Counting only `bug/db/*.sdn` misses the few unsharded "mono-only" legacy rows still in `bug/bug_db.sdn`; canonical totals load `bug_db.sdn` + shard overrides (see [bug_db_shards.md](../05_design/infra/tracking/bug_db_shards.md) and [bug_db_counting.md](../07_guide/infra/tracking/bug_db_counting.md)).
- **TODO & Feature ID immutability & seals:**
  - `todo/todo_db.sdn` carries a single `.xxh3_*.csm` sidecar (`sh scripts/check/reseal-sdn-crc32.shs doc/08_tracking/todo/todo_db.sdn`).
  - `feature/feature_db.sdn` carries the frozen 27-col `features` table + 8 `feature_*` v2 side tables and currently **no** `.csm` sidecar.
  - **Never renumber or delete** numeric TODO IDs or feature IDs (preserves commit-log and `plan12` integrity).
- **Root-cause ownership rule (§6) & satellite repos:**
  - Compiler, toolchain, bootstrap seed, runtime, shared `src/lib/` stdlib, and `ormastes/simple`-owned P5 CI bugs/TODOs/features **stay in `ormastes/simple`** (with cross-links to product repos).
  - Product-only records belong in their canonical satellite repo's `doc/08_tracking/` (`ormastes/simple-os`, `ormastes/simple-ide`, `ormastes/simple-browser`, `ormastes/simple-caret-suite`, `ormastes/simple-spostgre`, `ormastes/svllm`, `ormastes/simple-erp`, `ormastes/simple-payment`, `ormastes/simple-restaurant`, `ormastes/simple.nvim`).
- **Split-repo migration CLI & `superseded` closures:**
  - Command:
    ```bash
    bin/simple tracking migrate-repo --mode=<plan|export|supersede> --donor=<dir> --dest=<dir> --dest-repo=<owner/repo> [--dest-sha=<40-hex>] [--bugs=...] [--todos=...] [--features=...] [--date=YYYY-MM-DD] [--dry-run]
    ```
  - Workflow: `plan` -> `export` -> review/merge PR in satellite repo -> capture exact 40-hex merged commit SHA -> `supersede` in `ormastes/simple` -> `reseal-sdn-crc32.shs` -> record receipt (e.g. `doc/03_plan/infra/ecosystem_presentation/repo_split_db_migration_receipt_2026-12-22.sdn`) -> run tracking/seal/evidence gates (`scripts/check/check-sdn-crc32-sealed.shs`, `scripts/check/check-sdn-row-shape.shs`, `scripts/check/check-tracking-db-unique-ids.shs`, `scripts/check/check-bug-close-evidence.shs`, `scripts/check/check-bug-status-consistency.shs`, `scripts/check/bug-db-shard.shs check`).
  - Donor tombstones: bugs close with `status=closed` + `bug_disposition=superseded` + `https://github.com/ormastes/<dest_repo>/blob/<40-hex-sha>/doc/08_tracking/bug/db/<id>.sdn` (enforced fail-closed by `scripts/check/check-bug-close-evidence.shs`); TODOs close with `todo_disposition=superseded` + 40-hex blob URL; features close with `status=closed`, `external_system=github`, `external_id=<dest_repo>:<id>`, `external_url` + `feature_disposition=superseded` + 40-hex blob URL. See [repo_split_db_migration.md](../07_guide/infra/tracking/repo_split_db_migration.md).
