# Tracking

`doc/08_tracking/` contains live project tracking data. The canonical core
trackers are DB-first and use generated Markdown for review.

| Kind | Source of truth | Generated/readable output | Purpose |
|------|-----------------|---------------------------|---------|
| bug | `bug/bug_db.sdn` | `bug/recent_bugs.md` | Defects, regressions, release blockers |
| feature | `feature/feature_db.sdn` | `feature/feature.md`, status and group pages | Feature requests, current work, done records |
| test | `test/test_db.sdn`, `test/test_db_runs.sdn` | `test/test_result.md` | Test inventory and run history |
| task | `task/task_db.sdn` | `task/task.md` | Human/agent execution work |
| todo | `todo/todo_db.sdn` | `../TODO.md` | Code TODO/FIXME scan results |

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

See [tracking_db_v2.md](../05_design/infra/tracking/tracking_db_v2.md) for the authoritative 16-section specification and [tracking_acceptance_policy.md](../07_guide/infra/tracking/tracking_acceptance_policy.md) for the §9 closure matrix.
