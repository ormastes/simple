# Feature Tracking

Feature tracking records feature requests, current feature work, and done
feature evidence. Requirements still live under `doc/02_requirements/feature/`;
this folder tracks workflow state and external task-system links.

## Files

| File | Purpose |
|------|---------|
| `feature_db.sdn` | Source of truth for feature tracking rows (frozen 27-col `features` + 8 `feature_*` v2 side tables; currently no `.csm` sidecar; never renumber/delete IDs) |
| `feature.md` | Generated compatibility group/status index |
| `lifecycle_feature.md` | Generated canonical lifecycle counts, intake and per-ID raw status |
| `request_feature.md` | Generated requested-feature list |
| `current_feature.md` | Generated current-work list |
| `done_feature.md` | Generated done-feature list |
| `group/*.md` | Generated per-group/device/component pages |
| `TEMPLATE.md` | Manual row/entry guidance |

A full SPipe test sweep writes its generated spec snapshot and pages under
`build/tracking/spipe/`; it does not rewrite the canonical workflow table or
its generated tracking pages. The pure-Simple and bootstrap test generators use the same evidence root.
Regenerate canonical tracking pages explicitly with `bin/simple feature-gen`;
its pure-Simple command reads `feature_intake`, counts canonical lifecycle
statuses and reports original intake status. To preview an alternate database
without altering canonical reports, pass both `--db=<path>` and
`--output=<directory>`.
Do not infer workflow transitions from a test sweep. Test outcomes are observations, not lifecycle
transitions or proof of feature acceptance.

## Lifecycle

`request` means the feature is proposed or imported from GitHub/another task
system. `current` means accepted or actively being worked. `done` is reserved
for rows with complete pipeline evidence. `blocked` and `rejected` are terminal
or waiting states with a note in the description or external issue.

During the reader/writer compatibility rollout, new requests use `open` with
`feature_intake.intake_state=proposed`. The intake side table keeps
`feature_id`, `intake_state`, `raw_status`, and `recorded_at` together; a `current`
legacy record becomes `open`/`accepted` unless explicit active ownership
justifies `in_progress`. The primary table retains its 27-column layout.

`done` (canonical `closed` with completed disposition) requires these fields to be populated:

`requirement`, `research`, `plan`, `architecture`, `design`, `system_spec`,
`spec_doc`, and `implementation`.

Run `bin/simple tracking check --kind=feature` before marking a row done.

## GitHub And Other Systems

GitHub is the primary external task system. Store external references in
`external_system`, `external_id`, `external_url`, and `last_synced_at`.

Other task managers should use the same fields and adapter shape. Do not add a
new local tracking folder for each external system.

## Tracking v2 Side Tables (`feature_*`)

Explicit applicability, 14-dimension scope selectors, 18-family root/affected components, 16 work kinds, minute-based effort estimates, acceptance criteria/receipts, dispositions, and blockers are stored in the 8 `feature_*` side tables inside `feature_db.sdn` (`feature_classification`, `feature_scope_selectors`, `feature_affected_components`, `feature_acceptance`, `feature_effort`, `feature_acceptance_receipts`, `feature_disposition`, `feature_blockers`) under `FileLock` + byte-preserving atomic writes so the 27-column `features` layout remains unchanged (`feature_db.sdn` currently carries **no** `.csm` sidecar). Manage via `simple tracking classify|estimate|acceptance|verify|close feature <id> ...` (see `doc/05_design/infra/tracking/tracking_db.md` and `doc/07_guide/infra/tracking/tracking_acceptance_policy.md`).

## Split-Repo Ownership & Superseded Features

- **Never renumber or delete feature IDs:** Preserves commit-log, spec, and requirement cross-reference integrity.
- **Root-cause ownership (§6) & satellite repos:** Compiler, toolchain, bootstrap seed, runtime, shared `src/lib/` stdlib, and `ormastes/simple`-owned P5 CI features **stay in `ormastes/simple`** (with cross-links to product repos). Product-only features belong in their canonical satellite repo's `doc/08_tracking/feature/` (`ormastes/simple-os`, `ormastes/simple-ide`, `ormastes/simple-browser`, `ormastes/simple-caret-suite`, `ormastes/simple-spostgre`, `ormastes/svllm`, `ormastes/simple-erp`, `ormastes/simple-payment`, `ormastes/simple-restaurant`, `ormastes/simple.nvim`).
- **Superseded tombstones:** Transferred features in `ormastes/simple` keep their ID with `status=closed`, `external_system=github`, `external_id=<dest_repo>:<id>`, `external_url` + `feature_disposition=superseded` pointing to the destination repo's immutable 40-hex GitHub blob URL via `simple tracking migrate-repo` (see [repo_split_db_migration.md](../../07_guide/infra/tracking/repo_split_db_migration.md) and `doc/03_plan/infra/ecosystem_presentation/repo_split_db_migration_receipt_2026-12-22.sdn`).
