# TODO tracking

This is the canonical TODO tracking directory. `todo_db.sdn` contains numeric
task IDs; records can cite a source marker or a curated document in this directory.
The database is not a list of one document per task.

Use the [tracking registration guide](../../07_guide/infra/tracking/sync_tracking_db_status.md)
to audit missing links and malformed records. Registration repairs preserve
existing lifecycle states. A missing file or changed description is not closure
evidence.

Tracking v2 metadata (`todo_classification`, `todo_scope_selectors`, `todo_affected_components`, `todo_acceptance`, `todo_effort`, `todo_acceptance_receipts`, `todo_disposition`, `todo_blockers`, and `todo_environments`) live as side tables inside `todo_db.sdn` — updated atomically under `FileLock` with `.wal` guard and `.csm` sidecar resealing via `simple tracking classify|estimate|acceptance|verify|close todo <id> ...` — keeping the 11-column `todos` layout unchanged. See `doc/05_design/infra/tracking/tracking_db.md` and `doc/07_guide/infra/tracking/tracking_acceptance_policy.md`.

## Seal, ID Immutability & Split-Repo Ownership

- **Single `.xxh3_*.csm` sidecar:** `doc/08_tracking/todo/todo_db.sdn` is sealed by a single `.xxh3_*.csm` sidecar. Whenever `todo_db.sdn` is edited outside the atomic CLI, reseal via:
  ```bash
  sh scripts/check/reseal-sdn-crc32.shs doc/08_tracking/todo/todo_db.sdn
  ```
- **Never renumber or delete numeric IDs:** Preserves historical commit-log and `plan12` cross-reference integrity (`scripts/check/check-tracking-db-unique-ids.shs` and `scripts/check/check-sdn-row-shape.shs`).
- **Root-cause ownership (§6) & satellite repos:** Compiler, toolchain, bootstrap seed, runtime, shared `src/lib/` stdlib, and `ormastes/simple`-owned P5 CI TODOs **stay in `ormastes/simple`** (with cross-links to product repos). Product-only TODOs belong in their canonical satellite repo's `doc/08_tracking/todo/` (`ormastes/simple-os`, `ormastes/simple-ide`, `ormastes/simple-browser`, `ormastes/simple-caret-suite`, `ormastes/simple-spostgre`, `ormastes/svllm`, `ormastes/simple-erp`, `ormastes/simple-payment`, `ormastes/simple-restaurant`, `ormastes/simple.nvim`).
- **Superseded tombstones:** Transferred items in `ormastes/simple` keep their numeric ID as `closed` tombstones with `todo_disposition=superseded` pointing to the destination repo's immutable 40-hex GitHub blob URL via `simple tracking migrate-repo` (see [repo_split_db_migration.md](../../07_guide/infra/tracking/repo_split_db_migration.md) and `doc/03_plan/infra/ecosystem_presentation/repo_split_db_migration_receipt_2026-12-22.sdn`).

## Open bug coverage

Run `sh scripts/check/check-open-bug-todos.shs` from the repository root.
The check reads the merged bug database and matches each valid open bug ID
to the exact `issue` field of a valid TODO in `open`, `in_progress`, `blocked`
or `verification_pending` state. A closed task can retain its history while a
new task covers outstanding verification. A link alone provides no evidence
that the bug is fixed.

Use `--selftest` for isolated fixtures or `--files TODO_DB MERGED_BUG_DB`
to check a snapshot. Exit codes are 0 for complete coverage, 1 for missing
links and 2 for invalid tables or rows.
