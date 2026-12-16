# TODO tracking

This is the canonical TODO tracking directory. `todo_db.sdn` contains numeric
task IDs; records can cite a source marker or a curated document in this directory.
The database is not a list of one document per task.

Use the [tracking registration guide](../../07_guide/infra/tracking/sync_tracking_db_status.md)
to audit missing links and malformed records. Registration repairs preserve
existing lifecycle states. A missing file or changed description is not closure
evidence.

Tracking v2 metadata (`todo_classification`, `todo_scope_selectors`, `todo_affected_components`, `todo_acceptance`, `todo_effort`, `todo_acceptance_receipts`, `todo_disposition`, `todo_blockers`, and `todo_environments`) live as side tables inside `todo_db.sdn` — updated atomically under `FileLock` with `.wal` guard and `.csm` sidecar resealing via `simple tracking classify|estimate|acceptance|verify|close todo <id> ...` — keeping the 11-column `todos` layout unchanged. See `doc/05_design/infra/tracking/tracking_db.md` and `doc/07_guide/infra/tracking/tracking_acceptance_policy.md`.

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
