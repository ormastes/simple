# TODO Work Claims (`todo_work_claims`)

Concurrent agents and sessions must not duplicate work on the same TODO item.
An item being actively worked on has a `working` row in the `todo_work_claims`
side table of `doc/08_tracking/todo/todo_db.sdn`. Helper:
`sh scripts/check/todo-claim.shs` (companion to `scripts/check/bug-claim.shs`
and `doc/07_guide/infra/tracking/bug_fix_claims.md`).

## Schema

The main `todos` table keeps its exact 11-column shape (required by
`check-tracking-doc-registration.shs` and `todo-scan`):

```sdn
todos |id, keyword, area, priority, description, file, line, issue, blocked, status, valid|
```

The append-only ownership side table sits after a blank line in
`doc/08_tracking/todo/todo_db.sdn`:

```sdn
todo_work_claims |todo_id, state, session_id, claimed_at, heartbeat_at, prev_status, note|
```

- **todo_id**: Numeric ID from `todos`.
- **state**: `working` | `waiting_verify` | `released` | `done`.
- **session_id**: Short session/agent/lane identifier showing who is working
  (for example `antigravity-win-rel100-736605f6` or `a6dffc9c/p4-win`).
- **claimed_at / heartbeat_at**: ISO-8601 UTC (`YYYY-MM-DDTHH:MM:SSZ`).
- **prev_status**: Prior `todos.status` (`open` or `blocked`).
- **note**: Quoted single-line context (lane, PR number, or required check).

### Main-table status rule

- When claiming an `open` TODO, `todos.status` flips to `in_progress` and
  reverts to `open` on `release` or `reap` (or becomes `closed` on `done`).
- When claiming a `blocked` TODO (for example, unblocking a bootstrap or
  verification blocker), `todos.status` stays `blocked` so linked tracking docs
  remain consistent, while the active `working` row in `todo_work_claims`
  identifies the active session and blocks rival claims (exit 3).

## Commands

| Command | Effect |
|---------|--------|
| `claim <todo_id> <session_id> [note]` | Claim one TODO; exit 3 if another live session holds it; exit 4 if closed/unknown |
| `claim-many <session_id> <note> <id1> [id2 ...]` | Atomically claim a batch of TODOs under one lock and one `.csm` reseal |
| `heartbeat <todo_id> <session_id>` | Refresh `heartbeat_at` on one active claim |
| `heartbeat-session <session_id>` | Refresh `heartbeat_at` on every active claim held by `<session_id>` |
| `release <todo_id> <session_id>` | Release claim and restore `prev_status` |
| `release-many <session_id> <id1> [id2 ...]` | Atomically release a batch of claims held by `<session_id>` |
| `done <todo_id> <session_id> [--pr <n> \| <n>]` | Close TODO (`status=closed`) and append `done` claim row |
| `wait-verify <todo_id> <session_id> <check>` | Record `waiting_verify` handoff with required verification check |
| `check <todo_id>` | Read-only consistency check of main status vs active claim |
| `status <todo_id>` | Print active claim state, session, timestamps, `live`/`STALE`, and main status |
| `list` / `list-active` | List all TODOs with an active `working` claim |
| `reap [--max-age 24h] [--report]` | Report or revert stale (`>24h` without heartbeat) or orphan claims |
| `show <todo_id> --intent for_working\|not_for_working [--session <id>] [--note <n>]` | Show TODO row and claim status; atomically claims when `--intent for_working` |
| `--selftest` | Run self-contained fixture tests |

## Library API

In Simple code (`std.nogc_sync_mut.database.todo` / `std.nogc_sync_mut.database.bug`):

- `TodoDatabase.active_claim(id)`, `TodoDatabase.working_by(id)`, `TodoDatabase.active_claims()`
- `BugDatabase.active_claim(id)`, `BugDatabase.working_by(id)`, `BugDatabase.active_claims()`
- `todo-scan` preserves `todo_work_claims` and v2 `todo_*` side tables across rescans; `todo-gen` renders a
  `## Working (session, since)` section and `[working: <session>]` tags in `doc/TODO.md`.

## Tracking v2 Side Tables & §9 Closure

Explicit applicability, 18-family root/affected component, 16-value `work_kind`,
minute-based effort estimates (`todo_effort`), acceptance criteria (`todo_acceptance`),
and passing receipts (`todo_acceptance_receipts`) live in side tables inside
`doc/08_tracking/todo/todo_db.sdn` (written atomically under `FileLock` with
`.wal` check and `.csm` sidecar resealing). Fix/completion closures MUST pass
`simple tracking close todo <todo_id> ...` under
[tracking_acceptance_policy.md](tracking_acceptance_policy.md) and
[tracking_db_v2.md](../../../05_design/infra/tracking/tracking_db_v2.md).
