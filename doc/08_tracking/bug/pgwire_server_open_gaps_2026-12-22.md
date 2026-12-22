# PostgreSQL-wire server: open gaps

**Status:** open. Found 2026-12-22 with the Rust seed
(`bin/local/simple`, 63,760,408 bytes, 2026-12-05), aarch64 Linux.

## 1. JIT lane: resident memory grows with every request

One server, one client, load average about 13:

| request | growth per request |
|---|---|
| `SELECT 1` | 13 KB |
| point SELECT by key, 1,000 rows | 57-60 KB |
| UPDATE by key | 50-115 KB |
| SELECT of 1,000 rows | about 900 KB |

104,600 requests took the process from 386 MB to 4,338 MB. In the interpreter
the same requests left it at 204 MB. Direct calls without sockets, 5,000 each:
`db.query` of a point SELECT 27 KB, an UPDATE 41 KB, encoding a one-row result
3.9 KB, building a 15-byte `[u8]` with `push` 1.1 KB. So most of it comes from the
engine's statements, and it is general to JIT temporaries rather than one
retained object. Related:
`seed_jit_option_wrapper_per_call_not_released_2026-12-22.md`.

Owner: seed JIT. Workaround: restart the server regularly (about 3 s;
acknowledged commits survived `kill -9` in three of three rounds).

## 2. Missing protocol features

- TLS: SSLRequest is answered with `N`. Statements and data are plaintext.
- Extended query protocol (Parse/Bind/Execute/Sync): SQLSTATE 0A000 and close.
  JDBC, pgx, asyncpg and server-side prepared statements need it.
- `SET`, `SHOW`, `pg_catalog`, COPY and CancelRequest.
- No per-user permissions.
- No independent client was tried: psql, psycopg and pgbench are not installed
  here. The test client was a raw-socket Python script.

## 3. Engine behaviour visible to clients (`pure_sql`)

- A SELECT without rows returns no column names, so RowDescription has 0 fields.
- An unknown function such as `version()` or `now()` returns NULL, not an error.
- An unknown column returns NULL (seen on this branch).
- A refused autocommit stays visible in memory. Two servers were started on one
  file: every INSERT of the second got `concurrent commit conflict`, yet its
  own SELECT kept returning those rows. The file held only the first server's
  rows. The same applies to any failed commit that leaves the change in memory;
  only this trigger was observed.
- One transaction per database: a client in `BEGIN` blocks all others.

## 4. Specs for code that does not exist

`PgDatabaseOwner`, `PgDispatchGate`, `PgDispatchLifecycle`, `PgWireLinuxServer`
and the `rt_pg_dispatch_*` / scalar worker files are in no source file of
`origin/main` or `origin/release/1.0.0`, and the squashed history shows no
deletion. These specs under `test/01_unit/lib/database/postgres_mimic_*` fail
completely for that reason: `database_owner` (1), `dispatch_gate` (2),
`dispatch_lifecycle` (4), `frontend_dispatcher` (4), `linux_server` (3),
`parallel_frontend_contract` (5), `scalar_dispatch_adapter` (6),
`scalar_frontend_contract` (8), `scalar_parallel_admission_contract` (4),
`scalar_runtime_abi` (1), `scalar_worker_config_contract` (2). Also
`daemon_entry_contract` (6), which demands source text for that server,
including a `0.0.0.0:5432` listener. In `secure_pgwire_server_spec`, 2 cases
need `PgDatabaseOwner`, 2 have no oracle (independent client, counters) and 3
state missing features (cancellation, per-user capabilities, TLS).
An owner has to decide between implementing that design and removing the specs.
