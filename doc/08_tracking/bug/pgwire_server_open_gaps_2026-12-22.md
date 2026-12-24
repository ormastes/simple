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
  A trial on 2026-12-23 put the pure-Simple TLS 1.3 server behind a native test
  program (not in the repository): Node and Go completed the handshake with
  X25519, but the echoed data arrived as zeros, and a client that offers only
  P-256 was refused. So it cannot carry the protocol yet.
- `SET`, `SHOW` (except `SHOW server_stats`), `pg_catalog` and COPY.
- Cancelling (done on 2026-12-24) works between rows of a SELECT, UPDATE or
  DELETE and between statements. CREATE INDEX, writing a commit to disk and
  sending a result run to their end. When all connections are in use, a cancel
  sent after an SSLRequest is refused; a plain CancelRequest works.
- Per-user permissions are all or read-only; none per table.
- A decimal value can be announced as int8: `sum` over an INTEGER column that
  also holds decimals, and arithmetic on parameters alone (`SELECT $1 + 1`).
  Text results carry the right value; binary ones are refused with `22P03`.
- The memory limit of a connection counts a result only after it was read, so
  up to 64 portals can each load a large one first.
- One transaction at a time: a client that keeps one open and sends something
  now and then blocks the others.
- psql, psycopg, JDBC and pgbench were not tried: they are not installed here.

Done on 2026-12-23: the extended query protocol (prepared statements,
parameters, text and binary), read-only users and `SHOW server_stats`. Checked
with Node `pg` 8.23 (13 checks) and Go `lib/pq` 1.12 and `pgx` 5.13 (11 checks);
those test programs are not in the repository.

## 3. Engine behaviour visible to clients (`pure_sql`)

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
including a `0.0.0.0:5432` listener. In `secure_pgwire_server_spec`, 4 of 11
cases still fail: 2 need `PgDatabaseOwner`, 1 needs an independent client in
the test environment and 1 states a missing feature (TLS).
An owner has to decide between implementing that design and removing the specs.
