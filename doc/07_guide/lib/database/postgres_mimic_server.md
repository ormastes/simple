# PostgreSQL mimic server

Use `std.database.postgres_mimic.PostgresMimicServer` for PostgreSQL-like
session and simple-query behavior backed by pure-Simple `PureDatabase`.

Compatibility currently covers startup metadata, authentication-ok semantics,
simple and prepared queries, row sets, command completion, SQLSTATE errors, transaction
status, and termination. It is not a
drop-in PostgreSQL server: see "Network server" for what clients can use.

Compiled application entrypoints should use `postgres_mimic_open`,
`postgres_mimic_startup`, `postgres_mimic_simple_query`, and
`postgres_mimic_close`. These free façades keep method resolution inside the
database owner module and avoid the current cross-module MIR limitation.

For production, use the cached database SMF/LSM or native artifact selected by
`std.database.deployment`. Interpreter-mode callers should still use that
compiled artifact. Direct source execution is a development fallback only.

Compiled entrypoint source: `src/app/postgres_mimic_server/main.spl`. Build it
to `build/database/postgres_mimic_server.smf` (or a native executable), cache
the artifact, and invoke it with `--db <path> --query <sql>`.

## Network server

```bash
MAIN=src/app/postgres_mimic_server/main.spl
PGPASSWORD=... simple run $MAIN --make-user erp >> users.scram   # no password is stored
simple run $MAIN --pgwire 127.0.0.1:5432 --db data/company.pdb --auth-file users.scram
```

- Without `--auth-file` every user is accepted and only loopback may be bound.
- There is no TLS. Passwords are never sent, but statements and results are
  readable on the network: stay on loopback or use an SSH/VPN tunnel.
- Every authenticated user has full access to the database, unless its line in
  the users file ends with ` read-only`: such a user can only run queries
  (anything else gets 42501).
- Statements may have parameters (`$1`, `$2`), as text or binary. Their values
  never become SQL text. Tried on 2026-12-23: Node `pg` 8.23, Go `lib/pq` 1.12
  and `pgx` 5.13. Not tried: psql, psycopg, JDBC, pgbench.
- A parameter without a declared type takes the type of the column it is stored
  in or compared with. An integer is reported as `bigint`, a real as `float8`.
- A computed column without a value is reported as `text` when a driver asks
  for the types before it binds values.
- A driver can cancel a running SELECT, UPDATE or DELETE (57014); nothing it
  changed is kept. Everything runs in one loop, so a long statement still makes
  the other clients wait: set a query timeout that cancels in the driver.
- `SHOW server_stats` returns the counters since the start: connections, logins,
  refusals, protocol errors, timeouts, statements, errors, commits, rollbacks.
  Other `SHOW` and all `SET` commands are refused.
- A result over 8 MiB is refused (54000), a statement over 1 MiB closes the
  connection, and there are at most 128 connections.
- Run one server per database file. Nothing prevents a second one; its writes
  are refused (40001) but it answers queries from outdated data.
- Do not set `SIMPLE_EXECUTION_MODE=interpret` for real use: it is 25-90 times
  slower. The default JIT lane keeps growing in memory, so restart the server
  regularly; see
  `doc/08_tracking/bug/pgwire_server_open_gaps_2026-12-22.md`.

`--listen` is a different, unauthenticated benchmark protocol (one command per
connection) and binds loopback only.
