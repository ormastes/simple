# Secure bounded pgwire server

**Status:** PARTIAL/RED — seven of eleven live scenarios pass over a loopback
socket: startup, several commands, errors and transactions on one connection;
rejection of malformed, oversized and unsupported messages and of connections
over the limit; SCRAM-SHA-256 login and the loopback-only rule; a read-only
user that can query but change nothing; a CancelRequest that stops a running,
queued or waiting statement, also when the server is full; the counters of `SHOW server_stats`;
and data readable from the files as soon as a commit was acknowledged.

Still red: the two `PgDatabaseOwner` scenarios (no such type exists in the
source tree), the independent-client/pgbench oracle, which keeps its fail-fast
placeholder because no such client is part of the test environment, and the one
feature that is not implemented: TLS.

Prepared statements have their own specification:
`test/01_unit/lib/database/postgres_mimic_extended_spec.spl`.

**Executable SPipe:** `test/03_system/database/server/secure_pgwire_server_spec.spl`
