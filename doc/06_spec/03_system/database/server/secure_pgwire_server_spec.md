# Secure bounded pgwire server

**Status:** PARTIAL/RED — four live scenarios pass over a loopback socket:
startup, several commands, errors and transactions on one connection;
rejection of malformed, oversized and unsupported messages and of connections
over the limit; SCRAM-SHA-256 login and the loopback-only rule; and data
readable from the files as soon as a commit was acknowledged.

Still red: the two `PgDatabaseOwner` scenarios (no such type exists in the
source tree) and the independent-client/pgbench and resource-counter oracles,
which keep their fail-fast placeholders. Three scenarios fail because the
feature is not implemented: TLS, cancellation and per-user capabilities.

**Executable SPipe:** `test/03_system/database/server/secure_pgwire_server_spec.spl`
