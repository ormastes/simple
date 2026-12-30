# PostgreSQL mimic server architecture

Dependency direction:

`TCP/Unix transport -> PostgreSQL wire codec -> PostgresMimicServer -> PureDatabase`

The implemented session core owns startup identity, session lifecycle, simple
query dispatch, PostgreSQL command tags, SQLSTATE classification, and
transaction-status reporting. `PureDatabase` remains the sole SQL execution and
persistence owner. Transport and binary wire framing remain separate adapters.

Production composition selects `build/database/postgres_mimic_server.smf`, a
compiled `.lsm` library, or a native executable. Interpreter-mode tools connect
to or load the cached artifact; they do not interpret database hot paths.

The hosted listener is `src/app/postgres_mimic_server/wire_serve.spl`
(`--pgwire`). One loop owns the listener, all connections and the database;
sockets never block and statements run one at a time, so there are no locks.
The engine has a single transaction, so while one connection is inside
`BEGIN..COMMIT` the others' statements wait, and an owner idle for 15 s is
rolled back and disconnected. `scram.spl` holds the server side of
SCRAM-SHA-256; without a user file only loopback may be bound.

Supported: protocol 3.0 startup, simple queries (several statements per
message run as one unit), transactions, errors, NULL, int8/float8/bool/bytea/text
result types, SCRAM-SHA-256.

Not supported and not to be advertised: TLS (SSLRequest is declined), the
extended query protocol (Parse/Bind, answered with SQLSTATE 0A000), COPY,
CancelRequest, SET/SHOW, `pg_catalog`, replication, per-user permissions.
