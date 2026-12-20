# CMM isolation and T32 MCP transport acceptance

The current-build CMM checker opens two documents in one LSP session. A macro
reference in the second document must return an explicit `result: null` when
its declaration exists only in the first document. The first document must
still resolve its declaration after the second document opens and closes.
The second document's close must clear its own diagnostics. These checks
extend the existing versioned diagnostics, completion, hover, code action,
definition, invalidation and numeric controls.

The T32 MCP native checker runs two fresh child sessions: JSON Lines followed
by Content-Length framing. Each session retains its own performance fields
under `performance_observations.transport_sessions.json_lines` or
`content_length`, including failure observations. An unattempted second
session is recorded as null rather than borrowing the first session's metrics.
Both sessions must complete protocol operations and exit normally after stdin
EOF. A failed transport fails acceptance; fresh children prevent one selected
transport mode from masking the other.

Host synthetic fixtures calibrate these assertions and receipt formatting.
They are not product execution or native qualification. Native acceptance still
requires root-admitted source-bound producer, actual Hello compile/run,
authenticated runtime/toolchain, fresh build/output hashes and materialization
receipts. CMM current-build checks retain the fixed source-root order,
`--threads 2`, and per-profile cache path; separate ABI checkouts isolate caches.
GNU, MSVC and MSVC-to-MinGW product rows remain independently unqualified until
their actual build and full acceptance receipts exist.
