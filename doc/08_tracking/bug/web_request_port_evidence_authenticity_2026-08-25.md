# Web request-port evidence authenticity gap

Status: CLOSED (P3) — Fixed in Wave C2-B (`2026-12-20`): added fail-closed `simple.web-server-request-port/v2` schema validation to `scripts/check/check-web-server-request-port-evidence.shs`, unsigned v2 proof emission to `test/fixture/net/simple_http_server.spl`, and reproducer + prevention specs (`test/01_unit/scripts/web_request_port_evidence_v2_spec.spl`, `test/01_unit/scripts/web_request_port_evidence_v2_prevention_spec.spl`).

The current generic external receipt can authenticate a reviewer's signature,
but a proposed lane-specific producer was rejected because it accepted an
arbitrary executable and source file, trusted producer-authored lifecycle
claims, and did not retain kernel-observed proof that the request and response
bytes crossed the server-owned loopback socket. It also allowed unsafe output
paths and did not bind a clean Git source closure through canonical Stage 4 to
the executable under test.

The next implementation must use a new versioned acceptance contract while
preserving legacy v1 receipt parsing. It must:

- select a declared committed production entry (candidate:
  `test/fixture/net/simple_http_server.spl`, or a separately approved app
  entry), require its relevant working-tree sources to equal `HEAD`, and build
  it with the retained canonical Stage-4 compiler/provenance in a closed
  environment;
- retain the exact build recipe, source closure, compiler/version, provenance,
  and executable hashes;
- retain server-received request bytes and client-received response bytes plus
  kernel-observed accept/read/write evidence bound to the server PID/socket;
- use monotonic timestamps for readiness, request, response, stop start/end,
  and enforce bounded stop, no descendants, and no remaining listener;
- write only to a fresh, repository-contained directory with no symlinked
  ancestors; and
- emit an unsigned bundle which is authenticated before any attachment is
  loaded or executed. The producer must not sign or promote the ledger row.

Direct handler calls, shell/`nc` fixture servers, arbitrary caller-supplied
executables, and producer-authored PASS counters are not production evidence.


## Triage 2026-11-13 (P3 tools lane)
No code change this lane; the record's implementation grant stands — the next
implementation must use a new versioned acceptance contract (declared
committed entry, closed-environment build, retained byte evidence bound to
PID/socket, monotonic timestamps, fresh repo-contained directory, unsigned
bundle authenticated before load). Producer-authored PASS counters and shell
fixtures are not production evidence, so no partial/synthetic change was made.

## 2026-12-19 Wontfix Audit — Reopened in Core Simple

- Reopened `wontfix -> open` and reclassified `apps.browser -> testing.sspec` (`root_owner_ref=scripts/check/check-web-server-request-port-evidence.shs`, matching linked `todo:1435`; `doc/08_tracking/evidence/audit_wontfix_close_reopen_2026-12-19.md`).
- Loopback HTTP server request/port evidence authenticity belongs to core `ormastes/simple` (`scripts/check/check-web-server-request-port-evidence.shs` and `test/fixture/net/simple_http_server.spl`), not `simple-browser`.

## Resolution 2026-12-20 (Wave C2-B)

1. Extended `scripts/check/check-web-server-request-port-evidence.shs` to support fail-closed `simple.web-server-request-port/v2` bundles while preserving legacy `v1` compatibility:
   - enforces declared committed source allowlist (`test/fixture/net/simple_http_server.spl`, `src/app/simple_lab/lab_server.spl`, `src/app/http_server/main.spl`) and verifies clean working-tree + staged `HEAD` SHA-256 identity;
   - enforces repository-contained artifact paths with a non-symlinked ancestor directory walk;
   - enforces monotonic `started_mono_ns <= ready_mono_ns <= request_mono_ns <= response_mono_ns <= stop_start_mono_ns <= stop_end_mono_ns`, bounded `(stop_end_mono_ns - stop_start_mono_ns) <= stop_timeout_ms * 1_000_000`, and `post_stop_listener_count == 0`, `post_stop_process_count == 0`, `post_stop_descendant_count == 0`;
   - binds kernel-observed `kernel_accept_pid`, `kernel_read_pid`, `kernel_write_pid` to `server_pid`, socket IDs (`kernel_listener_socket_id`, `kernel_conn_socket_id`), loopback endpoints, and exact byte counts/hashes;
   - rejects producer-signed/promotion fields (`reviewer_signature`, `signature`, `final_verdict`, `ledger_status`, etc.) and requires `bundle_auth_state=unsigned` plus `v2` toolchain/target provenance (`compiler_version`, `compiler_sha256`, `stage_provenance`).
2. Updated `test/fixture/net/simple_http_server.spl` to emit unsigned `v2` monotonic/PID/socket proof fields via `SIMPLE_TEST_HTTP_PROOF_FILE` and optional server-received request capture via `SIMPLE_TEST_HTTP_RECEIVED_REQ_FILE`.
3. Extended `test/01_unit/scripts/web_server_request_port_evidence_test.shs` (`PASS`) and added `test/01_unit/scripts/web_request_port_evidence_v2_spec.spl` (`3/3 PASS`) + `test/01_unit/scripts/web_request_port_evidence_v2_prevention_spec.spl` (`2/2 PASS`).
