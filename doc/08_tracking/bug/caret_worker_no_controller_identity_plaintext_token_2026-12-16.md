# caret-serve worker has no controller identity check; bearer token is plaintext on loopback

- **Id:** caret_worker_no_controller_identity_plaintext_token_2026-12-16
- **Severity:** P2
- **Status:** SUPERSEDED (migrated to https://github.com/ormastes/simple-caret-suite/blob/f108486939fa36b9cd8a6eaa3a1e8f96b2996dc3/doc/08_tracking/bug/db/caret_worker_no_controller_identity_plaintext_token_2026-12-16.sdn)
- **Found by:** lane R1, 2026-12-16, second worker process (loopback only) live run

## Symptom

A controller dispatches to a registered worker with `controllerId` set to the
worker's own id and the worker's bearer token (read from that worker's
`server.sdn`). The worker's auth (`caret_session_service_v1.spl:471`,
`ctrl_ok`) accepts its own worker id, so any caller holding the worker's id
and token is accepted; the worker cannot tell which controller called. The
token crosses the loopback TCP socket in plaintext.

## Containment in place

`register-worker` refuses every address but `127.0.0.1:<port>`
(`worker-addr-not-loopback`, `caret_worker_listen_addr_check_v1`), so the
controller never sends a worker token off-host. Every `caret-serve` binds
loopback only.

## Open

Controller identity at the worker and transport security (TLS) are owner
decisions; enrollment is todo 457. Evidence:
`test/03_system/app/llm_caret/cs_orchestrator_second_worker_live_spec.spl`.
