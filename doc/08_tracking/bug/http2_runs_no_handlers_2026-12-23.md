# HTTP/2 answers 404 for every location with a handler

**Status:** fixed, P2. Found by reading and pinned 2026-12-23; fixed and verified 2026-12-25 (`h2_worker_handlers_repro_spec.spl`, `h2_worker_handlers_prevention_spec.spl`).

`handle_h2_recv` (`src/lib/nogc_async_mut/http_server/worker_connection_extensions.spl`)
calls `inline_static_handler` for every location. HTTP/1.1 in `worker_owner.spl`
calls the async submitter or `execute_handler_with_remote_security_context` for a
location whose `handler_type` is dynamic. So the same request runs the handler
over HTTP/1.1 and gets a 404 over HTTP/2. Until 2026-12-23 HTTP/2 even read a
file for such a location.

**Fix:** take the HTTP/1.1 dispatch for a decoded stream too: the security
context, the async registry with the stream as the place of the answer, and the
log phase. The record closes with a behavioural test of a handler over HTTP/2,
which also takes the place of case 3 of `worker_registry_route_contract_spec.spl`.
