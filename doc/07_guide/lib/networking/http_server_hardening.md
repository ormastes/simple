# HTTP Server Hardening — Shared Protocol Core

Both HTTP server transports enforce one hardening policy, implemented once in
`src/lib/common/net/http_core.spl` (`std.common.net.http_core`):

- `nogc_sync_mut/http_server` — blocking, thread-per-connection (chunked
  Transfer-Encoding fails closed with 501).
- `nogc_async_mut/http_server` — event-driven workers (chunked supported,
  decoded through the core's bounded decoder).

## What the core owns

| Concern | Function | Violation |
|---------|----------|-----------|
| Request-line length (8192 default) | limit constants + parser wiring | 431 |
| Header count (100) / header line (8192) | limit constants + parser wiring | 431 |
| Content-Length validity, duplicates, size | `body_decision(headers, max_body, allow_chunked)` | 400 / 413 |
| Chunked policy (incl. CL+TE smuggling ambiguity) | `body_decision` | 400 / 501 |
| Bounded chunked decoding | `decode_chunked_bounded(raw, max_body)` | 400 / 413 |
| Path traversal (`..`, `%2e%2e`, `//`, `\`, `%00`) | `path_is_safe(path)` | 400 |
| Route pattern matching (`:param`, `*`) | `match_route_pattern` / `extract_route_params` | — |

Key invariant on the async transport: limits fire DURING parsing, before
buffer growth — an endless request line or streamed oversized body is cut off
while incomplete, not after it has been buffered.

## Wiring map

- Sync parser `parse_request_with_limits` and router `dispatch` delegate to
  the core (`export use` keeps the historical import paths working).
- Async `HttpRequestParser.new()` uses the shared defaults;
  `HttpRequestParser.with_limits(...)` overrides per server.
- Async `AsyncRouter.route` rejects unsafe paths BEFORE location matching;
  the worker maps that to a 400 and re-checks the path in its inline static
  handler before `root + path` concatenation (defence in depth).
- Async worker dispatch: `handler_type == "static"`/`""` uses the inline
  static fast path; anything else dispatches through `HandlerRegistry` under
  a server-established task security context
  (`dispatch_with_task_remote_security_context`) — client permission headers
  are never authority.

## Deployment rule

The synchronous HTTP/2 transport now bounds individual frame payloads, HPACK
header-block accumulation, request bodies, concurrent stream entries,
and response bodies. It also strips connection-specific, pseudo, framing, and
control-bearing application response headers and applies the baseline security
headers on its canonical response path. Oversized stream material is reset;
invalid policy fails closed before reading the connection. Per-stream byte
builders append fragments without repeatedly copying the accumulated body;
the stream owner retains at most the configured concurrent entries and
reclaims them on dispatch or reset. Stream-table scans are therefore bounded
by that explicit admission limit. CONTINUATION ownership, stream-zero rules,
fixed control-frame sizes, and nonzero WINDOW_UPDATE increments fail closed.

The HTTP/2 implementation still does not provide complete flow-control
backpressure or production TLS ownership. Until those lifecycle features are
complete, terminate TLS/H2 at a mature edge proxy and expose these servers on
private HTTP/1.1 only. See the assessment:
`doc/01_research/local/simple_enterprise_suite_assessment_2026-08-14.md` §3.

A runtime error in a handler ends its worker. By default (`auto_supervise = true`
in `ServerConfig`), `start()` runs a background supervisor thread that reads worker
socket reports, closes the connections of a failed worker (those clients get no
answer), and starts another worker automatically — even when the program calls
neither `wait()` nor `supervise()`. `stop()` and `cancel()` cleanly stop and join
the background supervisor thread together with all current workers. Callers that
need deterministic manual supervision (for example with synthetic timestamps in
tests) may set `config.auto_supervise = false` and call `wait()` or
`server.supervise(now_ms)` directly. After 10 restarts in 60 seconds the next one
waits. Each restart waits until the new worker is ready, at most 30 seconds; when
that start fails, the next supervision pass sees it. `is_ready()` is false while a
worker is missing.

This works in the interpreter only. In a native program such an error ends the whole
process, so run a native server under something that starts it again, for example a
systemd service with `Restart=on-failure`.

The async worker counts connections and shares by the address of the peer.
Above half of a limit an address gets an eighth of it. Behind a proxy all clients
have the address of the proxy, so name it in `trusted_proxies`: it may then use
the whole of a worker's limits, and to share them among its clients is its job.
One address in the list can take every place, so name only your own proxies. The
rate limit then counts by the last address in `X-Forwarded-For` that is no trusted
proxy, so the proxy must append to that header or overwrite it. Give a proxy with
an IPv6 address a network (/64) of its own: other hosts there count as one client
with it. A
connection that does not take its answers is closed while room for them is
scarce, also when it is the proxy's.

An async handler needs a time limit of its own for what it waits for. The worker
stops waiting for the handler after ten minutes and answers 503.

A handler can give 32 MiB in memory at most, over HTTP/1.1 and HTTP/2; the client
gets 500 above that. The size counts before compression, so a large text that would shrink
is refused too. Serve larger answers from a file. A 503 does not say that nothing
was done: the handler may have run, and its answer found no room.
The answers that wait on all connections of a worker take 256 MiB at most. An answer
below 16 KiB on HTTP/1.1 is not counted there; `max_connections` bounds those, at
10000 connections up to 160 MiB more.

## Specs (evidence)

- `test/01_unit/lib/common/net/http_core_spec.spl` — core policy corpus.
- `test/01_unit/lib/http_server/{parser_limits,path_safety,chunked_rejection}_spec.spl` — sync transport.
- `test/01_unit/lib/nogc_async_mut/http_server/async_{parser_limits,path_safety,dynamic_dispatch}_spec.spl` — async transport.
- `test/01_unit/lib/nogc_async_mut/http_server/websocket_endpoint_spec.spl` — WebSocket
  endpoints, see `websocket_endpoints.md`.
- `test/01_unit/lib/http/h2/h2_server_resource_policy_spec.spl` — HTTP/2
  production defaults and overflow-safe accumulation boundaries.
- `test/03_system/app/enterprise/store_web_harden_spec.spl` — the store web
  app consuming this core live: unauthenticated denial, HTML escaping, shared
  security headers, http_core limit/traversal gating (manual:
  `doc/06_spec/store_web_harden_spec.md`).

Known gaps (tracked in `.spipe/simple_enterprise_suite/state.md`): the
tier-copied `std.http.{limits,path_security}` modules overlap this policy and
should be unified onto the core; a live-socket system spec for dynamic
dispatch is still pending.
