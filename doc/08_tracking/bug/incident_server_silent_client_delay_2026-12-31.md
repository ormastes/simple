# A silent client delays every request of the incident server by up to 5 s

- **Status:** open
- **Area:** `src/lib/nogc_sync_mut/http_server/server.spl` (`handle_connection_owned_v1`), used by `src/app/incident_report/server.spl`
- **Found:** 2026-12-31, in the review of TODO 793

## Behaviour

The incident server accepts and handles one connection after the other. A client
that sends no complete request, and needs no token for that, holds the server
until the read deadline ends. Three such clients delayed `GET /incident/v1/health`
by 15 s with a deadline of 5 s, and by 3.3 s with 1 s (Rust seed, interpreter).

## Why the deadline stays at 5 s

`SecureServerPolicy.read_timeout_ms` is one deadline for the request line, the
headers and the body. It also covers the server's own copying of the body byte by
byte (`TcpStream.read_exact`), so with 1 s four of six loopback requests of
262,144 bytes got `400 Failed to read request body`.

## Wanted

A hook in the shared server between the headers and the body: 1 s for the request
line and the headers, then the token check, and more time for the body only for an
authenticated client. `parse_request_with_policy_limits` and the vector parser
both read headers and body in one call, so both need it.
