# HTTP: a length the server cannot use is dropped, shortened or defaulted instead of refused

**Status:** FIXED (P2, verified 2026-12-27 wave1a-vp-verify)

Follows `http_chunk_size_wraps_to_last_chunk_2026-12-24`.

## Content-Length in the application servers

`src/app/portal/server.spl`, `src/app/simple_portal/server.spl` and `src/app/ui.tui_web/server.spl` read the value
with `to_int() ?? 0`. Measured on the seed, `run` and interpreted alike:

| Value | `to_int() ?? 0` | Now |
|---|---|---|
| `+5` | 5 | 400 |
| `-5` | -5, no body read | 400 |
| `5 5`, `5abc`, `0x5`, `5.0`, `5,5`, empty | 0 | 400 |
| `4294967301` | 4294967301 | 400 |
| `18446744073709551621` | 0 | 400 |
| above the limit | body skipped, request served | 413 |

A second Content-Length won over the first (now 400) and `Transfer-Encoding: chunked` was ignored (now 501).
The terminal web server had no limit and matched only the spelling `Content-Length:`.

All three now use `body_decision` from `common/net/http_core.spl`, the decision the main servers use, answer once
and close. The limit is 16384 bytes in both portals, as before, and `MAX_BODY_SIZE` in the terminal web server.

## Synchronous HTTP/2 server (`nogc_sync_mut/http_server/h2_server.spl`)

- A header block that does not decode was answered with RST_STREAM PROTOCOL_ERROR and the connection went on.
  RFC 9113 4.3 asks for a connection error: now GOAWAY COMPRESSION_ERROR, and the connection is closed.
- Each header block is decoded with a new header table, while the client was free to use one of 4096 bytes, so its
  later requests could refer to entries the server did not have. The server now announces
  SETTINGS_HEADER_TABLE_SIZE = 0.
- HEADERS on a stream that had ended, or on a lower number than one already opened, was served as a new request.
  Now RST_STREAM STREAM_CLOSED.
- A malformed HEADERS envelope (padding longer than the frame, a cut-off priority record, stream 0) was refused
  already; that is tested over a socket now. `h2_server_resource_policy_spec` was red because it expected a complete
  five-byte priority record to be refused. It now tests four bytes, a padding length followed by four, and that five
  are accepted.

## HTTP/3 header strings (`nogc_async_mut/io/quic/h3_stream.spl`)

A string longer than its block was shortened to what was there, and a length cut off in mid-integer, or missing, was
taken as it stood. Now the block is refused.

## HPACK integer (`common/hpack/varint.spl`)

The number of continuation bytes is checked before the multiplier grows, which had reached 2^63 (unused) at the
tenth. No result changes.
