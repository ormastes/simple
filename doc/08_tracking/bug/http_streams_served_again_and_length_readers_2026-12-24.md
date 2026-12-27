# HTTP/2 and HTTP/3: ended or refused streams are served, the header table is not kept per connection, and three length readers accept unusable values

**Status:** FIXED (P2, verified 2026-12-27 wave1a-vp-verify)

Follows `http_unusable_lengths_not_refused_2026-12-24`. All results were measured on the seed.

## Asynchronous HTTP/2 server (`nogc_async_mut/http_server/h2_connection.spl`)

| The client sends | Before | Now (RFC 9113 5.1, 5.1.1) |
|---|---|---|
| a second request on a stream that has ended | frame kept, no answer | one RST_STREAM STREAM_CLOSED |
| data on a stream that has ended | kept in memory, no answer | one RST_STREAM STREAM_CLOSED, the rest ignored |
| a reset, then HEADERS on that stream | could be served | ignored |
| a reset, then data that ends the stream | served | ignored |
| a request on a lower number than one already opened | served | GOAWAY PROTOCOL_ERROR |
| a request on an even number | served | GOAWAY PROTOCOL_ERROR |

The request of a stream that has ended was already served only once. The
connection window is given back for ignored data too.

## The header table of a connection (both HTTP/2 servers)

HPACK has one dynamic table per connection, and it follows the header blocks in the order of arrival (RFC 9113 4.3).

- The asynchronous server had one decoder but used it when a request was complete. A client that sent request 3
  while request 1 waited for its body, or that reset request 1, lost the connection with COMPRESSION_ERROR. Now a
  block is decoded when it ends, also on a stream that is refused or reset. Trailers in more than one frame, which
  were cut off, are read whole. The decoded list is limited to 65536 bytes, as it was when the request was built.
- The synchronous server decoded each block with a new table and announced a table size of 0, which does not hold
  for requests sent before the client has seen it: a second request in the first flight that named a stored field
  lost the connection. Now it has one decoder, which also takes the blocks of refused streams, continued ones
  included (their CONTINUATION frames had been taken for a protocol error or left the connection waiting).
  With that the size of 0 serves no purpose, and the default of 4096 bytes applies, as in the asynchronous server.

A block above the limit is not decoded, so it ends the connection.

## Synchronous HTTP/2 server (`nogc_sync_mut/http_server/h2_server.spl`)

- A body above the limit was refused, but a later small piece could complete the request without the refused one, and
  it was served. Now the stream is dropped with the refusal.
- A request on an even number is answered with GOAWAY PROTOCOL_ERROR.
- The decoded header list of a request is limited to `max_header_block` (65536) bytes.

## QUIC server (`nogc_async_mut/quic/h3_server.spl`)

A request was reported again for every later piece of its stream: three pieces, three requests. Now once.

## Length readers

- Browser WebSocket (`browser_engine/net/ws_frame_codec.spl`): the high four bytes of a 64-bit length were ignored,
  so 2^32+2 read as 2. Such a frame is now an error.
- Synchronous proxy (`nogc_sync_mut/http_server/proxy.spl`): an upstream Content-Length that is signed, not a number,
  empty or beyond 64 bits was passed on, and so were two that differ. Now the answer is refused, as one above the
  limit was already.
- `get_content_length` in the three `http/headers.spl`: `+5` read as 5, and `-5` as -5 in the copy that was tried
  with it. Now -1, like other unusable values.

The last two use the new `decimal_length` in `common/net/http_core.spl`: digits only, at most 18 significant ones.
