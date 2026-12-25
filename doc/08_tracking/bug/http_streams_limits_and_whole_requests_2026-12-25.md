# HTTP/2 and HTTP/3 servers: limits that were announced but not kept, and requests taken before they were whole

**Status:** VERIFICATION_PENDING (P2, repaired in source)

Follows `http_streams_served_again_and_length_readers_2026-12-24`. All results were measured on the seed.

## Both HTTP/2 servers

- **Header list.** A block may name a stored field many times, so a small block can stand for a very long list.
  The limit of the list applied only after the whole list had been built. `hpack_decode_bounded` counts while it
  decodes: above the limit it keeps no field, but it reads the block to its end, so that the header table stays the
  client's and the connection can go on.
- **CONTINUATION frames** without content did not count for any limit. More than 64 for one block, empty or not, end the
  connection with ENHANCE_YOUR_CALM; four full ones hold the largest block.

## Asynchronous server (`nogc_async_mut/http_server/h2_connection.spl`)

| Case | Before | Now (RFC 9113) |
|---|---|---|
| a stream that is answered, reset or refused | its entry and body stay until the connection ends | forgotten |
| more than the announced 100 open streams | served | RST_STREAM REFUSED_STREAM; the block still goes through the header table |
| a request on a lower number than one already opened | GOAWAY | RST_STREAM STREAM_CLOSED, the connection goes on |
| more data than the window of the stream | kept | RST_STREAM FLOW_CONTROL_ERROR |
| data on a stream that was never opened | RST_STREAM | GOAWAY PROTOCOL_ERROR |
| a request that is reset before it is handled | handled | not handled |
| a response header of 127 bytes or more | the client cannot read the block | the length is coded as RFC 7541 5.1 has it |
| response header names, connection headers | sent as given | in lower case, without the connection headers |
| a response body or header block above 16384 bytes | one frame | frames of at most 16384 bytes |

## Synchronous server (`nogc_sync_mut/http_server/h2_server.spl`)

- The connection window was not given back for the last DATA frame of a body, nor for data that was refused or came
  too late, and the window of a stream was never given back: a body above 65535 bytes stopped at this server. Now it
  gives both back.
- An empty DATA frame was answered with a WINDOW_UPDATE of 0, which is an error. A frame above the window and data
  on a stream that was never opened end the connection. Padding is no longer taken for a part of the body.

## QUIC and HTTP/3 (`nogc_async_mut/quic`, `nogc_async_mut/io/quic`)

- Data that the client sent again was appended again, and data behind a gap was taken as if nothing were missing.
  Now a stream takes each byte once and in order.
- The server reported a request with its first piece and never reported the rest of the body. Now it reports the
  request when the stream has ended, with the whole body. A stream that ends inside a frame gives no request.

## Synchronous proxy (`nogc_sync_mut/http_server/proxy.spl`)

The status line and the headers went to the client one by one while they were still being checked, so a refusal came
after a part of the answer. Now they are sent together after the last check.
