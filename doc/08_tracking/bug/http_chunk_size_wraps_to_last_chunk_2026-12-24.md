# HTTP: lengths from the wire wrap (chunk size, HTTP/2 and HTTP/3 header strings)

**Status:** VERIFICATION_PENDING (P1, repaired in source)

`hex_chunk_size` (`src/lib/common/net/http_core.spl`) kept an `i32` and tested the bound 2^27 after
`value * 16 + d`. `8000000` is exactly 2^27 and passes, so one more digit gives 2^31 and wraps.

| Chunk size | Before | After |
|---|---|---|
| `7ffffff` | 134217727 | 134217727 |
| `8000000` | 134217728 | 134217728 |
| `8000001` | -1 (refused) | -1 |
| `80000000` | -2147483648 | -1 |
| `800000000` | 0, the last chunk | -1 |
| `800000005` | 5 | -1 |
| `00000000000000005` | 5 | 5 |

The same on seed `run`, seed interpreted and the self-hosted interpreter's source run by the seed.

## Effect

The asynchronous server took `800000000` for the end of the body, answered the request (404 in the test) with
`Connection: keep-alive`, and would read the bytes behind it as the next request. A proxy in front that refuses
the size, or reads it whole, disagrees about where the request ends: request smuggling. With `800000005` the
body was the next five bytes.

## Callers

- `nogc_async_mut/http_server/parser.spl`: the only product path a client reaches. It answers a negative size
  with 400; 0 and 5 were taken.
- `chunked_body_end_scan` and `decode_chunked_bounded` (same file) refuse a negative size; 0 was taken. No product
  code calls them.
- `container/providers/windows/docker_engine_codec_v3.spl`: takes at most 6 digits, so it could not wrap.

## HTTP/2 header strings (HPACK)

`common/hpack/decoder.spl` `hpack_decode` serves the synchronous (`h2_server.spl`) and asynchronous
(`h2_connection.spl`) HTTP/2 servers. Two wraps, both measured through `hpack_decode` on the seed:

- `decode_prefix_int` (`varint.spl`) allowed ten continuation bytes, and the multiplier of the tenth is 2^63.
  A negative length passed the bound and moved the offset back to the start of the field, which was then read
  again for ever, adding a header each time. A 14-byte block was killed at a 3 GB limit after 11 seconds.
- A length of 2^63 - 1 is a valid integer, but `payload_start + length > bytes.len()` wrapped and let it pass:
  the program stopped with `array index out of bounds`.

Now both are refused.
`string_codec.spl` and `huffman_h2.spl` had the second form and are repaired with it.

## HTTP/3 header strings (QPACK)

`nogc_async_mut/io/quic/h3_stream.spl` `_decode_length`, used by the QUIC server, had no limit on the number of
continuation bytes, and `decode_headers` advances by the result, so it has the same backward step. It now refuses
more than five. The length alias is measured; the endless loop itself is not. `nogc_sync_mut/http/h3/qpack_decoder.spl`
allowed nine groups and could wrap; it now allows eight.

## Other length parsers, by reading unless a spec is named

Repaired: `ws_parse_frame` in `nogc_sync_mut` and `gc_async_mut` took a negative or huge 64-bit WebSocket length for
a complete frame; the `nogc_async_mut` copy was right already. No product code calls any of the three.

Right:
- `content_length_from_text`, for the synchronous and asynchronous servers (`wire_length_overflow_spec`).
  The synchronous server answers every chunked request with 501.
- `async_proxy_parse_chunk_size` (at most 15 significant digits) and `async_proxy_parse_nonnegative_i64`.
- Chunk sizes in `http/headers.spl` (nogc_async_mut, gc_async_mut) and `nogc_sync_mut/http/http1.spl`: 15 significant digits.
- HTTP/2 frame lengths are 24 bits in an i64; `hpack_primitives.spl` stops at four continuation bytes;
  `web_h2_request_owner_v1.spl` checks a cap before it adds.
- `nogc_sync_mut/websocket/frame.spl`, which the servers use, refuses a length above 32 bits.
- Range bounds in `range.spl` and `static_file.spl`.
