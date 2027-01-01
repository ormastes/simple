# Modern web protocol profiles

This guide separates codec/profile support from live transport readiness.

| Layer | Supported | Production status |
|---|---|---|
| HTTP/2 | Typed bounded frame parsing, strict SETTINGS/WINDOW_UPDATE values, bounded increasing client-stream registry, overflow rejection, cancellation | Profile available; a live TLS/ALPN server requires its own evidence |
| HTTP/3 | Bounded frame parsing and atomic SETTINGS admission | Codec/profile only |
| QUIC | Bounded long-header admission, Version Negotiation emission, TLS 1.3 handshake, protected application data, ACK frames, bounded reassembly of CRYPTO and STREAM data | Not ready for use, only specs start it |
| H3 server | `H3Server` answers one connection over UDP | Not ready for use, only specs start it |

## HTTP/2 parser contract

Use `h2_parse_frame_bounded(bytes, offset, max_frame_size)`. Its result is one
of `Complete(frame, consumed)`, `Incomplete(required_bytes)`,
`Ignored(consumed)`, or `Rejected(reason)`. Unknown extensions must advance by
the reported byte count. Retain bytes only for `Incomplete`; close or send the
appropriate protocol error for `Rejected`.

The default parser caps incoming frames at 16 KiB. SETTINGS entries are capped
at 64, initial windows cannot exceed 2^31-1, frame sizes must stay in the RFC
range, and WINDOW_UPDATE zero is rejected. Client stream admission accepts only
strictly increasing positive odd IDs, stops at the configured registry limit,
and refuses all new streams after cancellation/GOAWAY.

HPACK Huffman codes and lengths are immutable table owners in separate modules.
Decode uses one prefix trie, so work is linear in supplied bits rather than a
257-symbol scan for every output symbol.

## HTTP/3 frame contract

Use `h3_frame_parse_bounded` for a caller-selected payload budget; the default
is one MiB. `h3_settings_decode_strict` either returns the complete settings set
or an error. It rejects truncation, duplicates, forbidden HTTP/2 setting IDs,
and more than 64 settings. The compatibility decoder returns an empty list on
any strict error and never exposes a partial configuration.

QPACK uses the static table of RFC 9204 only. `QpackCodec` (`H3Server`) also reads
Huffman strings; it refuses a header block with a dynamic table reference, an
unknown index, or more than 64 KiB of fields (32 bytes are added per field).
Field names must be lowercase tokens and values must have no control characters.
A request with a missing, repeated, unknown or misplaced pseudo-header, or with
DATA before HEADERS, is rejected. `h3_server_respond` sends status 500 without a
body when a response header is not a valid field.

## QUIC authority boundary

Public header parsing is structural only. `quic/quic_connection.spl` owns a
connection: it opens, reads and makes protected packets. All frames of RFC 9000
are parsed; a malformed or forbidden one, and an ACK for a packet that was not
sent, end the connection with CONNECTION_CLOSE, once. A packet that asks for it is acknowledged at once, with
the ranges of the last 62 packet numbers.

What an unknown sender can cause is bounded. A datagram below 1200 bytes, another
version than 1 or a packet that fails authentication gets no answer and no state.
A datagram above 1500 bytes is dropped, and the rest of one after three bad packets.
`H3Server` tries at most 20 packets of strangers in a second.
Before a Handshake packet arrives, the server sends at most three times the bytes
it got. A connection keeps at most 16 KiB of ClientHello and 128 gaps for each
stream. The peer may send 64 KiB on a stream and 1 MiB in all ahead of what the
application has taken, and have 100 streams of each direction open; more ends the
connection. `quic_take_stream_events` and `quic_stream_recv_bytes` take the same
bytes, each once, and that raises the limits.

`quic_stream_send_bytes` queues data, which goes out as the limits of the peer
allow. It returns -1 when more than 4 MiB would wait on the connection.

Loss recovery follows RFC 9002: a packet is lost when one sent three later has an
ACK, or 9/8 of a round trip after it was sent, and its frames go into a new packet.
Without news the oldest two are repeated, each time after twice the wait. A NewReno
window limits what is sent. Call `quic_check_timeout` after `quic_timeout_millis`,
then send what `quic_get_outgoing_bytes` returns.

The interpreter needs seconds for the cipher of a packet. Specs of whole exchanges
run a program of `test/fixtures/http3` as compiled code.

`H3Server` listens again when its connection ends, for whatever reason: call
`h3_server_process` until you close the server. A client that has not finished its
handshake is left after 10 seconds. If its address is not proven it gives way after
one second to a new client whose ClientHello is accepted. `h3_server_respond` returns an error when the client gets
no answer, for example when more than 4 MiB would wait for it. A request that is
malformed, longer than 1 MiB or given up by the client gets RESET_STREAM and does not
reach the application. So does one that would bring the incomplete requests of the
connection above 4 MiB.

Do not put `H3Server` or `QuicServer` in front of clients, and do not advertise
H3. Missing are more than one connection for a server and request bodies that are
not UTF-8. The list is
kept in the tracking row `http3_server_is_not_complete_2026-12-26`. Use the HTTP/1.1
and HTTP/2 servers.
