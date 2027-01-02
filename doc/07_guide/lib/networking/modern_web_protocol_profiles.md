# Modern web protocol profiles

This guide separates codec/profile support from live transport readiness.

| Layer | Supported | Production status |
|---|---|---|
| HTTP/2 | Typed bounded frame parsing, strict SETTINGS/WINDOW_UPDATE values, bounded increasing client-stream registry, overflow rejection, cancellation | Profile available; a live TLS/ALPN server requires its own evidence |
| HTTP/3 | Bounded frame parsing and atomic SETTINGS admission | Codec/profile only |
| QUIC | Bounded long-header admission, Version Negotiation emission, TLS 1.3 handshake, protected application data, ACK frames, bounded reassembly of CRYPTO and STREAM data | Not ready for use, only specs start it |
| H3 server | `H3Server` answers up to 64 connections over UDP | Not ready for use, only specs start it |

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
`H3Server` tries at most 20 packets of strangers in a second and keeps at most 8
connections whose address is not proven, and begins no more than 8 of them in 30
seconds; those that prove it do not count. Above that a client gets a Retry packet: the
server keeps nothing for it, and the client comes again with the token, which is good
for its address and 10 seconds. At most 1000 Retry packets go out in a second. A client
gets at most 25 datagrams read before its address is proven. What a stranger's datagram
allocates goes into a scratch scope (`std.nogc_async_mut.sffi.transient`) and is given
back at once, also in a compiled program. The application must not have such a scope open
around a call of the server (`h3_server_new`, `h3_server_process`, `h3_server_respond`,
`h3_server_close`): what the server keeps would be freed with it, and a later request
would crash the process.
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
then send what `quic_get_outgoing_bytes` returns. A server leaves out a packet number
now and then and ends the connection when the peer acknowledges it. Frames of a stream
that the peer gave up are not sent again, and more than 500 control frames without an
ACK end the connection.

The interpreter needs seconds for the cipher of a packet. Specs of whole exchanges
run a program of `test/fixtures/http3` as compiled code.

`H3Server` serves up to 64 clients, 16 from one IP address (ports do not count). One
more is refused with CONNECTION_REFUSED. Call `h3_server_process` until you close the
server: it returns the events of all clients, and each event names its `connection`,
which `h3_server_respond` needs with the stream. The clients take turns, one datagram
each. A client that has not finished its handshake is left after 10 seconds.

Bodies are bytes (`[u8]`) both ways. `h3_server_respond` returns an error when the
client gets no answer, for example when more than 4 MiB would wait for it. It returns
Ok when the send buffer of the socket is full: the next calls of `h3_server_process`
send the packets. The server keeps a request until it has an answer. A request
that does not reach the application gets a status: 400 when it is malformed, 413 when it
is longer than 1 MiB, 503 when the requests of its connection without an answer would
have more than 4 MiB. When all connections together have 32 MiB waiting, or those of one
address 8 MiB, each of them may have 512 KiB, for requests and again for answers, so each
of the two stays below 64 MiB. A client has 30 seconds to take the next 16 KiB of what
waits for it, or all of it when that is less, and to acknowledge what was sent before;
then the 30 seconds begin again. A slow link with a receive window far above 64 KiB can
fail the second part although it still takes data. A client that fails is left with H3_EXCESSIVE_LOAD, and
so is, without a word, one for which the socket takes no packet for 30 seconds.

A certificate has an Ed25519 or a P-256 key. `quic_config_server_tls` takes the chain
as DER, the server's own certificate first, and its private key: PKCS#8, for P-256 also
SEC1, for Ed25519 also the 32 bytes alone. A key that does not belong to the certificate
is refused, and `h3_server_new` returns a closed server. `more_identities` of the
`QuicConfig` adds certificates of the other kind; a client gets the first one whose
signature algorithm it offers, and the alert handshake_failure when it offers none.
The certificates are read once, at the start of the server.

P-256 is the kind that browsers take, but none has been tried. OpenSSL 3.5.5
has checked such a handshake and its certificate. Our own client also checks P-256
certificates, with ECDSA and SHA-256; it refuses chains with RSA or P-384 keys, which
most public authorities use.

A compiled program gives back what a client made the server allocate, except small
objects: up to 28 KB for a connection with one request, 4 KB for each further small
request, 0.1 to 0.5 MB for each MB of uploads and 0.1 MB for each MB of answers, and up to
230 MB a day without any client (measured with the Rust seed on x86_64). The process also
has about 4 billion scratch scopes, by estimate enough for years when idle but only for days
under a flood of packets; after that the server works on but gives nothing back. So restart
a server now and then. The body in an `H3DataEvent` belongs to the application. The server keeps
nothing of it, so give it back with `heap_release_sole_u8_array`
(`std.nogc_sync_mut.sffi.host_heap`) after the last use, when no other value holds it;
otherwise each upload stays in memory.

Do not put `H3Server` or `QuicServer` in front of clients, and do not advertise H3.
Missing are key updates and a change of the client's address. The list is kept in the
tracking row `http3_server_is_not_complete_2026-12-26`. Use the HTTP/1.1 and HTTP/2
servers.
