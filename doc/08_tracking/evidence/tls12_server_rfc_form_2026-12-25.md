# TLS 1.2 server messages as RFC 5246 has them (2026-12-25)

Measured on linux_aarch64, source 0d7cb9ab64f.

| What | How | Result |
|---|---|---|
| Specs of handshake, stream, worker wait and RSA range | seed interpreter | all pass |
| Two connections, 303 client and 305 server records each | native, independent client | every record as calculated by the client, numbers in order, no key and nonce pair twice |
| Wrong Finished, ClientKeyExchange, ChangeCipherSpec (19 forms) | native, independent client | all refused with an alert, server goes on |
| Wrong records after the handshake (11 forms) | native, independent client | stream closes; close_notify is answered with a sealed one |
| Broken first records (11 forms) and one valid one | native | server goes on, next client is served |
| Slow client, stream server and HTTP worker | native | refused after 12 s at the client; the other request is answered after 9.6 s |
| openssl s_client 3, 2048 bit, loopback | native | handshake ends well with -legacy_server_connect, refused without it |

Native: LLVM, Stage 2 S2D, sha256 704e3f62cc7474c00aa578b3206190b241382d59ca1c5b7f7591258aa42b9448,
source 434c1cd960e. The compiler test matrix was not run for that Stage 2. No TLS library is linked.

Not measured: Cranelift, other hosts, the time a refusal takes, an own TLS 1.2 client (there is none).
No server of this repository offers this path today: Worker.create refuses tls_enabled.

## The native program and its client

The servers are `test/fixtures/repro/tls12_server/main.spl`. The client is not in the repository,
because it is not written in Simple. It follows RFC 5246 and RFC 5288 and uses nothing of `src/lib`.
It checks:

1. A whole handshake with TLS_RSA_WITH_AES_128_GCM_SHA256: it derives the keys itself, sends Finished as a
   protected record with number 0, and compares the server's Finished with its own calculation.
2. Every record of the server: explicit nonce equal to the record number, tag and additional data
   correct, bytes equal to its own sealing of the same plaintext. Payloads of 0 to 16384 bytes come
   back unchanged; no key and nonce pair is used twice on two connections.
3. Refusals in the handshake: Finished with another type, record type, length, trailing bytes, content,
   protection or number; ClientKeyExchange with another record type, padding, version or length, or a
   number that is not smaller than the modulus; ChangeCipherSpec with another body. It notes the alert, that
   the connection closes, and that the server serves the next client. All unusable secrets must
   give the same alert at the same place.
4. After the handshake: refused records close the stream; a sealed close_notify is answered with a sealed one.
5. A client that sends one byte a second: the time until it is refused. For the HTTP worker, that a request
   of another client that arrives meanwhile is answered afterwards.
6. Descriptors of the server process: 5 before and after 24 more failed or finished connections when the server
   closes its streams.
