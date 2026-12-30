# The async HTTP server cannot complete a TLS handshake

**Status:** open. Found 2026-12-22. Put a TLS-terminating proxy in front.
Since 2026-12-23 `HttpServer.start()` refuses `tls_enabled` and names this record.

**Owner:** `src/lib/nogc_async_mut/io/tls_io.spl`, `tls_handshake.spl`.

Repro: start `HttpServer` with `tls_enabled`, an RSA 2048 certificate and
`tls_min_version = "1.2"`, then
`openssl s_client -connect HOST:PORT -tls1_2 -cipher AES128-GCM-SHA256`.
The server says it listens on https; the client gets no ServerHello
(`unexpected eof while reading`).

Observed, in the order the handshake meets them. Items 2 to 4 were seen with
experimental patches that are not in the tree:

1. `recv_exact` reads through the driver's text view, which is empty for binary
   records, so the ClientHello is never seen.
2. ServerHello carries no `renegotiation_info`. OpenSSL 3 aborts with `unsafe
   legacy renegotiation disabled` unless `-legacy_server_connect` is given.
3. `TlsCertificate` decodes the PEM body as text, which damages the DER; the
   client reports `bad_certificate`.
4. The ClientKeyExchange needs `rt_rsa_decrypt`. The seed interpreter does not
   know it, and the C runtime implements it only with OpenSSL.

By reading only: the Finished records do not carry the 8-byte explicit GCM
nonce. The only suite is RSA key exchange, so there is no forward secrecy. The
handshake runs inside the worker loop, so a slow peer blocks other clients.
