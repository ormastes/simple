# TLS bodies as bytes, 2026-12-25

Row `http_server_tls_request_body_that_is_not_text_is_lost_2026-12-25`. Source 720f5080d16, seed d99f98ab5582, linux x86_64,
interpreter.

- The row named only the upload. The answer had the same fault, and worse: the whole answer passed through text, so one
  byte that is not UTF-8 left nothing to send. HTTP/2 over TLS used the same two functions.
- Not reachable today: `HttpServer.start()` and `Worker.create` refuse TLS, because the handshake is not complete
  (`async_http_tls_listener_incomplete_2026-12-22`). The fix is needed before that changes.
- `tls_body_bytes_spec` gives a worker session keys, sends a binary body in three records and opens the echoed answer:
  1 of 1 with the fix, 0 of 1 on release with the same spec.
- `tls12_record_spec` has a new case with bytes that are not UTF-8.
- 101 HTTP and TLS specs: 93 pass. The other 8 fail in the same way on release 21f717c4bd5.
- Not run: an answer longer than one record through a worker (the seed interpreter needs about 20 ms for each encrypted
  byte), HTTP/2 over TLS, a native build, a real TLS client.
