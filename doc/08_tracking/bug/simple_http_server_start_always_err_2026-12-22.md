# `SimpleHttpServer.start()` always returns Err

**Status:** open. Found 2026-12-22.

**Owner:** `src/lib/nogc_sync_mut/http_server/server.spl`.

`start()` has one statement:
`Err("production policy requires TLS; use start_plaintext(capability) only for audited development")`.
It does not look at the policy or at any certificate, so no configuration makes
it succeed. The only listener is `start_plaintext`, which needs
`plaintext_development` and a capability with a reason. A deployment behind a
TLS-terminating proxy has to use that development entry point.

Needed: a TLS listener, or a supported entry point for loopback behind a proxy.
