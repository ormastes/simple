# The standard library's TLS 1.3 record adapter imports `os.tls13`

**Status:** open. Found by reading 2026-12-23.

`src/lib/nogc_async_mut/http_server/tls13_record_adapter.spl:12` imports
`os.tls13.server` and `os.tls13.record13`: the library depends on the operating
system's sources. A native build with only `--source src/lib` that reaches the
adapter lacks those modules.

**Fix:** the adapter leaves with the old TLS paths of the HTTP server, when they
are replaced by `std.nogc_sync_mut.tls_engine`. The Simple TLS 1.3 then comes
behind the same engine type, in the library.
