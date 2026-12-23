# The HTTP proxy's state carries bodies as text

**Status:** open. Found by reading 2026-12-23. No server calls it yet.

`src/lib/nogc_async_mut/http_server/proxy.spl` keeps
`pending_client_to_upstream`, `pending_upstream_to_client` and
`chunked_body_buffer` as text, beside byte fields for a part of the paths. An
upload or answer that is not UTF-8 cannot pass the text fields unchanged. The
worker does not use the module: only its specs do.

**Fix, before the worker proxies anything:** bytes only; text for the header
block after it was checked.
