# HTTP libraries: percent decoding differed between a check and the code behind it

**Status:** FIXED (P2, verified 2026-12-27 wave1a-vp-verify)

Follows `http_request_path_has_one_normal_form_2026-12-25.md`. Measured on the seed.

| What | Before | Now |
|---|---|---|
| `url_decode` of the `gc_async_mut` HTTP server | several replacements in a row, so `%252F` became `/`; no lower-case hex, no UTF-8 | `std.gc_async_mut.http.url.url_decode` |
| `url_decode` of the asynchronous OAuth utilities | only `+` and `%20` | `http.url.url_decode` of the same family |
| `url_decode_utf8` of the form parser | a value that is not UTF-8 became empty | the same answer as `parse_url_encoded`: U+FFFD for each wrong byte |
| `is_path_traversal` | three copies; missed mixed forms such as `.%2e` and `%2E%2e` | one, in `nogc_sync_mut`; finds every mix of `.`, `%2e` and `%252e` |
| `middlewares` of a location or a route | read and never run; those of a second route with the same pattern were lost before | a list that is not empty stops the start with an error that names the location |

`http_decoding_spec.spl`: 8/8, with the sources of release 3/8 (the three path
cases already pass there). It also
sends paths through a real synchronous proxy. The asynchronous server does not
proxy yet; there the spec goes through its parser, router, proxy plan and the
request text.

## Open

- After a broken escape, `http.url.url_decode` copies three bytes (`%%41` stays
  `%%41`, pinned by its spec), `std.blink.url` one (`%A`).
- `src/app/ui.web` and `src/app/ui.test_api` decode only a short list of escapes,
  so "é" in a query stays escaped.
- `is_path_traversal` does not find an escape in an escape in an escape (`%25252e`)
  nor `%u002e`. The decoders give neither as a dot.
- Not run natively.
