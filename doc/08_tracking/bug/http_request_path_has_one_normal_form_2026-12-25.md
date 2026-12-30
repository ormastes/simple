# HTTP servers: one normal form of the request path

**Status:** FIXED (P2, verified 2026-12-27 wave1a-vp-verify)

Different stages of a server could read the same path differently; now all see one form. All results were measured on
the seed.

| Path | Now |
|---|---|
| `.` and `..` segments, also escaped, with a `;` part or beside an escaped slash or backslash | 400 |
| empty segments (`/a//b`) | 400; a slash at the end is fine |
| a backslash, `#`, `%00`, a broken escape such as `%zz`, a path without `/` at its start | 400 |
| `/%7euser` | `/~user` |
| `/a/`, `/.well-known/a`, `/v1..v2`, `/a;b/c` | as before |
| `/a%2fb` | `/a%2Fb`: it stays apart from `/a/b` in files, handlers and the request to a proxied server |

The parsers (`request_path_form` in `src/lib/common/net/http_core.spl`) write escaped letters, digits, `-`, `.`, `_`
and `~` plainly and the hex digits of other escapes in upper case (RFC 3986 6.2.2). Later stages never change the path,
they only refuse it (`request_path_refusal`): the asynchronous pipeline before its first phase, the synchronous server
before its stream handler, both routers, both proxies, the embedded and the `std.web.http` server. The query is untouched.

`OPTIONS *` works as before. A target in absolute form (`GET http://host/a`) and `CONNECT` were not served before and
are answered with 400.

A request that a phase answers over HTTP/1.1 now also reaches the log phase, as over HTTP/2.
