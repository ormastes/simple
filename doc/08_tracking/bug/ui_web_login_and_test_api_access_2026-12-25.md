# ui.web and /api/test/: reachable from the network, the login secret in the page, and TLS mode without a login

**Status:** FIXED (P1, verified 2026-12-27 wave1a-vp-verify)

All results were measured on the seed (interpreter), not on an admitted binary.

## What was wrong

| Place | Before | Now |
|---|---|---|
| all ui.web servers, `ui.tui_web` | listened on every address | listen on 127.0.0.1; `--host <address>` (ui.web) chooses another one and the start says that the UI is reachable from the network |
| `/` and `/wm/native_window*` | anybody got the rendered UI, and the sync server put the login secret into that page | 403 and a login page without any secret, until the browser has a session |
| login of the browser | the async and the TLS server had no `/ui/login`; the sync server lost a body that came in a second packet | one login for all four servers (`ui.web/web_access.spl`) |
| `--tls` | the page without a login | the same login as the others |
| `Host` | not checked | must be one of the server's own addresses, port included; `Origin` likewise |
| `/api/test/` in ui.web | always mounted in the async server, open | only with `--test-api`, and then with the session bearer |
| `/api/test/` in ui.web, ui.tui_web, ui.standalone and Simple Lab | a web page could use it | a Host that is not loopback, an `Origin` or a request from another site or port gets 403 |
| page, state and WebSocket of `ui.tui_web` | any Host and any Origin; and the proxy did not start (`read_ws_frame` not exported, `StringBuilder.clear` missing, wrong stream types) | only its own address, checked before every route and the WebSocket; it starts and serves |
| `/api/state`, `/api/widgets`, pages | cacheable | `no-store`, and the page headers that `simple_web_browser_production_hardening_spec` demands |
| WebSocket of the async server | stopped the server when a browser with a valid token connected | first snapshot and patches arrive |

## The login

The start prints `http://127.0.0.1:<port>/#login=<secret>`. A fragment is not sent
to the server and does not appear in a Referer. The login page removes it from the address bar and
presents it at `POST /ui/login`. The answer sets a session cookie
(`HttpOnly; SameSite=Strict`, `Secure` with TLS). With the cookie the page gets its origin-bound
bearer for `/ui/ws` and `/api/*`, as before.

- A secret works once. It is an HMAC over a counter with a random key of this start; the counter moves by
  compare-and-swap, so of two TLS workers only one accepts it. The next URL is printed after each login.
- The key of the session tokens is derived anew at every start, so a token of an earlier start is refused.
- Only wrong secrets count for the limit of 20 per window; the right one is always taken.
- Secrets and signatures are compared in constant time.
- Without `SIMPLE_UI_WEB_TOKEN_SECRET` the start is refused. `SIMPLE_UI_WEB_ALLOW_INSECURE_DEV_SECRET=1`
  works only on loopback and without TLS.
- `--host 0.0.0.0` and `--host ::` need `SIMPLE_UI_WEB_ALLOWED_ORIGINS`, because the server cannot know its names.

## The test API

`ui.test_api/mount.spl` has the guard of ui.web, ui.tui_web, ui.standalone and Simple Lab.
Routes and answers of the handler are unchanged.
`simple ui web --test-api` prints `SIMPLE_UI_TOKEN=<token>`; `simple ui <operation>` and `UITestClient` send
that variable as `Authorization: Bearer`.

## Checks

- `test/01_unit/app/ui/ui_web_login_refusal_spec.spl`: 16 of 21 examples failed on the old servers (the examples are now 6 loops over the four servers).
- `test/01_unit/app/ui/ui_web_login_flow_spec.spl`: the login on three servers, the WebSocket on two, one-time secret, limits, `--host`, `--test-api`.
- `test/01_unit/app/ui/test_api_mount_spec.spl`: three guard examples.
- `test/01_unit/app/ui/tui_web_origin_guard_spec.spl`: page, state, test API and WebSocket of the TUI web proxy.
- `test/03_system/gui/simple_web_browser_production_hardening_spec.spl`: logs in with the printed URL against a server process.
- Headless Chromium against the running sync and async servers: start URL, page, token, `101`, first frame.
- TLS did not run: the interpreter has no TLS server. Its connection handler was driven over a plain socket.
