# The shared window manager server serves one connection at a time and does not close finished ones

- **Status:** closed (P2)
- **Found:** 2026-12-25, while testing why the window manager page did not connect (#20672)
- **Closed:** 2026-12-26

## What is wrong

`_wm_serve_loop` in `src/app/ui.web/server.spl` accepts a connection and handles it to its end before it accepts the next one.
A WebSocket lives as long as its page, so while one tab is connected every other request waits: a second tab gets no answer.

`_wm_handle_connection` returns without closing the stream. In a run of the entry program each request left one more open file
descriptor, so a long-running server ends at the limit of its process.

## Evidence

Both were seen on Linux x86_64 with the seed interpreter and headless Firefox 154, and the source at `33e8341247` agrees. How many
requests it takes to reach the limit was not measured.

## To close

Close the stream on every path of the handler that does not hand it to a WebSocket. Then serve connections side by side, or poll the
WebSocket and the listener in one loop. The login rate limit and the origin check must stay in force for each connection.
Test: with a WebSocket open, `GET /` from a second client is answered; the number of open descriptors is the same after 100 requests.

## Resolution

- Commit `0fd4c14910` closed every non-WebSocket connection on exit from `_wm_serve_connection`.
- `ui_routes.spl` now splits WebSocket setup (`ui_ws_open`) and per-frame handling (`UiWsConnection.handle_one_frame`), and `_wm_serve_loop` in `src/app/ui.web/server.spl` multiplexes `listener.accept_timeout` with active WebSocket connections probed via `io_tcp_probe_peer`, closing finished HTTP streams immediately and reclaiming closed WebSockets.
- Verified by `test/01_unit/app/ui/ui_web_shared_wm_multiconn_spec.spl` (5/5) and `test/01_unit/app/ui/ui_web_connection_end_prevention_spec.spl` (4/4).
