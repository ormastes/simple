# Seed/interpreter `accept_timeout` polls with a 1 ms sleep: idle servers burn CPU

- **Severity:** P3 (perf regression, idle CPU)
- **Found:** 2026-12-16, lane L7 (wakeable `SimpleHttpServer.serve_loop`)
- **Component:** Rust seed runtime + interpreter TCP externs
- **Status:** open

## What

`SimpleHttpServer.serve_loop` (`src/lib/nogc_sync_mut/http_server/server.spl`)
now accepts with `listener.accept_timeout(ACCEPT_TICK_MS = 100)` so stop
requests and SIGTERM latches wake an idle server. The Simple side is a 100 ms
tick, but both Rust implementations of `rt_io_tcp_accept_timeout` turn every
tick into a ~1 ms busy-poll:

- interpreter: `src/compiler_rust/compiler/src/interpreter_native_net.rs:668`
  (`rt_io_tcp_accept_timeout_interp`) — `loop` at :679 toggles the listener
  non-blocking, calls `accept()`, and on `WouldBlock` does
  `std::thread::sleep(Duration::from_millis(1))` at :692.
- native Rust runtime: `src/compiler_rust/runtime/src/value/net_tcp.rs:401`
  (`rt_io_tcp_accept_timeout`) — same shape, sleep at :431, and it takes the
  global `SOCKET_REGISTRY` mutex on every iteration.

The C runtime (`src/runtime/runtime_native.c`, `poll()` then accept) and the
SimpleOS shim (netstack wait) do not have this problem.

## Measurement

`simple run src/app/scv/gateway_main.spl gateway draft serve` idle for 10 s,
utime+stime from `/proc/<pid>/stat`, seed `bin/local/simple`
(57025416 bytes, 2026-12-12 16:14:35):

| tree | idle CPU ticks / 10 s (CLK_TCK=100) |
|---|---|
| before L7 (blocking `accept()`) | 0 |
| after L7 (`accept_timeout(100)`) | 14 (~1.4% of a core) |

A connection arriving at an idle server may also wait up to 1 ms longer.

## Fix direction

Implement both Rust `accept_timeout` twins with `poll()`/`libc::poll` on the
listener fd for the remaining deadline (as the C runtime does), then a single
`accept()`. No Simple-side change is needed.
