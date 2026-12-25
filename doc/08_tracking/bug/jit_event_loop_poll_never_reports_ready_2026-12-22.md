# JIT: `rt_event_loop_poll` never reports a ready socket

**Status:** open. Found 2026-12-22 on the deployed Rust seed.

**Owner:** Rust seed runtime, `src/compiler_rust/runtime/src/value/net.rs`.

## Repro

```simple
extern fn rt_io_tcp_bind(addr: text) -> i64
extern fn rt_io_tcp_connect_timeout(addr: text, ms: i64) -> i64
extern fn rt_event_loop_create() -> i64
extern fn rt_event_loop_register(loop_fd: i64, fd: i64, interest: i64, token: i64, edge: bool) -> bool
extern fn rt_event_loop_poll(loop_fd: i64, max_events: i64, timeout_ms: i64) -> i64
fn main():
    unsafe(capabilities: [ffi]):
        val l = rt_io_tcp_bind("127.0.0.1:47734")
        val ev = rt_event_loop_create()
        val reg = rt_event_loop_register(ev, l, 0, l, false)
        val c = rt_io_tcp_connect_timeout("127.0.0.1:47734", 500)
        print "connected={c > 0} ready={rt_event_loop_poll(ev, 8, 1000)}"
```

`simple run`: `ready=0`. `SIMPLE_EXECUTION_MODE=interpret`: `ready=1`.
Native (`compile --native`, C runtime): `ready=1`.

## Cause

`rt_event_loop_poll` builds a `Vec<(i64, libc::pollfd)>` and passes
`as_mut_ptr() as *mut libc::pollfd` to `poll`. The kernel therefore reads the
handle as the first `pollfd`. gdb on a stuck server showed `poll` with `fd=1,
events=0`: handle 1, while the listener was descriptor 4.

Fix: keep handles and `pollfd`s in two vectors. Not tried; needs a seed rebuild.

## Effect

The async `HttpServer` accepts nothing under plain `simple run`. It now refuses
to start and names `SIMPLE_EXECUTION_MODE=interpret`
(`_event_loop_reports_ready` in `nogc_async_mut/http_server/server.spl`; delete
it once a fixed seed is deployed). Other `IoDriver` users have no such
check: the service pump (`ftpd`), UDP and QUIC. `SimpleHttpServer` does not use
the loop and answers under `simple run` (tried 2026-12-25).
