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

Repair: handles and `pollfd`s in two vectors. It works once a seed with it is
deployed.

## Found beside it (2026-12-25)

Other differences of the Rust loop from the C and interpreter loops, repaired
together:

- The results of a poll were shared by all threads, so a worker could read the
  events of another. They are now per thread.
- With no open handle registered, poll returned at once instead of waiting for
  its timeout, so an idle loop would spin.
- A closed or unknown handle was registered with success, and a handle closed
  without being deregistered stayed in the loop.
- With more ready handles than `max_events`, the first ones were reported every
  time and the rest never.
- `rt_io_udp_send` and `rt_io_udp_send_to` refused a `[u8]` of boxed integers,
  which is what `"hi".bytes()` is in a compiled program.

`io_driver_jit_spec.spl` stays red until a seed with this repair is deployed.

On other platforms, written but not run there:

- On Windows the Rust `rt_event_loop_poll` always returned 0. It now calls
  WSAPoll, as the C runtime does. Type-checked for x86_64-pc-windows-gnu only.
- WSAPoll sets POLLHUP without a write bit, so a waiting send was never tried
  after a hangup. The Rust and C loops now report a failure for whatever the
  handle waits for, and an empty loop without a limit pauses instead of
  spinning. The interpreter loop (`interpreter_event_loop.rs`) still has both
  faults on Windows. The C change is syntax-checked only.
- The kqueue lane of `runtime_native.c` (macOS, FreeBSD) kept the results in
  plain statics, shared by all threads, and turned a negative timeout into an
  invalid `timespec`. `rt_event_loop_token_selfcheck.c` covers both; it was run
  on Linux with epoll and with a stand-in for `kevent`, not on a real kqueue.

## Effect

The async `HttpServer` accepts nothing under plain `simple run`. It now refuses
to start and names `SIMPLE_EXECUTION_MODE=interpret`
(`_event_loop_reports_ready` in `nogc_async_mut/http_server/server.spl`; delete
it once a fixed seed is deployed). Other `IoDriver` users (the service pump of
`ftpd`, UDP and QUIC) have no such check:
a driver-level TCP accept and a UDP receive each complete nothing under plain
`simple run` and one event with `SIMPLE_EXECUTION_MODE=interpret` (2026-12-25).
`SimpleHttpServer` does not use the loop and answers under `simple run` (tried
2026-12-25).
