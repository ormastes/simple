# Interpreter: tcp_echo_loopback server thread never reaches accept

**Date:** 2026-12-01
**Status:** OPEN
**Severity:** Medium (the interpreter lane hangs on a threaded TCP workload)
**Component:** seed interpreter, `thread_spawn_with_i64_args_id`
(`std.nogc_sync_mut.concurrent.thread`), isolated-thread execution

## Defect

`<seed> run test/05_perf/cross_language_suite/workloads/tcp_echo_loopback/bench.spl`
hangs. The native build of the same file finishes in about 11 ms. The
workload spawns `server_worker(listen_fd, iters)` with
`thread_spawn_with_i64_args_id` and then does connect, write, and
`rt_io_tcp_read_line` on the main thread.

## Evidence

Seed built at `0984048050a`, `SIMPLE_LIB=$PWD/src`, `timeout 40 strace -f -e
trace=accept4,connect,recvfrom,sendto,write,futex`:

- `connect` succeeds (the kernel backlog accepts the connection), the client
  `sendto`s its 128-byte line, then blocks in `recvfrom(.., 1024, MSG_PEEK)`
  waiting for the echo.
- **`accept4` is never called by any thread** (0 occurrences in the trace).
- One worker thread loops on `futex(.., FUTEX_WAIT_PRIVATE, 1, {0, 100ms})`
  timing out (398 times in 40 s). It is a waiter polling every 100 ms, not the
  server body.

So the spawned closure never starts running `server_worker` in parallel with
the main thread. Either the isolated thread is queued until `thread_join_by_id`
(which the main thread never reaches, because it waits for an echo first), or
the closure is never dispatched. This is a different defect from the Rust
runtime socket-lock deadlock in
`rust_runtime_tcp_socket_registry_lock_held_across_blocking_read_2026-12-01.md`:
here no thread is blocked in a server read.

## Next step

Write a minimal interpreter repro: a spawned thread sets a flag or writes to a
pipe, and the main thread waits for that flag with a timeout and without
joining. Then check whether interpreter `thread_spawn_*` really runs the
closure in parallel (`interpreter_extern/concurrency.rs`, `simple-isolated-*`
threads).
