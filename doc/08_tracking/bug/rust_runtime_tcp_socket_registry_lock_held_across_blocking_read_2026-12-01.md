# Rust runtime holds the global socket lock across a blocking TCP read

**Date:** 2026-12-01
**Status:** OPEN
**Severity:** High (any two threads that share the Rust-runtime socket API can deadlock)
**Component:** `src/compiler_rust/runtime/src/value/net.rs`, `net_tcp.rs` (Rust runtime)

## Defect

`with_socket_mut!` (`src/compiler_rust/runtime/src/value/net.rs:277`) does
`SOCKET_REGISTRY.lock().unwrap()` and keeps that one process-wide mutex locked
for the whole `$body`. `rt_io_tcp_read_line` (`net_tcp.rs:588`) runs
`read_line_chunked`, which blocks in `stream.peek(..)`, inside that body. Every
other socket operation (`native_tcp_write`, `rt_io_tcp_write_text`,
`rt_io_tcp_close`, ...) uses the same macro. So while one thread is blocked
reading socket A, every other thread blocks on the registry lock, including a
thread that wants to write the bytes that would wake the reader. The result is a
deadlock.

The pattern is old, from before today's merges: `read_line_chunked` dates from
2026-05 (`2107856f76a`), and `net.rs`/`net_tcp.rs` were last touched on
2026-11-28. The core-C runtime (`rt_io_tcp_read_line` in
`src/runtime/runtime_native.c`, with the MSG_PEEK read from `91e117e0c99`) does
not have this problem.

## Reproduction / evidence

Workload: `test/05_perf/cross_language_suite/workloads/tcp_echo_loopback/bench.spl`.
A server thread runs `rt_io_tcp_read_line` while the main thread runs
`rt_io_tcp_write_text` and then `rt_io_tcp_read_line`.

`strace -f` of a native binary that links the Rust runtime (584,904 B; it has
`simple-isolated` threads and 1024-byte `MSG_PEEK` reads, both from the Rust
runtime):

```
709530 accept4(3, ...) = 5
709530 setsockopt(5, SOL_TCP, TCP_NODELAY, [1], 4) = 0
709530 recvfrom(5, 0x..., 1024, MSG_PEEK, NULL, NULL)   <- server blocks while holding SOCKET_REGISTRY
709529 futex(0xbf361b74d2c0, FUTEX_WAIT_BITSET_PRIVATE, 2, NULL, ...)  <- client write waits on the same lock
... (forever, until SIGTERM)
```

The client never sends its first line, so the server's peek never returns.

The same source compiled by a seed built at `0984048050a` links the core-C
runtime instead (57,320 B). It passes 300/300 sequential runs and 720 runs under
12-way concurrency. In the full suite all 17 checksums match the C peer, and
`tcp_echo_loopback` takes 11.7 ms (C: 10.4 ms).

## Fix direction

The lock is an undocumented exception to the lockless-by-default rule
(`doc/04_architecture/language/concurrency/concurrency_architecture.md` §3).
Never block while holding the registry lock. Either:

- give each socket its own owner (registry maps handle -> `Arc<TcpStream>`,
  clone the `Arc` under the lock, drop the lock, then do I/O); or
- release the lock before any blocking syscall (`try_clone()` the stream under
  the lock and do the I/O on the clone).

Write a regression test first: two threads, one blocked in `rt_io_tcp_read_line`
and the other writing on the peer socket, must finish under a timeout.

## Measurement trap: Rust-runtime-linked native binaries

On 2026-12-01, Lane Q's seeds (built from release/1.0.0 at about
`0984048050a`, then deleted) produced native binaries about 10x larger for
every cross-language workload. Examples: `tcp_echo_loopback` 584,904 B against
57,320 B, and `word_freq_hash` 538,760 B against 49,560 B. Those binaries
link the Rust runtime instead of core-C. That made the suite's `simple_native`
column measure a different runtime, and it exposed this deadlock (`exit_143`,
recorded in `generic_fn_returns_struct_arg_as_alias_native_2026-12-01.md`).

**The conditions that make a seed pick the Rust runtime are unknown.** I did
not reproduce them with a default seed:

- run from the copied path: core-C
- run from its cargo target dir: core-C
- empty cwd: core-C
- core-C sources hidden: link fails (`library not found: simple_runtime`), no
  Rust fallback

Until this is understood, check the `simple_native` binary size, or look for
`simple-isolated` / `src/value/net_tcp.rs` strings in it, before you trust a
suite receipt.
