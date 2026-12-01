# Rust runtime holds the global socket lock across a blocking TCP read

**Date:** 2026-12-01
**Status:** FIXED (pending review) — PR #13442, branch `work/fix-rust-runtime-tcp-lock-20261201`, see "Fix (2026-12-01)"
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

## Fix (2026-12-01)

`SocketEntry` now stores `Arc<TcpStream>`, `Arc<TcpListener>` and
`Arc<UdpSocket>` (the pre-listen `TcpSocket` stays owned because `listen`
consumes it). A new `socket_arc!` clones the `Arc` under `SOCKET_REGISTRY`
with a named guard that is dropped explicitly. `with_socket!` and
`with_socket_mut!` are built on it, so `$body` and `$error_ret` run without
the lock. I/O goes through `&TcpStream` (`Read`/`Write` are implemented for
it), so no per-socket mutex was added and the code stays lockless by default.
Concurrent I/O on one handle now has plain fd semantics, the same as core-C.

Audit of every registry user:

| site | blocking? | change |
|---|---|---|
| all `with_socket!`/`with_socket_mut!` users (tcp read/write/flush/peek/read_line/drain_line/write_text_read_exact_len, udp `native_udp_*`, timeout setters) | yes | fixed by the macro |
| `native_tcp_accept` (direct lock) | yes, `accept` | `socket_arc!` |
| `rt_io_udp_recv`, `_recv_from`, `_send`, `_send_to`, `_local_addr`, `_set_nonblocking`, `_set_multicast_loop`, multicast membership (direct lock) | recv/send yes | `socket_arc!` |
| `rt_io_tcp_local_addr` | **self-deadlock**: the error closure re-entered `with_socket!` while the outer guard was alive, so it hung on any stream handle | fixed by the macro |
| `rt_io_tcp_accept_timeout`, `rt_io_tcp_set_nonblocking`, bind/listen/reuse on `TcpSocket`, `rt_event_loop_poll` | no (nonblocking or setsockopt; poll already drops the lock) | unchanged. **Known limitation:** `accept_timeout` toggles nonblocking on the shared listener; a concurrent `native_tcp_accept` on the same handle, no longer serialised by the lock, can see `WouldBlock` during that window |
| `rt_tls_server_upgrade_tcp` | no | `Arc::try_unwrap`; if another thread still holds the stream, it reinserts and returns -1 (documented contract) |
| `close_socket` | — | removes the entry; if a clone is still in use, `shutdown(Both)` first so a blocked reader wakes. The fd closes when the last clone drops, so it is never freed or reused under a reader |

Other registries in `net_*.rs`: `UDS_REGISTRY` sockets are all
`set_nonblocking(true)`, so they are unaffected. The TLS registries already
clone an `Arc` out of the map; each connection's `Mutex<TlsConnEntry>` is held
across that connection's own I/O. That lock is per-connection (rustls state),
not global, and is out of scope here. `net_http_job.rs` was not audited for
I/O under lock.

**Divergence from core-C:** C `rt_io_tcp_close` is a bare `close(fd)`. On
Linux that does not wake another thread blocked in `recv` on the same fd. The
Rust runtime now wakes it with `shutdown` (tested for a TcpStream on Linux only; listener and UDP wake-on-shutdown is platform-dependent, e.g. FreeBSD, and untested). Success-path semantics are
identical.

### Evidence

TDD: 6 tests in `net_tcp.rs` `registry_lock_not_held_across_blocking_io_tests`.
Each registry call runs on a worker thread, and the test thread waits on
`recv_timeout(5s)`.

- read_line blocked + peer write
- read_line blocked + unrelated socket op
- blocked accept + write
- blocked UDP recv + send
- close wakes a blocked reader
- `rt_io_tcp_local_addr` on a stream handle

- **Base `bca77f3057d`:** all 6 FAIL with `Timeout`, each run alone with
  `--exact` under `timeout 30`.
- **Fix:** all 6 pass. `value::net::` passes 42/42 with default features and
  with `runtime-tls,runtime-http`, and 20/20 repeated runs.
- **Full `simple-runtime --lib`:** 3 runs each on base and fix. The failing
  set is pre-existing and flaky (union of 49 on both). The sets differ only
  in global-state collections and `sffi_example` tests, and include no net
  test.


End to end, `tcp_echo_loopback/bench.spl` was natively compiled by the
deployed seed `4b5828bbba7` with `SIMPLE_RUNTIME_PATH` set to a
`cargo build --release -p simple-runtime` profile directory. The resulting
binary has the same size and markers as the incident binary (584,840 B on
base, 585,848 B on the fix; contains `simple-isolated` / `net_tcp.rs`).

- **Rust runtime at base:** 3/3 runs hit `timeout 20` (rc 124).
- **Rust runtime with the fix:** 50/50 runs exit 0 with `tcp_echo=64000`.
- **Cross-language suite** (`run_suite.shs --quick`, core-C lane, C runtime
  unchanged): 17/17 `simple_native` checksums match the C peer.

Interpreter path: `compiler/src/interpreter_native_net.rs` has its own
registry (`SOCKET_HANDLES`, a DashMap of `Arc`s cloned out before I/O). It
already follows this pattern and does not use the runtime crate's registry.
`bin/simple run bench.spl` on the pre-fix seed still hits `timeout 90`. That
hang is not explained by this defect and was not investigated.

### How a native binary ends up on the Rust runtime (VERIFIED for `SIMPLE_RUNTIME_PATH`)

The Rust runtime crate is `simple-runtime` with
`crate-type = ["rlib", "staticlib", "cdylib"]`
(`src/compiler_rust/runtime/Cargo.toml:36`). Its staticlib is therefore named
**`libsimple_runtime.a`**, the same file name the native linker looks for
when it wants the core-C archive. `find_runtime_library`
(`compiler/src/pipeline/native_project/tools.rs:1687`) checks these places,
and in each one tries `core-c-bootstrap/` (or `core_c_bootstrap/`) first and
then the directory root:

1. `RUNTIME_PATH_OVERRIDE` (`--runtime-path`)
2. `SIMPLE_RUNTIME_PATH`
3. `current_exe().parent()`

**Reproduced:** with `SIMPLE_RUNTIME_PATH=<target>/release`, after
`cargo build --release -p simple-runtime` uplifted
`<target>/release/libsimple_runtime.a` (44 MB Rust staticlib, no
`core-c-bootstrap/` there), `simple compile --native` silently links the Rust
runtime. The result is about 585 KB against 57 KB for core-C. This is a
plausible explanation for Lane Q. Whether Lane Q set `SIMPLE_RUNTIME_PATH` or
hit the exe-dir fallback (3) is **unverified**.

The lane is chosen in `resolve_runtime_lane` (`config.rs:471`). The order is
`--runtime-bundle`, then `SIMPLE_NATIVE_RUNTIME_BUNDLE`, then
`--runtime-path`, then auto-detection with
`find_abi_complete_simple_core_runtime_library`. Which archives the
`dynamic-runtime`, `host-gpu*` and `bootstrap-tools` lanes link was not
verified.

**Suggested hardening (not done here):** the linker should refuse a root
`libsimple_runtime.a` that lacks the core-C ABI marker symbols, or the Rust
crate's staticlib should be given a distinct name.
