# Non-consuming TCP peer probe (TcpPeerProbe / rt_io_tcp_probe_peer) missing

Date: 2026-09-16
Status: FIXED 2026-11-30 (see bottom)

## Observed

`http_server/async_ssr_peer_probe_contract_spec.spl` fails: the pinned
symbols exist nowhere in the tree —

- `enum TcpPeerProbe:` (Alive/Closed/DataPending/Unsupported) absent from
  `src/lib/nogc_async_mut/io/driver.spl`
- `rt_io_tcp_probe_peer(fd)` absent from `src/lib/nogc_async_mut/io/driver.spl`
  and from `src/os/kernel/net/tcp_shim.spl` (which no longer defines
  `fn rt_io_tcp_probe_peer(fd: i64) -> i64:` / `Unsupported=3`)

## Impact

The SSR peer-probe prerequisite (detect peer close/availability without
consuming data) has no implementation; the contract spec cannot pass.

## Expectation

The probe surface exists: driver enum with four states, an fd probe that never
consumes bytes, SimpleOS shim reporting `Unsupported=3` without reading.

## Unblock condition

Implement the probe in `io/driver.spl` + the SimpleOS tcp shim, or retire the
spec with owner sign-off. Not spec-side fixable — the feature is absent.

## Fixed 2026-11-30 (lane p3-y2, `work/p3-y2-20261130`)

The probe is now implemented and backed in every lane, so the spec no longer
depends on an unbacked extern. The earlier `190ee20d274` (r16 g06, never landed)
added only the `.spl` half; this change adds the backing too.

- `src/lib/nogc_async_mut/io/driver.spl`: `enum TcpPeerProbe` (Alive / Closed /
  DataPending / Unsupported), `extern fn rt_io_tcp_probe_peer(fd)`,
  `tcp_peer_probe_from_code` (unknown codes fail closed to Unsupported), and
  `probe_tcp_peer(fd)`.
- `src/os/kernel/net/tcp_shim.spl`: SimpleOS `rt_io_tcp_probe_peer` returns
  `Unsupported=3` without calling `net_tcp_read`, because the stack has no peek.
- Rust runtime (`value/net_tcp.rs`): `tcp_probe_peer_stream` plus
  `rt_io_tcp_probe_peer`. Unix uses `recv(MSG_PEEK|MSG_DONTWAIT)`, which leaves
  the blocking mode alone. Elsewhere the probe toggles non-blocking mode and then
  restores blocking. The symbol is registered in `runtime_symbols.rs`, `lib.rs`
  and `value/mod.rs`.
- Interpreter (`interpreter_native_net.rs` + `interpreter_extern/mod.rs`):
  `rt_io_tcp_probe_peer_interp` over the interpreter's own socket table.
- C runtime (`runtime_native.c`, `runtime.h`): `poll(0)` plus
  `recv(MSG_PEEK|MSG_DONTWAIT)` twin, so this is not a new single-lane `rt_*`
  symbol.

Verification on Windows, using a seed built from this tree
(`cargo build --release --bin simple`, copied to `C:/dev/lanes/p3-y2-simple.exe`):

- `simple test test/01_unit/lib/nogc_async_mut/http_server/async_ssr_peer_probe_contract_spec.spl`
  gives 2/2 passed. This is the reproducer, and it was red at tip.
- `simple test test/01_unit/lib/nogc_async_mut/io/tcp_peer_probe_spec.spl`
  gives 4/4 passed. This is the new prevention spec. It drives a real loopback
  pair: Alive, then DataPending twice (non-consuming) with the bytes still
  readable, then Closed after peer EOF, and Unsupported for -1 or a listener.
- `cargo test -p simple-runtime --features runtime-tls --lib server_upgrade_tests`
  passes 6/6, including
  `tcp_peer_probe_reports_alive_pending_closed_without_consuming`.

Unverified on this host: the `#[cfg(unix)]` branch of `tcp_probe_peer_stream` (`libc::recv` with `MSG_PEEK|MSG_DONTWAIT`) was never compiled, because only the non-unix toggle branch ran on Windows. The C twin is Linux/POSIX-only code and is checked by
review only (no POSIX headers here). The CI `c-runtime-compiles` lane checks it.
The SimpleOS shim was not booted.
