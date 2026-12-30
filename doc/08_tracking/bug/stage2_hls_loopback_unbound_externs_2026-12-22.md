# Bug: Admitted Stage-2 interpreter cannot execute the HLS loopback transport fixture

Status: OPEN (P2)

- **ID:** `stage2_hls_loopback_unbound_externs_2026-12-22`
- **Severity:** P2
- **Status:** OPEN (P2)
- **Component:** `compiler.backend` (`src/compiler/70.backend/backend/interpreter_run_abi.spl`)
- **Reproducible By:** `test/03_system/lib/media/hls_acquire_spec.spl`
- **Created:** 2026-12-22
- **Updated:** 2026-12-22

## Summary

Executing `test/03_system/lib/media/hls_acquire_spec.spl` and its standalone HLS client replay harness on the admitted Linux AArch64 Stage-2 pure-Simple HIR interpreter failed before the HTTP GET exchange due to two distinct missing runtime bindings in `src/compiler/70.backend/backend/interpreter_run_abi.spl`:

1. `unbound extern function: rt_thread_spawn_isolated_with_args (no runtime binding)` when `_serve_hls_origin` attempted to start the background loopback HTTP listener thread via `std.concurrent.thread.thread_spawn_with_args`.
2. `unbound extern function: rt_io_tcp_connect_timeout (no runtime binding)` (along with sibling `rt_io_tcp_*` externs) when `bounded_hls_get_bytes` attempted to connect to an HTTP origin via `TcpStream.connect_timeout`.

## Wave T2 Progress (`61dbdeb18ba564dbbcd6c679fc64f02feff1f853`, 2026-12-22)

### Landed Fix (TCP Transport & Non-Spawning Thread Helpers)
- Wired the complete 26-spelling `rt_io_tcp_*` ABI surface in `src/compiler/70.backend/backend/interpreter_run_abi.spl` (`interpreter_tcp_abi`), including `rt_io_tcp_connect_timeout`, `rt_io_tcp_bind`, `rt_io_tcp_accept_timeout`, `rt_io_tcp_accept`, `rt_io_tcp_connect`, `rt_io_tcp_read`, `rt_io_tcp_read_line`, `rt_io_tcp_drain_line`, `rt_io_tcp_write`, `rt_io_tcp_write_bytes`, `rt_io_tcp_write_text`, `rt_io_tcp_flush`, `rt_io_tcp_probe_peer`, `rt_io_tcp_close`, `rt_io_tcp_local_addr`, `rt_io_tcp_peer_addr`, `rt_io_tcp_socket_create`, `rt_io_tcp_bind_fd`, `rt_io_tcp_listen`, `rt_io_tcp_set_nodelay`, `rt_io_tcp_set_nonblocking`, `rt_io_tcp_set_reuseaddr`, `rt_io_tcp_set_reuseport`, `rt_io_tcp_set_read_timeout`, `rt_io_tcp_set_write_timeout`, and `rt_io_tcp_shutdown`.
- Wired safe non-spawning thread helpers (`rt_thread_available_parallelism`, `rt_thread_yield`, `spl_thread_yield`, `spl_thread_sleep`) in `interpreter_core_host_abi`.
- Verified `test/01_unit/compiler/backend/interpreter_run_abi_tcp_thread_spec.spl` (7/7 PASS, including end-to-end loopback `connect_timeout` + HTTP GET + MPEG-TS byte transfer inside `InterpreterBackendImpl`) on `/tmp/wave-t-base-seed` (`12c32a42b8c74063bace1937cd14c6f3e4ca8b97c978594303a41d5a8c6566c2`).

### Remaining Open Blocker (`rt_thread_spawn_isolated_with_args`)
- `rt_thread_spawn_isolated_with_args` remains fail-closed (`unbound extern function`) and this bug stays `OPEN (P2)`:
  - Inline evaluation on the spawner thread would block inside `listener.accept_timeout(15000)` before the client runs, and returning `0` would silently skip starting the server.
  - True OS-thread re-entry into the pure-Simple HIR interpreter (`InterpreterBackendImpl`) requires moving process-wide mutable call/copyout/receiver/recursion globals (`interpreter_calls.spl`, `interpreter_places.spl`, `fault_detection.spl`) into per-thread state and deep-cloning `Environment` / `InterpModuleIndex` (`env.spl`), followed by rebuilding the admitted Stage-2 binary and running `test/03_system/lib/media/hls_acquire_spec.spl`.
- Full evidence: `doc/08_tracking/evidence/wave_t2_stage2_interp_abi_2026-12-22.md`.
