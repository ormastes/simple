# Wave T2 Evidence — Pure-Simple Stage-2 Interpreter TCP & Thread Extern Bindings

- **Date:** 2026-12-22
- **Lane:** Wave T Lane T2 (`work/rel100-carbon-wave-t2-stage2-interp-tcp-thread-abi-20261222`)
- **Host:** `linux_aarch64`
- **Base Commit (`T_BASE`):** `0f8b7d784dc77f0700ddcc183a7ca1d785342251`
- **Code & Test Commit (`FIX_SHA`):** `61dbdeb18ba564dbbcd6c679fc64f02feff1f853`
- **Seed Binary:** `/tmp/wave-t-base-seed` (SHA-256 `12c32a42b8c74063bace1937cd14c6f3e4ca8b97c978594303a41d5a8c6566c2`)
- **Tracked Bug:** `stage2_hls_loopback_unbound_externs_2026-12-22` (`open`, `P2`)

---

## 1. Transitive Extern Census for `test/03_system/lib/media/hls_acquire_spec.spl`

Tracing `test/03_system/lib/media/hls_acquire_spec.spl` through `std.nogc_sync_mut.media.hls_acquire`, `std.nogc_sync_mut.http_client.bounded_transport_v1`, `std.nogc_sync_mut.io.tcp`, `std.nogc_sync_mut.sosix.network`, `std.nogc_sync_mut.sffi.net`, `std.nogc_sync_mut.io_runtime`, and `std.concurrent.thread`:

| Call Path in `hls_acquire_spec.spl` | Runtime Extern Symbol | Signature | Prior Stage-2 `interpreter_run_abi.spl` Status | Wave T2 Status |
|---|---|---|---|---|
| `file_read_bytes(...)` | `rt_file_read_bytes` | `(path: text) -> [u8]?` | Already bound (`interpreter_fs_env_abi`) | Preserved |
| `time_now_monotonic_ms()` | `rt_time_now_monotonic_ms` | `() -> i64` | Already bound (`_io_rt_call`) | Preserved |
| `thread_sleep(50)` | `rt_thread_sleep` | `(millis: i64)` | Already bound (`_io_rt_call`) | Preserved |
| `is_interpreter_runtime()` | `rt_is_interpreter_runtime` | `() -> bool` | Already bound | Preserved |
| `TcpListener.bind(bind_addr)` | `rt_io_tcp_bind` | `(addr: text) -> i64` | Unbound | **Bound** (`interpreter_tcp_abi`) |
| `listener.accept_timeout(15000)` | `rt_io_tcp_accept_timeout` | `(fd: i64, ms: i64) -> i64` | Unbound | **Bound** (`interpreter_tcp_abi`) |
| `io_tcp_accept_timeout` stream normalization | `rt_io_tcp_set_nonblocking` | `(fd: i64, enabled: bool) -> bool` | Unbound | **Bound** (`interpreter_tcp_abi`) |
| `client.read_line_bounded(512)` / `stream.read(count)` | `rt_io_tcp_read` | `(fd: i64, size: i64) -> [u8]?` | Unbound | **Bound** (`interpreter_tcp_abi`) |
| `client.write_all(resp)` | `rt_io_tcp_write` | `(fd: i64, data: [u8]) -> i64` | Unbound | **Bound** (`interpreter_tcp_abi`) |
| `TcpStream.connect_timeout(...)` | `rt_io_tcp_connect_timeout` | `(addr: text, ms: i64) -> i64` | Unbound | **Bound** (`interpreter_tcp_abi`) |
| `stream.set_write_timeout(Some(ms))` | `rt_io_tcp_set_write_timeout` | `(fd: i64, ms: i64) -> bool` | Unbound | **Bound** (`interpreter_tcp_abi`) |
| `stream.write_text_partial(data)` | `rt_io_tcp_write_text` | `(fd: i64, data: text) -> i64` | Unbound | **Bound** (`interpreter_tcp_abi`) |
| `stream.set_read_timeout(Some(ms))` | `rt_io_tcp_set_read_timeout` | `(fd: i64, ms: i64) -> bool` | Unbound | **Bound** (`interpreter_tcp_abi`) |
| `client.close()` / `listener.close()` / `stream.close()` | `rt_io_tcp_close` | `(fd: i64) -> bool` | Unbound | **Bound** (`interpreter_tcp_abi`) |
| `thread_spawn_with_args(...)` (`_serve_hls_origin`) | `rt_thread_spawn_isolated_with_args` | `(closure: F, data1: A, data2: B) -> i64` | Unbound | **Kept fail-closed (`None`)** — see §3 |

---

## 2. Externs Bound in `src/compiler/70.backend/backend/interpreter_run_abi.spl` (`FIX_SHA` `61dbdeb18ba564dbbcd6c679fc64f02feff1f853`)

### 2.1 Complete `rt_io_tcp_*` Family (26 symbols)
Routed through the allowlisted narrow SFFI leaf `src/lib/nogc_sync_mut/sffi/tcp.spl` (re-exported by `std.nogc_sync_mut.sffi.net`, avoiding `sffi/net.spl`'s private `http_get`/`http_request` co-compilation collision with `io/http_client_core` in Stage-2/3 native builds), backed in `interpreter_run_abi.spl` by a monotonic non-reused interpreter TCP handle table (`INTERP_TCP_HANDLE_BASE = 6291456`), strict IPv4 (`a.b.c.d:port`) and IPv6 (`[host6]:port`, including IPv4-mapped tails) validation, `i32::MAX` (`2147483647` ms) positive-timeout clamping, arity/type error checks, boxed-text `+ ""` heap forwarding, Windows accepted-socket blocking-mode restoration, and `optional_return`-aware `Option`/raw value marshaling:

1. `rt_io_tcp_socket_create(family: i64) -> i64`
2. `rt_io_tcp_bind(addr: text) -> i64`
3. `rt_io_tcp_bind_fd(fd: i64, addr: text) -> bool`
4. `rt_io_tcp_listen(fd: i64, backlog: i64) -> bool`
5. `rt_io_tcp_accept(fd: i64) -> i64`
6. `rt_io_tcp_accept_timeout(fd: i64, timeout_ms: i64) -> i64`
7. `rt_io_tcp_connect(addr: text) -> i64`
8. `rt_io_tcp_connect_timeout(addr: text, timeout_ms: i64) -> i64`
9. `rt_io_tcp_read(fd: i64, size: i64) -> [u8]?`
10. `rt_io_tcp_read_line(fd: i64) -> text?`
11. `rt_io_tcp_drain_line(fd: i64) -> i64`
12. `rt_io_tcp_write(fd: i64, data: [u8]) -> i64`
13. `rt_io_tcp_write_bytes(fd: i64, data: [u8]) -> i64`
14. `rt_io_tcp_write_text(fd: i64, data: text) -> i64`
15. `rt_io_tcp_flush(fd: i64) -> bool`
16. `rt_io_tcp_probe_peer(fd: i64) -> i64`
17. `rt_io_tcp_close(fd: i64) -> bool`
18. `rt_io_tcp_local_addr(fd: i64) -> text?`
19. `rt_io_tcp_peer_addr(fd: i64) -> text?`
20. `rt_io_tcp_set_nodelay(fd: i64, enabled: bool) -> bool`
21. `rt_io_tcp_set_nonblocking(fd: i64, enabled: bool) -> bool`
22. `rt_io_tcp_set_reuseaddr(fd: i64, enabled: bool) -> bool`
23. `rt_io_tcp_set_reuseport(fd: i64, enabled: bool) -> bool`
24. `rt_io_tcp_set_read_timeout(fd: i64, timeout_ms: i64) -> bool`
25. `rt_io_tcp_set_write_timeout(fd: i64, timeout_ms: i64) -> bool`
26. `rt_io_tcp_shutdown(fd: i64, how: i64) -> bool`

*(26 symbol spellings total, with `rt_io_tcp_write_bytes` sharing `rt_io_tcp_write` matching `src/runtime/runtime_native.c:26609` and `src/compiler_rust/compiler/src/interpreter_extern/mod.rs:2024`.)*

### 2.2 Non-Spawning Thread Helpers Bound in `interpreter_core_host_abi`
- `rt_thread_available_parallelism() -> i64` (delegates to `spl_thread_cpu_count()`, clamped to `>= 1`, while preserving `spl_thread_cpu_count`'s existing owner restriction to `lib.nogc_sync_mut.io.process_governor`)
- `rt_thread_yield()` and `spl_thread_yield()`
- `spl_thread_sleep(millis: i64)`
- Also repaired pre-existing unresolved re-export `host_path_native as io_host_path_native` in `interpreter_run_abi.spl` to import from `std.nogc_sync_mut.fs.host_path`.

---

## 3. Honest Blocker Analysis: `rt_thread_spawn_isolated_with_args`

In `test/03_system/lib/media/hls_acquire_spec.spl`, `_serve_hls_origin` spawns a background loopback HTTP server via `thread_spawn_with_args` (`rt_thread_spawn_isolated_with_args`) that loops on `listener.accept_timeout(15000)` for 18 requests while the main thread concurrently executes `acquire_hls_ts_segment` / `acquire_hls_avc_pes`:

1. **Why synchronous/inline or zero-handle fallbacks are invalid:**
   - Evaluating the closure inline on the spawner thread blocks inside `listener.accept_timeout(15000)` for 15 seconds before the client ever runs, then closes the listener so every client connect fails (and deadlocks permanently on `accept()` / `Barrier.wait()`).
   - Returning `0` (`core_thread.spl` single-thread sentinel) passes `expect(h >= 0)` without starting the server and then fails downstream with `http_connect_failed`.
2. **Why OS-thread re-entry into `InterpreterBackendImpl` is not thread-safe without a multi-module refactor:**
   - `src/compiler/70.backend/backend/interpreter_calls.spl` uses process-wide mutable module globals (`_interp_copyout_depth/idx/vals`, `_interp_vs_frames`, `_interp_xfer_depth/idx`, `_interp_cs_depth/has_recv/recv/args`, `_interp_lent_tail_*`, `_interp_margs_owned`, `_interp_param_writes`) across every function/method call.
   - `src/compiler/70.backend/backend/interpreter_places.spl` mutates process-wide `_interp_receiver_write_back_depth` and `_interp_str_seg_cache` on every `me` method call (`TcpListener.close()`, `TcpStream.close()`, `BoundedHttpReadV1.feed()`).
   - `src/lib/nogc_sync_mut/fault_detection.spl` mutates process-wide non-atomic `var recursion_depth: i64` on every `call_hir_function`.
   - `src/compiler/70.backend/backend/env.spl` shares mutable `Environment`, `ObjectStore`, `RefStore`, and lazy `InterpModuleIndex` `Dict` maps without deep-cloning or synchronization; concurrent C-runtime `RtCoreDict`/`RtCoreArray` resize across pthreads is not thread-safe.
3. **Disposition:** `rt_thread_spawn_isolated_with_args` (and `rt_thread_spawn_isolated`) is deliberately left unbound (`None` in `interpreter_run_abi_typed`) so `InterpreterBackendImpl` fails closed with `"unbound extern function: rt_thread_spawn_isolated_with_args (no runtime binding)"`, and `stage2_hls_loopback_unbound_externs_2026-12-22` remains `open`.

---

## 4. Verification Receipts on `/tmp/wave-t-base-seed`

Seed SHA-256: `12c32a42b8c74063bace1937cd14c6f3e4ca8b97c978594303a41d5a8c6566c2`
Tested commit (`FIX_SHA`): `61dbdeb18ba564dbbcd6c679fc64f02feff1f853`

| Check / Spec | Command | Result | Counts / Duration |
|---|---|---|---|
| Syntax check (`interpreter_run_abi.spl`) | `<base-seed> check --syntax-only src/compiler/70.backend/backend/interpreter_run_abi.spl` | **PASS** (RC=0) | 1/1 file succeeded (17971ms) |
| New TCP + thread ABI unit & HIR loopback spec | `SIMPLE_LIB=src <base-seed> test test/01_unit/compiler/backend/interpreter_run_abi_tcp_thread_spec.spl --mode=interpreter` | **PASS** (RC=0) | **7/7 passed** (4738ms) |
| `interpreter_io_runtime_env_abi_spec.spl` | `SIMPLE_LIB=src <base-seed> test ... --mode=interpreter` | **PASS** (RC=0) | 3/3 passed |
| `interpreter_io_file_session_prevention_spec.spl` | `SIMPLE_LIB=src <base-seed> test ... --mode=interpreter` | **PASS** (RC=0) | 1/1 passed |
| `interpreter_core_host_abi_spec.spl` | `SIMPLE_LIB=src <base-seed> test ... --mode=interpreter` | **PASS** (RC=0) | 11/11 passed |
| `interpreter_random_hex_and_posix_abi_spec.spl` | `SIMPLE_LIB=src <base-seed> test ... --mode=interpreter` | **PASS** (RC=0) | 4/4 passed |
| `interpreter_publish_and_pool_abi_spec.spl` | `SIMPLE_LIB=src <base-seed> test ... --mode=interpreter` | **PASS** (RC=0) | 3/3 passed |
| `interpreter_run_abi_owner_and_coverage_prevention_spec.spl` | `SIMPLE_LIB=src <base-seed> test ... --mode=interpreter` | **PASS** (RC=0) | 3/3 passed |
| `interpreter_unbound_extern_error_spec.spl` | `SIMPLE_LIB=src <base-seed> test ... --mode=interpreter` | **PASS** (RC=0) | 5/5 passed |
