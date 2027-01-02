# Evidence: cache_daemon_tests_fail_under_load_2026-12-26

- **Bug ID**: `cache_daemon_tests_fail_under_load_2026-12-26`
- **Severity**: P3
- **Branch / Base**: `work/fix-cache-daemon-load-flakes-wave5f110-20261231` off `origin/release/1.0.0` (`20c5047b9a`)
- **Fix Commit (`source_sha`)**: `dfe0c2197491b1371ab33771754e19b3e89ecb02`
- **Rebuilt Seed Binary (`stage=seed`)**: `src/compiler_rust/target/release/simple`
- **Rebuilt Seed Digest**: `sha256:de3d0bb95e07fbc66ecf178d53fe1b8f60a28485115df1f9701e2d2db4a3df19`
- **Environment**: `linux-x86_64`
- **Date**: `2027-01-01`

## Root Cause

In `src/compiler_rust/runtime/src/cache_daemon_process_v1.rs`:

1. **Hardcoded 50 ms handshake I/O timeout in product helpers**: `exchange` and `serve_client` hardcoded `Duration::from_millis(50)` with no parameterization, so under heavy host load a test thread preempted for more than 50 ms failed the handshake.
2. **Brittle wall-clock test synchronization**:
   - `singleton_handshake_and_idle_exit_are_process_real` and `killed_daemon_leaves_no_authority_and_restart_is_equivalent` (line 414) launched `serve(..., 100, 120)` before client handshake and lock verification completed. Under host load, the server thread could expire its 100 ms idle timer before the test thread reached `try_connect` or `lock(fd) == -1`.
   - `hostile_socket_is_replaced_by_locked_authenticated_daemon_within_budget` called `rt_cache_daemon_route_v1` with hardcoded 250 ms connect budget and asserted `< 500 ms` wall time while also leaving a 10-second background daemon per test run.
   - `unavailable_singleton_falls_back_to_anchored_spool_within_budget` held the lock in a forked child via `libc::sleep(2)` and asserted `<= 250 ms` wall time even though `fork` plus `mkdirat` plus `fsync` can exceed 250 ms on a loaded host.
   - Running multiple `fork()`-using tests concurrently under default `cargo test` threads risked cross-test descriptor inheritance (`signal[1]`, `lock_fd`) and multi-threaded `fork()` hazards.
3. **Additional transport safety bugs fixed during audit**:
   - `rt_cache_daemon_route_v1` ignored the return value of `libc::poll(&mut pfd, 1, CONNECT_BUDGET_MS)` and proceeded directly to a blocking `libc::read(signal[0], ...)`, which could hang indefinitely if a launched child stalled past the connect budget.
   - `rt_cache_daemon_route_v1` forked a single child without reaping it, leaking zombie processes whenever a daemon exited (e.g., on lock contention or after idle exit).
   - `serve` leaked `lock_fd`, the bound socket file, and `ready_fd` if `set_nonblocking` or earlier setup steps failed; `poll`, `getrandom`, `pread`, `pwrite`, `openat`, `flock`, `fsync`, and `fdatasync` did not retry `EINTR`.

## Fix Summary

In `src/compiler_rust/runtime/src/cache_daemon_process_v1.rs`:

- Parameterized product transport helpers via `ServeConfig`, `RouteConfig`, `exchange_with_timeout`, `try_connect_with_timeout`, `serve_client_with_timeout`, `serve_with_config`, and `route_with_config`, while preserving exact production defaults (`HANDSHAKE_IO_TIMEOUT_MS = 50`, `CONNECT_BUDGET_MS = 250`, `IDLE_MIN_MS = 10_000`, `IDLE_MAX_MS = 12_000`) through thin wrappers and unchanged C ABI entrypoints `rt_cache_daemon_serve_v1` / `rt_cache_daemon_route_v1`.
- Added `wait_for_ready_signal(fd, budget)` with monotonic deadline polling, `EINTR` retries, immediate return on `poll == 0` (timeout) or `POLLHUP` without calling blocking `read`, and explicit failure signaling (`b'F'`) from `ReadySignalGuard::drop`.
- Replaced single-fork daemon launch with double-fork plus immediate `waitpid` reap of the intermediate child so zero zombie processes are left behind.
- Added RAII guards (`FdGuard`, `ReadySignalGuard`, `LockGuard`, `BoundSocket`) and `EINTR` retry loops across `open_root_checked`, `random_nonce`, `anchored_spool`, `lock`, `advance_epoch`, `fsync`, `fdatasync`, and `poll`/`accept`, plus static `SOCKET_NAME_C` avoiding repeated `format!` allocations.
- Replaced racy wall-clock assumptions in all four unit tests with event-driven pipe synchronization (`idle_gate_fd` to hold daemon alive until handshake and lock checks finish, then trigger real idle-timeout exit; `release_pipe` replacing `sleep(2)` in `holder`), generous test budgets (`TEST_IO_TIMEOUT = 5s`, `TEST_CONNECT_BUDGET = 5s`, `TEST_WALL_BUDGET = 10s`), `wait_lock_released` cleanup verification, and a module-local `FORK_TEST_LOCK` mutex.
- Added three prevention unit tests: `stalled_launch_falls_back_to_spool_without_blocking_read`, `handshake_timeout_parameterization_rejects_silent_peer_and_accepts_slow_peer`, and `invalid_and_relative_paths_fail_closed`.

## Scope Correction Note

The original shard listed `host_arch = aarch64` alongside `host_os = linux` and `stage = seed` because the flake was first observed on a loaded Linux aarch64 host. `cache_daemon_process_v1.rs` is gated strictly on `#[cfg(target_os = "linux")]` with zero architecture-specific code; the wall-clock load fragility applies universally on Linux hosts. Accordingly, `bug_scope_selectors` was refined to `host_os = linux` and `stage = seed`.

## Verification Results

All builds and tests ran under `MemoryMax=8G` (`systemd-run --user --scope -p MemoryMax=8G`).

1. **Rust unit tests (`cache_daemon_process_v1`)**:
   - Command: `CARGO_BUILD_JOBS=1 RUSTFLAGS="-C debuginfo=0" cargo test --manifest-path src/compiler_rust/Cargo.toml -p simple-runtime --lib cache_daemon_process_v1`
   - Result: `7 passed; 0 failed; 1 ignored` (active `#[test]` count = 7).
   - Ignored 10-12 s contract test (`-- --ignored`): `1 passed; 0 failed` (`10.01s`).
2. **60-round CPU-loaded stress test**:
   - Synthetic CPU load: 64 busy workers (`nproc * 2`), host 1-minute loadavg peaked at `36.24` (67 runnable threads).
   - 30 consecutive rounds with `RUST_TEST_THREADS=1`: `30/30 PASS` (210/210 test executions, 0 flakes).
   - 30 consecutive rounds with default multi-threaded runner: `30/30 PASS` (210/210 test executions, 0 flakes).
   - Post-run process audit: `0` zombie or leftover `simple_runtime` processes.
3. **Related runtime cache authority regression checks**:
   - `cache_daemon_host_authority_v1`: `4 passed; 0 failed`.
   - `cache_host_authority_v1`: `12 passed; 0 failed`.
4. **Rebuilt seed release binary**:
   - Command: `CARGO_BUILD_JOBS=2 cargo build --manifest-path src/compiler_rust/Cargo.toml --release --bin simple`
   - Binary: `src/compiler_rust/target/release/simple` (67 MB)
   - SHA-256: `de3d0bb95e07fbc66ecf178d53fe1b8f60a28485115df1f9701e2d2db4a3df19`
5. **Simple BDD reproducer and prevention specs run with rebuilt seed**:
   - `./src/compiler_rust/target/release/simple test test/02_integration/compiler/cache_daemon_process_load_flake_repro_spec.spl`: `2 passed, 0 failed` (`outcome=OK`).
   - `./src/compiler_rust/target/release/simple test test/02_integration/compiler/cache_daemon_process_timeout_sync_prevention_spec.spl`: `2 passed, 0 failed` (`outcome=OK`).
