# BuildRunner Local Scheduler Guide

The BuildRunner local scheduler daemon coordinates CPU and RAM budgets across concurrent local builds, worktrees, and early-bootstrap P1/P2 steps using a single per-user/domain `std.daemon_sdk` service.

## Quick Start

Start the scheduler daemon:

```sh
buildrunner scheduler-daemon --dir ~/.cache/simple/local_scheduler
```

Check daemon status, effective capacities, pressure state, and wait reasons:

```sh
buildrunner scheduler-status --dir ~/.cache/simple/local_scheduler
```

Run a BuildRunner manifest using the shared local scheduler:

```sh
buildrunner run --manifest build.sdn --state .build/state \
  --local-scheduler-dir ~/.cache/simple/local_scheduler
```

On qualified Linux hosts (`cgroup` or `systemd-scope` enforcement with readable `MemTotal`/`MemAvailable`), `buildrunner run` automatically attaches to the default per-user scheduler directory (`$XDG_RUNTIME_DIR/simple/local_scheduler`, `$XDG_CACHE_HOME/simple/local_scheduler`, or `~/.cache/simple/local_scheduler`) if a live daemon is already running and reachable within 400 ms. If no daemon is running or registration fails in default mode, it falls back cleanly to standalone dispatch.

Explicit `--local-scheduler-dir` or `SIMPLE_LOCAL_SCHEDULER_DIR` stays **strict (fail-closed)**: if the daemon is unreachable or refuses registration, `buildrunner run` cancels active work and exits `2`. Opt out completely with:

```sh
buildrunner run --manifest build.sdn --state .build/state --no-local-scheduler
# or:
SIMPLE_LOCAL_SCHEDULER=0 buildrunner run --manifest build.sdn --state .build/state
```

Read-only commands (`verify`, `verify-settled`, `check`, `scheduler-status`) never auto-start or contact the daemon.

## Cross-Platform Provider Semantics

| Platform | Telemetry | Enforcement | Default-On Qualification |
| --- | --- | --- | --- |
| **Linux** | `MemAvailable`, ancestor cgroup v2 `memory.max - memory.current`, `memory.events`, PSI (`/proc/pressure/memory` when present) | `cgroup` or `systemd-scope` (`MemoryMax`, `MemorySwapMax=0`, `OOMPolicy=continue`) | **Qualified** (`qualified_linux_cgroup`) when memory telemetry is readable |
| **Windows** | WMI (`*MemorySize` KiB) and `MEMORYSTATUSEX` (`ull*` bytes -> KiB) with distinct physical (`ram_host`) and commit (`ram_commit`) limits | `job-object` (or `none` in interpreter) | Pending Windows host run (`unqualified_windows_pending_host_qual`) |
| **macOS** | `vm_stat` (page size from header, `free + inactive + speculative`) and `kern.memorystatus_vm_pressure_level` (`1`/`2`/`4`) | `macos-advisory` (explicitly reports weaker non-hard containment) | Opt-in only (`unqualified_macos_advisory`) |

## Low-Latency IPC (`scheduler.ipc`) & Benchmark

When `scheduler-daemon` starts, it binds an authenticated loopback TCP listener on `127.0.0.1:0` through `std.nogc_async_mut.net_service.local_framed_tcp_v1` and atomically writes `<dir>/ipc/scheduler.ipc` containing the bound `addr=127.0.0.1:<port>`, a random `token` per daemon start, and `pid`. The folder `ipc` and the file are for the owner only; if that cannot be proven, daemon and clients use the file spool. Requests and responses use a bounded (`65536`-byte) line-framed codec (`REQ_V1`/`RESP_V1`) with `TCP_NODELAY`, a single total frame deadline, and `io_tcp_accept_timeout` wakeup.

- Clients automatically use `<dir>/ipc/scheduler.ipc` when present and fall back transparently to `std.daemon_sdk` file-spool IPC if the endpoint file is absent, malformed, or unreachable (including in interpreter-only environments).
- `std.nogc_sync_mut.io.local_ipc_v1`'s `rt_local_unix_accept_v1` enforces distinct-UID peer credentials (cross-user gateway only), so same-UID local daemon IPC uses authenticated loopback TCP instead.
- On shutdown (`scheduler-stop`), the daemon removes `<dir>/ipc/scheduler.ipc` and closes the listener cleanly.

Measure round-trip grant+release latency against a running daemon:

```sh
simple_local_scheduler scheduler-bench --dir ~/.cache/simple/local_scheduler --iterations 50
```

`scheduler-bench` reports the active `transport` (`"loopback_tcp"` or `"file_spool"`) alongside `min`/`p50`/`p95`/`max` latencies in microseconds and milliseconds.

## Early-Bootstrap Coarse Grants (P1 / P2)

Acquire a coarse grant before launching Cargo/seed/native-build:

```sh
buildrunner scheduler-grant --dir ~/.cache/simple/local_scheduler \
  --session p1-main --action rust-seed-1 --class rust_seed \
  --cpu-slots 8 --est-ram-mib 8192 --wait-ms 30000
```

Release the grant after the process tree has exited:

```sh
buildrunner scheduler-release --dir ~/.cache/simple/local_scheduler \
  --generation 1 --grant-id <grant-id> --exit-code 0 \
  --termination exited --peak-ram-mib 6144 --duration-ms 45000
```

Stop the daemon cleanly:

```sh
buildrunner scheduler-stop --dir ~/.cache/simple/local_scheduler
```

## Bootstrap P1 / P2 & `resume-stage2-from-cache.sh`

Enable coarse phase grants across bootstrap runs without touching the sealed Stage 2 environment allowlist:

```sh
sh scripts/bootstrap/bootstrap.shs --full --local-scheduler-dir ~/.cache/simple/local_scheduler
# or via environment variable for phase1.shs, phase2.shs, or resume-stage2-from-cache.sh:
SIMPLE_LOCAL_SCHEDULER_DIR=~/.cache/simple/local_scheduler sh scripts/bootstrap/phase1.shs
SIMPLE_LOCAL_SCHEDULER_DIR=~/.cache/simple/local_scheduler sh scripts/bootstrap/phase2.shs
SIMPLE_LOCAL_SCHEDULER_DIR=~/.cache/simple/local_scheduler sh scripts/bootstrap/resume-stage2-from-cache.sh /abs/path/to/build/out
```

When `SIMPLE_LOCAL_SCHEDULER_DIR` is unset, `scripts/bootstrap/bootstrap-local-scheduler.shs` is a zero-overhead no-op. Set `SIMPLE_LOCAL_SCHEDULER_REQUIRED=1` to fail closed with exit `75` if the client binary or daemon is unreachable.

The standalone helper entrypoint `src/app/buildrunner/local_scheduler_main.spl` builds `simple_local_scheduler` with zero `src/compiler/**` dependencies so early-bootstrap P1/P2 runs can coordinate before the full `simple_build_runner` binary exists. `bootstrap-local-scheduler.shs` checks `SIMPLE_LOCAL_SCHEDULER_CLIENT`, then `simple_local_scheduler` or `simple_build_runner` under `bin/release/*/` and `PATH`.

## Parallel Test Runner Bridge

Setting `SIMPLE_LOCAL_SCHEDULER_DIR` also enables `src/app/test_runner/nogc_sync_mut/local_scheduler_bridge_v1.spl` inside `test_runner_async.spl`: parallel test runs register as `tr-<pid>`, clamp their worker cap on daemon status refreshes (pausing at `0` under `drain`/`emergency`), acquire `ACTION_CLASS_TEST` grants per worker, and release them on exit/timeout so builds and tests share one host budget.

## Key Behaviors

- **CPU-bound saturation:** Grants up to each action's `max_cpu_slots` within effective CPU quota minus reserve and external contention.
- **Memory-overflow prevention:** Computes residual RAM across host `MemAvailable - reserve`, cgroup `memory.max - memory.current`, and managed limits while reserving full unstarted grants and conservative remaining growth for running grants.
- **Pressure states:** Transitions `normal -> constrained -> drain -> emergency -> recovery -> normal` with hysteresis, a 2-second stable recovery window, and single-victim reap-before-next-evict for replayable actions.
- **Missing PSI:** When `/proc/pressure/memory` is absent, probes mark PSI unavailable (`-1`) and continue using `MemAvailable` and cgroup `memory.events`.
- **Crash recovery:** Persists active grants atomically in `<dir>/leases.sdn`; on restart, retains live-PID reservations and reclaims dead-PID orphans.
