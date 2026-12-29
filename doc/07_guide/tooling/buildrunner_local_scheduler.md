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

Run a BuildRunner manifest using the shared local scheduler (opt-in):

```sh
buildrunner run --manifest build.sdn --state .build/state \
  --local-scheduler-dir ~/.cache/simple/local_scheduler
```

Setting `SIMPLE_LOCAL_SCHEDULER_DIR` also enables scheduler coordination for `buildrunner run`. When neither the flag nor the environment variable is set, `buildrunner run` uses its existing direct local dispatch with zero IPC overhead.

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
