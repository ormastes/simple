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

## Key Behaviors

- **CPU-bound saturation:** Grants up to each action's `max_cpu_slots` within effective CPU quota minus reserve and external contention.
- **Memory-overflow prevention:** Computes residual RAM across host `MemAvailable - reserve`, cgroup `memory.max - memory.current`, and managed limits while reserving full unstarted grants and conservative remaining growth for running grants.
- **Pressure states:** Transitions `normal -> constrained -> drain -> emergency -> recovery -> normal` with hysteresis, a 2-second stable recovery window, and single-victim reap-before-next-evict for replayable actions.
- **Missing PSI:** When `/proc/pressure/memory` is absent, probes mark PSI unavailable (`-1`) and continue using `MemAvailable` and cgroup `memory.events`.
- **Crash recovery:** Persists active grants atomically in `<dir>/leases.sdn`; on restart, retains live-PID reservations and reclaims dead-PID orphans.
