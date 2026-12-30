# Architecture: BuildRunner Local Scheduler & Memory Pressure

## Overview

The BuildRunner local scheduler separates **per-build DAG/output authority** (`TaskRunnerV1` and `builder_cli_run_locked_v1`) from **shared host CPU/RAM admission** (`local_scheduler_daemon_v1`).

```mermaid
flowchart TD
  CLI["BuildRunner / P1 / P2 clients"] --> Client["local_scheduler_client_v1"]
  Runner["builder_cli_run_locked_v1"] --> Client
  Client <-->|"std.daemon_sdk framed requests"| Daemon["local_scheduler_daemon_v1"]
  Daemon --> Core["local_scheduler_core_v1 (pure)"]
  Daemon --> Probe["local_scheduler_probe_v1"]
  Daemon --> Journal["leases.sdn (atomic SDN)"]
  Probe --> HostCap["std.nogc_sync_mut.io.host_capacity"]
  Probe --> Scope["std.nogc_sync_mut.io.resource_scope"]
  Daemon --> TestGov["resource_governor (peer reservations)"]
  Core --> Types["local_scheduler_types_v1"]
```

## Module Boundaries

1. **`src/app/buildrunner/local_scheduler_types_v1.spl`** — Shared constants, action classes, pressure states, admission outcomes, protocol version/kinds, config defaults, and typed structs.
2. **`src/app/buildrunner/local_scheduler_pressure_v1.spl`** — Pure CPU/RAM budget math, remaining-growth floor, bounded peak/duration history with forced-stop floors, 5-state pressure transition evaluator, and single-victim eviction scorer.
3. **`src/app/buildrunner/local_scheduler_core_v1.spl`** — Pure deterministic admission engine, weighted DRF sorting, aging reservation + Slurm backfill, nested grant subdivision, and session/grant lifecycle. Zero I/O calls.
4. **`src/app/buildrunner/local_scheduler_probe_v1.spl`** — Pure parsers for Linux PSI (`/proc/pressure/memory`) and cgroup v2 `memory.events`, container-aware safety reserve math, adaptive cadence helper, and live host probe delegating to `host_capacity_probe_v1` and `resource_scope_memory_enforcement`.
5. **`src/app/buildrunner/local_scheduler_daemon_v1.spl`** — Singleton daemon over `std.daemon_sdk.daemon.DaemonRunner`, durable SDN lease journal codec, dead-PID reconciliation on startup, stale-generation rejection, cross-process `resource_governor` reservation bridge, and owned request dispatch.
6. **`src/app/buildrunner/local_scheduler_client_v1.spl`** — Typed IPC client helpers and early-bootstrap CLI (`scheduler-daemon`, `scheduler-status`, `scheduler-grant`, `scheduler-release`, `scheduler-stop`).

## Ownership Invariants

- **Single reservation owner:** Top-level grants charge host CPU/RAM. Nested child grants (`parent_grant_id != ""`) subdivide their parent's reserved CPU/RAM and are skipped by global remaining-growth sums.
- **No double spending:** The daemon updates `active_grants` in the same deterministic turn that produces `ADMIT_GRANTED`.
- **Single-victim eviction:** Only one replayable active top-level grant may be evicted at a time (`pending_evict_grant_id`); another eviction waits until completion/reap clears it.
- **Generation fencing:** Completion/release messages with a mismatched `daemon_generation` are rejected without altering current grants.
- **Opt-in zero-overhead default:** Invoking `buildrunner run` without `--local-scheduler-dir` (or `SIMPLE_LOCAL_SCHEDULER_DIR`) bypasses daemon IPC completely.
