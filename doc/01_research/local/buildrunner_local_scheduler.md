# Local Research: BuildRunner Local Scheduler & Memory Pressure

Date: 2026-12-29
Audited branch: `release/1.0.0` (worktree base `cd57d751b6f`, design baseline `838b21d4924c18970c9bc32a0f872831f8be3c84`)

## Existing Owners Audited

| Module | Role | Key Findings / Reuse |
| --- | --- | --- |
| `src/app/buildrunner/runner.spl` | Thin facade over `std.common.task_runner.scheduler` | Retains DAG readiness, single-flight analysis, journal/WAL codecs, and output verification per build. |
| `src/app/buildrunner/cli.spl` | BuildRunner manager CLI & local dispatch loop (`builder_cli_run_locked_v1`) | Checks `build_runner_live_host_slots_v1` per ready task before `builder_transport_start_v1`. Ideal opt-in hook for daemon grants without altering non-daemon paths. |
| `src/app/buildrunner/host_slots_v1.spl` | Dynamic host slot helper | Provides `build_runner_dynamic_host_slots_v1` and `build_runner_daemon_admitted_slots_v1`, but preserves `total_limit >= 1` forward progress even when an oversized job cannot fit. Needs an explicit oversized admission helper. |
| `src/app/buildrunner/bootstrap_session_coordinator_v1.spl` | SDN lease & phase handoff coordinator | Provides `HostWorkloadSnapshotV1` and `daemon_admit_workload_v1` with `defer`/`throttle`/`admit`/`reject` verdicts, but no DRF fairness, aging reservation, remaining-growth accounting, or 5-state pressure machine. |
| `src/lib/nogc_sync_mut/io/host_capacity.spl` | Fork-safe procfs/cgroupfs capacity probes | Reads `/proc/loadavg`, `/proc/meminfo`, `/proc/self/cgroup`, cgroup v2 `memory.max`/`memory.current`/`cpu.max`, and cgroup v1 memory hierarchy. No PSI (`/proc/pressure/memory`) or `memory.events` parsing yet. |
| `src/lib/nogc_sync_mut/io/resource_scope.spl` | Linux cgroup v2 / systemd-scope / Windows Job Object observations | Reports `resource_scope_memory_enforcement()` (`cgroup`, `systemd-scope`, `rlimit-as`, `job-object`, `none`). |
| `src/lib/nogc_sync_mut/daemon_sdk/*` | Singleton lock, file spool IPC, `DaemonRunner` poll loop | `daemon_runner_start`, `run_poll_cycle_owned_v1`, `daemon_submit_and_wait`, `daemon_stop`, and `daemon_ensure_responsive`. Ready to host the local scheduler daemon. |
| `src/lib/common/task_runner/memory_admission.spl` | Shared saturating KiB/byte admission arithmetic | Pure `task_memory_charge_v1`, `task_memory_add_v1`, `task_memory_fits_v1`. |
| `src/app/test_runner/nogc_sync_mut/resource_governor.spl` | Parallel test runner governor | Exposes `governor_cross_process_reserved_mb_v1` reading `leases/*.sdn` and `test_reservations/*.sdn`. Scheduler daemon can bridge this to avoid double-spending host RAM with test runs. |
| `src/app/bootstrap_builder/cli_args.spl` | Strict CLI parser for BuildRunner | Cleanly accepts an opt-in `--local-scheduler-dir DIR` flag for `run`. |
| `src/app/bootstrap_builder/native_group_linux_broker.spl` | Independent Linux pidfd + cgroup v2 broker | Owns process-tree cleanup and peak memory receipts; scheduler grants integrate cleanly above it. |

## Host Environment Observations (Linux aarch64)

- 14 logical CPUs, ~125 GiB RAM total (~71 GiB available), 0 swap.
- `/sys/fs/cgroup/cgroup.controllers` present (cgroup v2 unified hierarchy).
- `/usr/bin/systemd-run` available.
- `/proc/pressure/memory` is **absent** on this host kernel; PSI probing must treat missing files as unavailable (`-1`) and fall back gracefully to `MemAvailable` + cgroup `memory.max`/`memory.current`/`memory.events`.

## Gaps Addressed

1. Cross-client/worktree shared CPU and RAM budget in a single local daemon.
2. Accurate remaining-growth accounting (unstarted full reservation + started remaining growth floor) with zero double-counting for nested child grants.
3. Weighted DRF fairness, critical-path priority, heavy-action aging reservation, and Slurm-style bounded backfill gated by credible duration evidence.
4. 5-state hysteresis pressure controller (`Normal`, `Constrained`, `Drain`, `Emergency`, `Recovery`) with single-victim reap-before-next-evict and forced-stop peak learning.
5. Structural impossibility detection and limiting-factor diagnostics (`cpu`, `ram_host`, `ram_cgroup`, `ram_managed`, `link_slot`, `output_lock`, `aged_reservation`, `pressure_drain`, `unknown_capacity`, `structural_ram`).
6. Crash-safe SDN lease journal reconciliation and early-bootstrap coarse grant CLI commands.
