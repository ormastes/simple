# BuildRunner Local Scheduler Qualification Report (2026-12-29)

## Environment & Artifacts

- **Host:** Linux `aarch64` (`14` logical CPUs, cgroup v2 unified hierarchy, `systemd-run` user scopes available, `/proc/pressure/memory` absent -> PSI reports `-1` gracefully).
- **Pure-Simple compiler:** `/tmp/w21-stage2-fresh/simple` (`Simple v1.0.2`, true `file -> obj` default).
- **Standalone native scheduler helper:** `src/app/buildrunner/local_scheduler_main.spl` -> compiled to `simple_local_scheduler`:
  - Size: `3.9 MiB` (`130` modules, `112` object files linked, `18` objectless, zero `src/compiler/**` dependencies).
  - Format: `ELF 64-bit LSB pie executable, ARM aarch64, version 1 (SYSV), dynamically linked` (`BuildID[sha1]=087131b905a05eb426c0222ff1cd8c0a60de2b04`).
  - SHA-256: `34603fb0a765191ba962cd2fab7bfa876137bb3c10f6e07a4de468766e0114ad`.
  - Build result: `SCHED_NATIVE_BUILD_RC=0`, `[build] phase=link state=succeeded unit_kind=objects done=112 total=112 remaining=0`.

## Native-Build Status of Full `src/app/buildrunner/main.spl` (Pre-Existing Compiler Blockers)

A full `native-build` of `src/app/buildrunner/main.spl` (`1095` modules) ran with `SIMPLE_FILE_WORKERS=1`. **All local scheduler and modified BuildRunner modules passed HIR cleanly with `failed=0`:**
- `app.bootstrap_builder.cli_args` (`done=2 failed=0`)
- `app.buildrunner.local_scheduler_types_v1` (`done=4 failed=0`)
- `app.buildrunner.local_scheduler_pressure_v1` (`done=30 failed=0`)
- `app.buildrunner.local_scheduler_core_v1` (`done=34 failed=0`)
- `app.buildrunner.host_slots_v1` (`done=73 failed=0`)
- `app.buildrunner.local_scheduler_client_v1` (`done=75 failed=0`)
- `app.buildrunner.local_scheduler_daemon_v1` (`done=90 failed=0`)
- `app.buildrunner.local_scheduler_probe_v1` (`done=112 failed=0`)

The full `main.spl` link exited `1` solely due to **3 pre-existing typecheck errors in `src/compiler/**`** (outside this lane's scope):
1. `src/compiler/80.driver/cache/journal/action_root_journal_v1.spl:147` (`E1003`: `ActionRootRecordV1` vs `JournalRecoveryV1` in `recover_action_root_journal_v1`).
2. `src/compiler/80.driver/cache/summary/summary_store_v1.spl:115,596,613,637` (`E1003`: `text` vs `[u8]`, `DbRow` vs `Result<SummaryLookupV1<...>, SummaryErrorV1>`).
3. `src/compiler/20.hir/frozen_provider_table_v1.spl:2270,2271,2272,2284` (`[W-TYPE-ARRAY-ELEM]`: `[i64]` vs `[u8]` in `frozen_provider_artifact_to_kind6_v1`).

## Live OS & Tight-Cgroup Verification (Against Real Native `simple_local_scheduler` ELF)

### Proof 1: Two Concurrent OS Clients Sharing One `2048 MiB` / `4-CPU` Managed Budget — PASS
- Daemon started outside test scopes (`pid=2552856`, `enforcement_kind: "systemd-scope"`, `limiting_boundary: "ram_managed"`, `standalone_max_ram_kib: "2097152"`).
- Client `wt-1` requested `1536 MiB / 2 CPU` -> `outcome: "granted"`, `grant_id: "g-1-1"`, `G1_RC=0`.
- Client `wt-2` requested `1024 MiB / 2 CPU` (`--wait-ms 10000`) concurrently -> queued cleanly (`residual_ram_kib: "524288"`, `active_grant_count: "1"`, `queued_action_count: "1"`).
- Releasing `wt-1` (`peak-ram-mib 1400`) immediately admitted `wt-2` (`grant_id: "g-1-2"`, `reserved_ram_kib: "1576960"` reflecting learned `1400 MiB * 1.1` peak estimate, `G2_RC=0`).
- After releasing `wt-2`: `active_grant_count: "0"`, `queued_action_count: "0"`.

### Proof 2: Two Concurrent `builder_cli_run_v1` Worktrees + Live Crash-Recovery Reconciliation — PASS
- Launched two real concurrent OS `builder_cli_run_v1` processes (`wt_a` pid `2553108`, `wt_b` pid `2553109`) against the live native daemon (`--managed-mem-mib 2048 --max-jobs 4`).
- Both registered distinct sessions, received distinct sequential grants (`g-1-1` for `t-beta`, `g-1-2` for `t-alpha`), called `ACK_LAUNCH` (`started=1` with distinct `scope_id` attempt paths), and persisted atomically to `leases.sdn`.
- Note: The Rust seed interpreter lacked `rt_driver_submit_child_exit` at wait time, causing both interpreter processes to abort after launch ack (leaving their grants retained safely in `leases.sdn`).
- **Live restart reconciliation (`Proof 2B`):** Restarting the native `simple_local_scheduler` daemon against that exact `leases.sdn` automatically bumped `daemon_generation` from `1` to `2`, reclaimed both dead-PID orphaned leases (`reclaimed_on_boot: "2"`, `retained_on_boot: "0"`, `active_grant_count: "0"`), and shut down cleanly (`stopped: true`, `DAEMON2_RESTART_RC=0`).

### Proof 3: `64 MiB` Tight-Cgroup OOM Containment (`systemd-run --user --scope`) — PASS
- Acquired grant `g-1-3` (`oom-victim`, `64 MiB`).
- Executed a `96 MiB` allocating child inside `systemd-run --user --scope --quiet --property=MemoryMax=67108864 --property=MemorySwapMax=0 --property=OOMPolicy=continue`.
- Result: `OOM_SCOPE_RC=137`, `CHILD_RC=137 OOM_EVENTS=oom 1 oom_kill 1`.
- Native scheduler daemon PID `2552856` survived unharmed (`DAEMON_ALIVE_AFTER_OOM=YES`, `ok: "true"`, `pressure_state: "normal"`).
- Released `g-1-3` with `--termination oom --peak-ram-mib 64`, then verified a subsequent healthy `scheduler-grant` returned `POST_OOM_HEALTHY_GRANT_RC=0`.

### Proof 4: Early-Bootstrap Helper (`scripts/bootstrap/bootstrap-local-scheduler.shs`) — PASS
- `bls_acquire_phase_grant ... phase1 rust_seed 8 1024` clamped requested `8` jobs to `BLS_ADMITTED_JOBS=4` (`grant_id=g-1-5`, `gen=1`, `P1_HELPER_RC=0`, receipt written).
- `bls_release_phase_grant 0 exited 512` released cleanly (`P1_RELEASE_HELD=0`).
- Oversized `est_ram_mib=4096` (> `2048 MiB` managed cap) failed closed with `P1_OVERSIZED_RC=2` (`structurally impossible (factor=structural_ram)`, with lower-memory hint).
- Clean stop: `stopped: true`, `DAEMON_EXIT_RC=0`.

## Automated Spec Results

| Spec | Result |
| --- | --- |
| `test/01_unit/app/buildrunner/dynamic_host_slots_spec.spl` | **3/3 PASS** (PR #22271) |
| `test/01_unit/app/buildrunner/local_scheduler_admission_spec.spl` | **8/8 PASS** (PR #22271) |
| `test/02_integration/app/buildrunner/local_scheduler_daemon_multi_client_spec.spl` | **3/3 PASS** (PR #22271) |
| `test/03_system/app/buildrunner/feature/buildrunner_local_scheduler_spec.spl` | **2/2 PASS** (PR #22271) |
| `test/01_unit/app/test_runner/local_scheduler_bridge_spec.spl` | **3/3 PASS** (this PR) |
| `test/02_integration/app/buildrunner/bootstrap_local_scheduler_helper_spec.spl` | **4/4 PASS** (this PR) |

## Remaining Follow-Up (Milestone 4 & Full `main.spl` Link)

- Fix the 3 pre-existing `src/compiler/**` typecheck errors above to link the full `src/app/buildrunner/main.spl` binary (meanwhile `simple_local_scheduler` serves as the independently deployable native helper).
- Complete Milestone 4 warm/no-op p95 and 2x/4x build benchmarks, standalone P2 `6 GiB` memory profiling, Windows Job Object / macOS pressure qualification, and default enablement.
