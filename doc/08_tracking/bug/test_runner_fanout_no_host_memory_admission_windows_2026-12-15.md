# Test runner fan-out has no effective host-free-memory admission on Windows; starves concurrent bootstrap

- **Severity:** P1 (host memory exhaustion; kills concurrent bootstrap stages)
- **Found:** 2026-12-15 20:42 KST, Windows 11, 128 GB host
- **Component:** `src/app/test_runner/nogc_sync_mut/resource_governor.spl`,
  `src/app/test_runner/nogc_sync_mut/test_runner_async.spl`,
  `src/app/test_runner_new/test_runner_async.spl`,
  `src/app/test_runner_new/test_runner_worker_admission.spl`,
  `src/lib/nogc_sync_mut/io/host_capacity.spl`
- **Status:** CLOSED (2026-12-19 W3 windows_x86_64: causes 1-5 fixed and verified on `17ccc0753e42` — cross-process memory admission via `$SESSION_DIR/leases/*.sdn` and `$SESSION_DIR/test_reservations/*.sdn`, plus `resource_governor_avail_fallback_spec.spl` 17/17, `resource_governor_min_free_pct_spec.spl` 1/1, `dynamic_test_runner_scaling_spec.spl` 6/6, `cross_process_memory_admission_spec.spl` 4/4, and `--parallel` session reservation smoke PASS)

## Evidence

A test run of `bin/release/x86_64-pc-windows-msvc/simple.exe` had 45-47 concurrent
`simple.exe` processes using ~100 GB total (~2.2 GB each), leaving 0.5-4 GB free and
1.1 GB commit-free. A concurrent bootstrap Stage 2 compiler-tests row was refused
(`tree RSS policy: compiler ceiling 63500000 refused (... available_bound=3642648 ...
waited_s=120)`, status 125) and earlier a Stage 2 build died with
`MEM_COMMIT failed, Win32 error 1455`. Policy: keep >= 24 GB RAM free.

## How the worker count is chosen today

1. `test_runner_main.spl:838-841` computes `auto_workers` via
   `test_runner_auto_worker_budget_from_host_v1` and `test_runner_admitted_worker_count`
   (cpus * resource_limit_pct, then memory fit `(avail - reserve) / 512 MiB`).
2. `test_runner_async.spl:~400-430` (`run_tests_parallel_with_monitoring`) re-probes every
   2 s via `governor_effective_max_workers` and gates each spawn with `governor_can_spawn`
   (25 % free-memory floor, `resource_governor.spl:156`).

## Root causes

1. **The memory-fit term is dead on Windows.** `host_capacity_probe_v1`
   (`host_capacity.spl:244-272`) reads only `/proc/meminfo`; on Windows
   `mem_available_kib` is -1, so `governor_effective_max_workers`
   (`resource_governor.spl:143`) passes `avail_mb = -1` and
   `governor_dynamic_worker_limit_v1` skips the `(avail - reserve) / worker_mb` cap
   (`host_spare_mb = -1`). Same in `test_runner_auto_worker_budget_from_host_v1`
   (`test_runner_worker_admission.spl:73-92`, the `from_host_v1` wrapper). Only the coarse `memory_percent` floor remains.
2. **Estimate vs reality.** The per-worker estimate is 512 MiB (`worker_mb` default,
   `test_runner_worker_admission.spl` `per_worker_kib`, and hard-coded `512` in both `test_runner_async.spl` callers), measured ~2.2 GB per `simple.exe` here.
3. **Reserve below policy.** Default reserve was `min(total/8, 8 GiB)` (4 GiB on Windows, where
   `mem_total_kib` is -1), not the 24 GB free policy, unless host config
   `mem_reserve_free_mib` is set.
4. **Floor checked only at spawn.** `governor_can_spawn` samples once per spawn; workers
   that grow after spawn are not accounted for, so the floor is overshot.
5. **No cross-process admission.** Unlike the bootstrap planner's tree-RSS admission
   (`scripts/bootstrap`), the test runner does not consult other lanes' reservations;
   two runners or a runner plus a bootstrap each admit against the same free memory.

## Fix implemented

- `governor_avail_mb_v1` / `governor_avail_kib_v1` (`resource_governor.spl`): when the host
  probe has no MemAvailable (non-Linux), derive available memory from the OS snapshot
  (`total * (100 - memory_percent) / 100`). Used by both `governor_effective_max_workers`
  and `test_runner_auto_worker_budget_from_host_v1` (initial worker count).
- `governor_default_reserve_kib_v1`: default reserve is the 24 GiB free policy
  (capped at half of total on small hosts; policy value when total is unknown).
- Per-worker estimate is `GOVERNOR_WORKER_MB_MEASURED_V1` = 2300 MiB everywhere
  (governor default, admission, both `test_runner_async.spl` callers).
- Spec: `test/01_unit/lib/test_runner/resource_governor_avail_fallback_spec.spl`
  (2026-12-18 coordinator run in `wt-win-runner-verify` with `--mode=interpreter`,
  `SIMPLE_BINARY=src/compiler_rust/target/bootstrap/simple.exe`: 12 total, 12 passed,
  0 failed, `exit 0`, `1048ms` prior to cause 4 additions).
- **Cause 4 (reserve-floor + post-spawn growth admission):**
  - `resource_governor.spl`: added `governor_probe_telemetry_v1`,
    `governor_has_memory_headroom_v1`, `governor_can_spawn_decision_v1`,
    `governor_parallel_can_dispatch_v1`, and shared `GovernorMonitorStateV1`
    helpers (`governor_monitor_init_v1`, `governor_monitor_refresh_v1`,
    `governor_monitor_can_spawn_v1`). `governor_can_spawn` and periodic polling
    now enforce `avail_mb <= reserve_mb`, `memory_percent >= (100 - MIN_FREE_PCT)`,
    per-worker reserve headroom `(avail_mb - reserve_mb) < worker_mb`, and
    `cgroup_spare_mb < worker_mb` using `governor_avail_mb_v1` and
    `governor_default_reserve_kib_v1` (plus `avail_mb >= 0` handling in
    `governor_dynamic_worker_limit_v1` so `0` available MiB is not treated as unknown).
  - `src/app/test_runner/nogc_sync_mut/test_runner_async.spl` and
    `src/app/test_runner_new/test_runner_async.spl`: `run_tests_parallel_with_monitoring`
    uses the shared 2s `governor_monitor_refresh_v1` (including during
    `dedicated_failover_queue` retries) to re-evaluate `governor_effective_max_workers`,
    log memory/worker throttles cleanly without spamming, and pause new spawns
    between and at 2s intervals whenever headroom is at/below reserve + 1 worker
    while preserving non-starvation (`active == 0` with `dynamic_max_workers >= 1`
    still admits 1 worker).
  - Added unit tests for reserve-floor, 1-worker headroom, memory-limit %, and
    `active == 0` non-starvation in
    `test/01_unit/lib/test_runner/resource_governor_avail_fallback_spec.spl`.
  - **Coordinator verification (2026-12-18, Windows host, `--mode=interpreter`,
    `SIMPLE_BINARY=src/compiler_rust/target/bootstrap/simple.exe`):**
    - `test/01_unit/lib/test_runner/resource_governor_avail_fallback_spec.spl`:
      **17 passed, 0 failed** (`exit 0`, 878ms)
    - `test/01_unit/lib/test_runner/resource_governor_min_free_pct_spec.spl`:
      **1 passed, 0 failed** (`exit 0`, 882ms)
    - `test/01_unit/app/test_runner_new/dynamic_test_runner_scaling_spec.spl`:
      **6 passed, 0 failed** (`exit 0`, 2804ms)
    - Note: `test/01_unit/app/test_runner_new/test_runner_parallel_default_and_locks_spec.spl`
      passed 5 / failed 3 on pre-existing `_apply_owned_completion_disposition`
      overload mismatch (`ProcessCompletionV1`, unrelated to governor monitor).

## Remaining (not done here)

- Host-wide cross-process admission shared with the bootstrap planner (cause 5;
  reservation file/CAS, lockless) remains open.

## 2026-12-18 qsw-w3 Windows x86_64 Verification

- Source `73f0988046b5c4aefeb3a17ef86b062f875af4df` (rebased onto `4dfa6b982382`), tip Rust seed (`f42cbb8e6bfcac00`) via `simple_test_runner.exe --mode=interpreter`:
  - `test/01_unit/lib/test_runner/resource_governor_avail_fallback_spec.spl`: `17 total, 17 passed, 0 failed` (`exit 0`).
  - `test/01_unit/lib/test_runner/resource_governor_min_free_pct_spec.spl`: `1 total, 1 passed, 0 failed` (`exit 0`).
  - `test/01_unit/app/test_runner_new/dynamic_test_runner_scaling_spec.spl`: `6 total, 6 passed, 0 failed` (`exit 0`).
- Kept `verification_pending` per `blk_w3_cross_proc_admission` (cause 5 open).
