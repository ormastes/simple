# Test runner fan-out has no effective host-free-memory admission on Windows; starves concurrent bootstrap

- **Severity:** P1 (host memory exhaustion; kills concurrent bootstrap stages)
- **Found:** 2026-12-15 20:42 KST, Windows 11, 128 GB host
- **Component:** `src/app/test_runner/nogc_sync_mut/resource_governor.spl`,
  `src/app/test_runner_new/test_runner_worker_admission.spl`,
  `src/lib/nogc_sync_mut/io/host_capacity.spl`
- **Status:** fix-implemented-verification-pending (partial; see Remaining)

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
   (`test_runner_worker_admission.spl:82`). Only the coarse `memory_percent` floor remains.
2. **Estimate vs reality.** The per-worker estimate is 512 MiB (`worker_mb` default,
   `test_runner_worker_admission.spl:77`), measured ~2.2 GB per `simple.exe` here.
3. **Reserve below policy.** Default reserve is `min(total/8, 8 GiB)`
   (`resource_governor.spl:137-141`), not the 24 GB free policy, unless host config
   `mem_reserve_free_mib` is set.
4. **Floor checked only at spawn.** `governor_can_spawn` samples once per spawn; workers
   that grow after spawn are not accounted for, so the floor is overshot.
5. **No cross-process admission.** Unlike the bootstrap planner's tree-RSS admission
   (`scripts/bootstrap`), the test runner does not consult other lanes' reservations;
   two runners or a runner plus a bootstrap each admit against the same free memory.

## Fix implemented (this change)

`governor_avail_mb_v1` (`resource_governor.spl`): when the host probe has no
MemAvailable (non-Linux), derive available MiB from the OS resource snapshot
(`total * (100 - memory_percent) / 100`) so the reserve/worker-fit cap is live on Windows.
Spec: `test/01_unit/lib/test_runner/resource_governor_avail_fallback_spec.spl`.

## Remaining (not done here)

- Raise the Windows default reserve to the 24 GB policy (or set `mem_reserve_free_mib`
  in host config) and use a measured per-worker estimate (`worker_mb` 512 -> ~2300).
- Apply the same fallback in `test_runner_auto_worker_budget_from_host_v1`.
- Host-wide admission shared with the bootstrap planner (reservation file/CAS, lockless).
