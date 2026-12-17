# RSS guard: one slow observation sample fails a long bootstrap run closed

- **Severity:** P2 (2 h 19 min of a Stage 2 compiler-test matrix thrown away; recorded as a rejection)
- **Found:** 2026-12-16, lane `work/free-me-copyback-20261215`
- **Component:** `scripts/resource/process-tree-rss-watchdog.pl:1378` (`record_sample_duration` ->
  "process observation exceeded observation budget")
- **Status:** CLOSED (fixed — verified on linux-aarch64 2026-12-16)

## What happened

`admit-built-stage2-compiler-tests.shs` on `stage2_freeme_697c4e0` (sha256 `b3c56645…`),
121 GiB aarch64 host, admitted at 01:01 after 31 exit-75 retries, ended at 03:23:

```
admit-stage2: tree RSS cap 60817408 KiB, build-threads=2 (... workers 2 (requested 8, host budget fits 2, timeout scale x4) ...)
rss-guard: measurement failed: process observation exceeded observation budget: one sample took
1064.65380592272 ms, budget 1000 ms. The /proc walk was descheduled (a cgroup memory.high reclaim
throttle or CPU starvation); raise the cgroup MemoryHigh ...
status=rss-measurement-failed  exit_status=89  peak_rss_kib=28594868  samples=83092
sample_gap_max_ms=596.18  sample_duration_max_ms=1064.65  observation_budget_ms=1000
admit-stage2: REJECTED (status=89)
```

`summary.env` holds only `compiler_version` PASS: the run died inside the next (full-CLI) task.
The tree was at 28.6 GB against a 60.8 GB cap; nothing was near a memory limit. The admission ran
under `nice -n 19` on a host with other native builds, which likely descheduled the `/proc` walk.

## Why it matters

One sample 64 ms over budget, out of 83,092, discards hours of work and writes a `rejection.env`
that blocks `resume-stage3-from-admitted.sh` until the matrix is re-run.

## Fix direction

- Fail closed only after several consecutive over-budget samples (or an over-budget ratio), not one.
- Or keep the watchdog process out of the observed tree's `nice` level and cgroup `memory.high`
  throttle, so its own sampling is not starved by the workload it guards.

## Second defect: the failed guard left the build running, orphaned

After the guard exited 89 at 03:23, the full-CLI build it was guarding kept running: at 05:27
`compiler.snapshot native-build --entry src/app/cli/_CliMain/main_and_help.spl --backend=llvm
--low-memory ...` (pid 1367606, PPID 1, nice 19, 3.66 GB RSS, 4 h 23 min elapsed) and its two
children were still alive. That orphan counted as a concurrent native build, so all 40 re-run
admissions (03:24-05:24) were refused with exit 75 by the lane's own leftover. The lane killed it
by PID. The guard's `containment_scope=observed-descendants-and-process-groups` did not terminate
the tree on a measurement failure; a fail-closed exit should stop what it was guarding.

- **Closure Receipt (2026-12-16, thor):** Fixed in PR #17801 (scripts/resource/process-tree-rss-watchdog.pl consecutive-sample threshold + cleanup and admit-built-stage2-compiler-tests.shs); repro & prevention specs verified on release/1.0.0. See `doc/09_report/evidence/p5_app_rel100_20261216/thor_linux_qemu_receipts.sdn` (`close_evidence reproducer=test/01_unit/scripts/rss_watchdog_session_helper_clang_lld_repro_spec.spl prevention=test/01_unit/scripts/rss_watchdog_session_helper_clang_lld_prevention_spec.spl`).
- **Windows Wave 2 Verification (2026-12-16, `91898e91aa13`):** Verified `perl -c`, live Perl unit/CLI watchdog contract (`--observation-budget-strikes=3`, reset, 3-spike fail, `metadata_only` skip), and `rss_watchdog_consecutive_overrun_repro_spec.spl` (`2/2`) + `rss_watchdog_consecutive_overrun_prevention_spec.spl` (`2/2`) on `simple.exe` `rc.71`.
