# Stage 2 HIR matrix: worker-cap kill sealed as CRASH, budget too small, 6 GB overrun (2026-12-09)

Found while diagnosing the Stage 2 compiler-test matrix rejection of the
sanctioned bootstrap rerun at pin `3bee356e703` (row 880 of the 1.0.0 perf
follow-ups). Evidence: the run's `stage2-compiler-tests/aarch64-unknown-linux-gnu/`
(`rejection.env`, `verification/summary.env`) and
`verification/logs/compiler_cli_build.log` (per-owner status rows and module
counts).

The rejection listed 3 rows: CRASH `primary_attach_v1.spl`, FAILED
`backend/sdn.spl`, TIMEOUT `driver_public_compile_backends.spl`. Only `sdn.spl`
was a compiler bug, and it is already fixed by #15472 (spec pinned by #15687).
The other two are the harness defects below.

## 1. A worker killed at its 1 h V4 cap is sealed CRASH

`worker_hir_remaining_budget_v1` (`src/app/cli/worker_hir_owner_v1.spl`) clamps
each HIR worker's wall budget to `PROCESS_OBSERVATION_V4_MAX_WALL_BUDGET_NS` (1 h),
while the parent deadline is 7200 s. When the worker hits that cap, the V4 owner
kills it, but `deadline_expired` is only set by the parent's own deadline. So
`worker_hir_reaped_exit_code_v1` takes the `cleanup or signal_number != 0` arm
and returns `-1`, which is reported as CRASH, not `-2` (timeout).

- Observed: worker @0 had been on `primary_attach_v1.spl` for ~1.5 s when it was
  killed, 928 s of parse + 2668 s of claims after spawn.
- Repro that the module is healthy: the pin compiler builds that file alone in
  73 s at 1.2 GB, exit 0.
- Log row: `owner=0/1@0 status=CRASH exit=-1`. The owner's `deadline_ms` is the
  parent's (`worker_hir_owner_v1.spl:371`), never the clamped budget.
- Harm: the matrix reports a healthy module as a compiler CRASH. Under
  `--go-to-end` / `SIMPLE_NATIVE_GO_TO_END=1` (`native_build_main.spl:1518`)
  `hir_shard_recovery_crashed_rows_v1` (`driver_hir_recovery.spl:422`) exports
  such rows to the ICE skip list; it exports TIMEOUT rows as well, so
  relabelling alone does not keep a cap-killed module off that list. Whether a
  retry then seals the module FAILED is not yet traced.
- Fix direction: classify a kill at the clamped V4 budget as a timeout (`-2`)
  (e.g. pass "budget was clamped and elapsed >= budget" into the classifier),
  and do not export cap/deadline-killed in-flight modules to the skip list.

## 2. HIR matrix time budget covers only 57% of modules

Only 2441 of 4294 modules reached HIR within the 7200 s deadline (2438 passed;
`failed_modules=1856`); `unfinished=1853` never ran. One worker was admitted (31 GB admission estimate vs a 61.8 GB budget;
measured peak 6.4 GB), and each respawn after the 1 h cap re-parses for
740-930 s before doing any work. The TIMEOUT row
(`driver_public_compile_backends.spl`, lowers alone in 188 ms) is just whatever
was in flight at the deadline. Any rerun fails the same way on different files,
so the reported failures are a lower bound.

- Fix direction: admission estimate in line with the measured peak (more
  workers), and/or keep the parse across worker respawns.

## 3. Native codegen of a 503-module closure exceeds 6 GB

Compiling `driver_public_compile_backends.spl` standalone with the pin compiler:
its 503-module closure lowers through HIR in 621 s with 0 failures, then native
codegen was killed at the 6 GB cap (5.7 GB at module 216 of 503). This breaks
the owner rule that a whole build fits in 6 GB. Not yet root-caused.
