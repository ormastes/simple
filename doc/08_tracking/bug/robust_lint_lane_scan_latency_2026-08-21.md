# Robust lint lane scan exceeds bounded verification time

Status: Open

After repairing split profile parsing and lint admission, running robust lint
over `src/lib/nogc_async_mut` produced no terminal verdict or filtered SFFI
diagnostic within 120 seconds and was stopped. Per-file robust checks terminate,
so the defect is in directory-scale discovery/execution rather than SFFI009 or
SFFI010 semantics.

The migration workaround is the source-only SFFI call-authority census. It
scans the complete owned source/test tree in 24.21 seconds with 7,424 KiB peak
RSS and supports a fail-on-missing gate. It is deliberately not called from a
runtime hot path.

Required fix: profile directory lint with phase timings, reuse parsed/compiler
state across files, avoid repeated module loading, and add a realistic warm
latency/RSS release gate. Do not weaken or skip AST lints to meet the target.


---

## Lane disposition 2026-11-13 (p3-misc-b)

open scan-latency item per in-file status (no terminal verdict produced); owner: robust-lint lane.
---

## Lane disposition 2026-11-13 (live-p3-l4, work/live-p3-l4-20261113, base f790f7f266e)

Concurs with p3-misc-b: the recorded required fix (phase timings, cross-file compiler-state reuse, avoiding repeated module loading, warm latency/RSS release gate) is a lint-lane performance program, and the migration workaround (source-only SFFI call-authority census, 24.21 s / 7.4 MiB over the whole tree) remains the honest fallback. Profiling directory-scale lint on this Windows interpreter host would produce numbers no one can gate on. No in-lane change. Owner: robust-lint lane.

## Update 2026-11-29

- **Lane:** `lint-doctest` (`work/p3-app-lint-doctest-20261129`) — **LIVE REPRODUCED, KEPT OPEN**.
- **Live checks:**
  - `sh scripts/check/check-lint-cost-budget.shs` -> `PASS — 1 fixture(s) checked, lint completed in 2s of a 240s budget (load=13.05, concurrent simple=14)`.
  - `timeout 45 bin/simple lint --profile=robust src/lib/nogc_async_mut` -> exited `124` (timed out after 45.01s, `user 3m59.389s`, `sys 2m33.469s`, printing `[engine-demotion] reason=lint-jit-parity-unproven detail=src/app/cli/lint_entry.spl` and no terminal verdict). Under the Rust bootstrap seed, `run_lint_command` fans out child processes that each interpret `lint_entry.spl`.
- **Status:** `open` -> `open` (shard `doc/08_tracking/bug/db/robust_lint_lane_scan_latency_2026-08-21.sdn` created and sealed; requires Stage 3/4 pure-Simple compiled binary + cross-file compiler/module-state reuse).
