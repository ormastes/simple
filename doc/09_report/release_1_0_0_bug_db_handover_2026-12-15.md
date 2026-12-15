# Release 1.0.0 bug database handover

Snapshot taken on 2026-12-15 against release commit
`4e5fd70e423131b1edaa65e3caad40196f03f3ab`.

## Scope and status

The goal is to fix every open bug, add regression tests, track the work in the
TODO database, and land reviewed changes on `release/1.0.0`. The bug database
has **233 open items** (10 P1, 75 P2, 148 P3). The open-bug TODO check found no
missing active TODOs. **Recount (release `1756a56d2ed`, 17:30 KST):** 229 open
(10 P1, 69 P2, 150 P3); 9 bugs filed on 2026-12-15 have no active TODO yet.
Bug rows live under `doc/08_tracking/bug/db/` and TODOs
live in `doc/08_tracking/todo/todo_db.sdn`. Run the shard counter and
`scripts/check/check-open-bug-todos.shs` to refresh those figures on resume.

## Where to resume

1. Check the [AOT CI run](https://github.com/ormastes/simple/actions/runs/49430323030).
   At handover it was building the self-hosted Stage 3 compiler. It tests commit
   `06a2614dee0`, so check intervening changes before attributing results to
   a later revision. Download bootstrap failure logs if it fails before the
   tests. On success retain the compiler-memory artifact with the separate
   Stage 2 capped activation and Stage 3 native text-search RSS results.
   **Outcome (synced 13:58 KST):** the run failed at 03:44 UTC in the step
   "Build self-hosted stage3 compiler". Stage 2 built cleanly (1,779
   modules compiled, 0 failed, peak RSS 8,039,150 KiB). The Stage 2
   verification then recorded no required PASS rows for `compiler_cli_build`,
   `test_runner_build`, `compiler_bootstrap_tests`,
   `interpreter_interpreter_tests`, or `loader_interpreter_tests`, on one
   worker in small-host mode, so Stage 3 was never built. The failure logs
   are in the [run artifact](https://github.com/ormastes/simple/actions/runs/49430323030).
   No compiler-memory artifact was produced. Cause: the single-worker
   `compiler_cli_build` step hit its 7,200 s timeout, and fail-fast skipped
   the remaining steps. The workflow cached only cargo outputs, so a rerun
   started cold. [PR #17471](https://github.com/ormastes/simple/pull/17471)
   (merged) saves the Stage 2 native and compiler-tools caches even on
   failure or timeout. Run 49460935775 on that branch fills the cache; rerun
   the same commit to resume from it.
2. Prioritize the shared blockers and P1 bugs. TODO 1216 needs Stage 2 library
   activation evidence. TODO 1255 tracks the trace-event path needed for bug
   closure. TODOs 1472 and 1473 reconcile historical test records. Keep the
   interpreter spec, native spec, and reconstructed RSS workload results
   distinct. Historical records remain in the database.
3. Divide independent P1 fixes between isolated worktrees. Reproduce each
   bug, capture a failing regression before the fix and a passing result
   afterward, then record the matching evidence and update the TODO. Follow
   the closure criteria in `doc/04_architecture/tracking_database.md`.
   Merge reviewed PRs into `release/1.0.0`. Verify the merged database seals
   because concurrent PRs can leave multiple seals for one shard.
4. The local checkout has no deployed self-hosted compiler. Root disk had
   about 100 MiB free at handover; after a 13:00 KST cleanup it had about 240 GiB free, and a local Phase 2 climb from RC 76 was running (see the RC verification handover). The verified Linux x86_64 RC 76 package is qualified
   for Phase 1 only. Use a qualifying CI artifact or a host with enough space
   for bootstrap when reproducing Stage 2 or Stage 3 bugs.

The recent integration work wired the [memory checks](https://github.com/ormastes/simple/pull/17436),
corrected the [bootstrap paths](https://github.com/ormastes/simple/pull/17437),
and fixed the [timeouts and snapshot inputs](https://github.com/ormastes/simple/pull/17439).
The [TODO database seal repair](https://github.com/ormastes/simple/pull/17443)
passed the merged-tree seal verification. The
[Windows LLVM precedence fixture](https://github.com/ormastes/simple/pull/17441)
passed four simulated cases and still needs verification on Windows.

## Time estimate

The current CI run has a four-hour job limit. A fresh attempt also depends on
runner queue time. Once appropriate runners are available, budget **1–2 working
days** to collect the first usable native results or diagnose the next
bootstrap failure. For planning, allow **1–3 weeks for the 10 P1 bugs** with
three parallel lanes, then re-estimate using actual throughput. The full
229-item backlog has no reliable completion date. At an illustrative rate of
5–15 verified closures per week across the team, it would take **16–47 weeks**.
That scenario assumes stable runners, an unchanged backlog, and the same
closure rate as the mix of bugs changes.
