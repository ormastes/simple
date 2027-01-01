# A file worker's measured peak is four times its estimate, and the second worker stays idle

- **Id:** file_worker_peak_far_above_estimate_second_worker_idle_2026-12-30
- **Severity:** P2
- **Status:** closed
- **Kind:** performance (self-hosted native-build, `src/app/cli/native_build_main.spl`)

## Measured

`simple_build_runner` for linux-x86_64, rc.84 compiler, 16 GB hosted runner, `build_threads=2`
(run 51746282896, job 160076637228, 2 h 36):

| Log value | Value |
|---|---|
| workers asked for | 2 |
| `peak_live_workers` | 1/2 |
| units done by owner 0 | 64, all of them |
| static estimate per worker | 3,250,585 kB |
| measured worker peak commit | 13,726,639 kB (`source=per-pid`) |
| budget for all workers | 11,038,668 kB |
| largest RSS printed in the log | 4174 MiB |

## Effect

The pool prices a worker at the larger of the estimate and the measured peak. 13.7 GB is above the
11.0 GB budget, so after the measurement a second worker cannot be admitted, and the build runs on one.

## Not known

- Why the commit peak is more than three times the largest RSS in the log. The two may not measure the same processes.
- Why no second worker started before the peak was measured.
- Whether current compilers behave the same. The pool rules changed after rc.84.

`platform-wide-tools-rc.yml` deletes the `*.peak_kib` records from its cache, so every run starts without a known peak.

## Next step

Read the reason that `shard_pool_admission_note.spl` now prints, in a tools run with a current compiler.
Then compare commit and RSS of one worker. Do not raise the worker count before that.

## 2026-12-31: Verified & Closed on Admitted Stage-2 LLVM (`dd0885fbdaac...`)

Fix commit `eb3f2707df586420f58a238ded5e6d93e263ea35` (2-sample held subtree peak, lazy cgroup upper-bound clamp, lockstep slot compaction, and Linux `/proc` BFS PID deduplication) is present in admitted Stage-2 (`source_sha=e333b0b5d4abb0e20fa0c701be69fd46b502a584`, `sha256=dd0885fbdaac8929d54461ffecd251de727bc3744d68e81b4edc5e4f0543880f`).

Live multi-file `native-build --backend llvm --threads 2` (9-module probe, isolated fresh `XDG_CACHE_HOME`):
- **11.0 GiB explicit budget (`SIMPLE_SHARD_TREE_MEMORY_BUDGET_KIB=11534336`):** worker budget `10646060 kB`, owner `0/2` completed 4 units, owner `1/2` completed 5 units, `measured worker peak commit=888276 kB` (`source=per-pid`), `peak_live_workers=2/2`, build-tree peak `1534012 kB`, `receipts=18 overlap_proven=true`, `EXIT=0`.
- **6 GiB default fresh-cache budget:** worker budget `5795816 kB`, `shard_pool_admission_note` logged `1 of 2 workers admitted: no worker has finished yet...`, round-1 peak promotion admitted child `1/2` at `1048576 kB`, `measured worker peak commit=495640 kB` (`source=per-pid`), `peak_live_workers=2/2`, build-tree peak `986748 kB`, `receipts=18 overlap_proven=true`, `EXIT=0`.

Verified by `test/01_unit/app/cli/shard_worker_held_subtree_peak_spec.spl` (11/11 PASS), `test/01_unit/app/cli/shard_pool_admission_note_spec.spl` (14/14 PASS), and `test/01_unit/app/cli/shard_worker_second_worker_admission_prevention_spec.spl` (6/6 PASS). Full evidence: `doc/08_tracking/evidence/wI_lane2_file_worker_stage2_hir_2026-12-31.md`.
