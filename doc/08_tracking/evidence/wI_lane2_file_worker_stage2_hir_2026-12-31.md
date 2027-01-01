# Wave I Lane 2 Verification & Closure Evidence (2026-12-31)

- **Branch:** `work/rel100-wI-lane2-file-worker-and-stage2-hir`
- **Base commit (`origin/release/1.0.0`):** `98d58ae913a95a91eb0d764d69bbc7bd17446394`
- **Host:** `linux-x86_64` (32 CPUs, 188 GiB RAM, sequential runs)
- **Admitted Stage-2 LLVM Binary (`$S2`):**
  - Path: `/home/yoon/dev/wt-rel100-wA-lane1/build/stage2_wGH_out/stage2/x86_64-unknown-linux-gnu/simple`
  - Binary SHA-256: `dd0885fbdaac8929d54461ffecd251de727bc3744d68e81b4edc5e4f0543880f`
  - Source SHA: `e333b0b5d4abb0e20fa0c701be69fd46b502a584` (contains fix commit `eb3f2707df586420f58a238ded5e6d93e263ea35`, verified via `git merge-base --is-ancestor`)
- **Interpreter Spec Runner (`SEED`):**
  - Path: `/home/yoon/dev/simple/bin/simple` (child `/home/yoon/dev/simple/bin/local/simple`)
  - Binary SHA-256: `c41163d8f6864c2dcfb255ee008e59f89ed7e51c43a4c7ac208922883bf521a9`
  - Environment: `SIMPLE_LIB=src`

## Summary of Targets

| Target | Bug ID | Severity | Before | After | Verdict Summary |
|---|---|---|---|---|---|
| A (Primary) | `file_worker_peak_far_above_estimate_second_worker_idle_2026-12-30` | P2 | `open` | `closed` | Verified live on admitted Stage-2 `$S2` (`dd0885fbdaac...`) under both explicit 11.0 GiB budget and fresh-cache 6 GiB default budget: `peak_live_workers=2/2`, `overlap_proven=true`, realistic `source=per-pid` peak (`888276 kB` / `495640 kB`), build-tree peak `1534012 kB` / `986748 kB`. Unit specs 11/11 + 14/14 + new prevention spec 6/6 PASS (`allowed_common_global`). |
| B.1 (Secondary) | `stage2_run_large_program_segv_in_hir_2026-12-23` | P2 | `open` | `open` | Live `$S2 run src/app/check/main.spl <hi.spl>` lowered 188/454 modules in 300s (`5:00.21` wall, peak RSS `4542200 kB`, 0 signals, `rc=124`). Kept `open` honestly: full 454-module run exceeds 300s bound and active blocker `blk_stage2_run_segv` still requires root-cause identification of the original `12300caf` (`linux_aarch64`) SIGSEGV. |
| B.2 (Secondary) | `stage2_run_unbound_rt_exit_and_thread_spawn_isolated_2026-12-23` | P3 | `open` | `open` | Live `$S2 run` confirmed `rt_exit(0)` executes cleanly (`RC=0`, 0 unbound extern errors); `interpreter_run_abi_tcp_thread_spec.spl` 9/9 PASS confirms fail-closed `rt_thread_spawn_isolated`. Kept `open` honestly on `blk_c11_hir_interp_thread_isolation`. |

---

## Target A: `file_worker_peak_far_above_estimate_second_worker_idle_2026-12-30` (P2, CLOSED)

### 1. Ancestry Verification
- `git merge-base --is-ancestor eb3f2707df586420f58a238ded5e6d93e263ea35 e333b0b5d4abb0e20fa0c701be69fd46b502a584` -> `0` (`eb3f2707df` IS in `$S2`).
- No additional source changes in `src/app/cli/` or `src/compiler/` were needed; Pack version check requires zero bumps.

### 2. Live Admitted Stage-2 (`$S2`) Multi-File `native-build --backend llvm --threads 2` Probes
A 9-module self-contained probe (`main.spl` + `mod_01.spl`..`mod_08.spl`, 24 functions/module) was compiled inside `build/wI_lane2_probes/src/` with isolated `XDG_CACHE_HOME` and `SIMPLE_NATIVE_BUILD_CACHE_DIR` (fresh cache, zero prior `*.peak_kib` records) and executed after linking.

#### Probe 1: Explicit 11.0 GiB Budget (`SIMPLE_SHARD_TREE_MEMORY_BUDGET_KIB=11534336`, fresh cache)
- Command:
  ```sh
  XDG_CACHE_HOME="$PWD/build/wI_lane2_probes/cache/xdg" \
  SIMPLE_NATIVE_BUILD_CACHE_DIR="$PWD/build/wI_lane2_probes/cache/nb" \
  SIMPLE_SHARD_TREE_MEMORY_BUDGET_KIB=11534336 \
  "$S2" native-build --source build/wI_lane2_probes/src \
    --entry build/wI_lane2_probes/src/main.spl --entry-closure \
    --backend llvm --threads 2 --output build/wI_lane2_probes/out/probe_bin
  ```
- Key log output (`EXIT=0`, 36s):
  - `[file-worker] workers=2 (at most)`
  - `[file-worker] tree budget: 10646060 kB for workers beside a 888276 kB coordinator (whole-tree budget: SIMPLE_SHARD_TREE_MEMORY_BUDGET_KIB, default 6 GiB, bounded by cgroup memory.max and host RAM) grant-v1 incoming= defaulted=false`
  - `[file-worker] done owner=0/2@0 units=4 module_scoped=true`
  - `[file-worker] done owner=1/2@0 units=5 module_scoped=true`
  - `[file-worker] measured worker peak commit=888276 kB (static estimate 2097152 kB, previous run 0 kB) source=per-pid`
  - `[file-worker] completed_workers=2 failed_workers=0 failed_modules=0 unfinished=0 peak_live_workers=2/2`
  - `[file-worker] peak memory of the build tree: 1534012 kB (coordinator and workers, anonymous memory, sampled once a second)`
  - `[file-worker] receipts=18 overlap_proven=true`
  - Native binary output: `probe_total=3879312` (`RC=0`).

#### Probe 2: Default 6 GiB Budget (`SIMPLE_SHARD_TREE_MEMORY_BUDGET_KIB` unset, fresh cache)
- Command:
  ```sh
  XDG_CACHE_HOME="$PWD/build/wI_lane2_probes/cache2/xdg" \
  SIMPLE_NATIVE_BUILD_CACHE_DIR="$PWD/build/wI_lane2_probes/cache2/nb" \
  env -u SIMPLE_SHARD_TREE_MEMORY_BUDGET_KIB \
  "$S2" native-build --source build/wI_lane2_probes/src \
    --entry build/wI_lane2_probes/src/main.spl --entry-closure \
    --backend llvm --threads 2 --output build/wI_lane2_probes/out/probe_bin2
  ```
- Key log output (`EXIT=0`, 29s):
  - `[file-worker] tree budget: 5795816 kB for workers beside a 495640 kB coordinator (whole-tree budget: SIMPLE_SHARD_TREE_MEMORY_BUDGET_KIB, default 6 GiB, bounded by cgroup memory.max and host RAM) grant-v1 incoming= defaulted=true`
  - `[file-worker] grant-v1 child 0/2: 4194304 kB of 5795816 kB (price 4194304 kB, 0 live)`
  - `[file-worker] 1 of 2 workers admitted: no worker has finished yet, so its peak memory is not known (fresh cache); memory budget for workers 5795816 kB, price of one 4194304 kB`
  - (After worker 0 completes round 1 with realistic held peak, `shard_pool_round_measured_peak_kib_v1` clears the fresh-cache clamp and reprices to the 1 GiB floor):
  - `[file-worker] grant-v1 child 1/2: 1048576 kB of 5795816 kB (price 1048576 kB, 1 live)`
  - `[file-worker] done owner=1/2@0 units=4 module_scoped=true`
  - `[file-worker] done owner=0/2@0 units=5 module_scoped=true`
  - `[file-worker] measured worker peak commit=495640 kB (static estimate 2097152 kB, previous run 0 kB) source=per-pid`
  - `[file-worker] completed_workers=2 failed_workers=0 failed_modules=0 unfinished=0 peak_live_workers=2/2`
  - `[file-worker] peak memory of the build tree: 986748 kB (coordinator and workers, anonymous memory, sampled once a second)`
  - `[file-worker] receipts=18 overlap_proven=true`
  - Native binary output: `probe_total=3879312` (`RC=0`).

### 3. Interpreter Unit & Prevention Specs (`SEED` sha256 `c41163d8f686...`)
1. Reproducer spec (`test/01_unit/app/cli/shard_worker_held_subtree_peak_spec.spl`):
   - `SPEC FILE VERDICT: test/01_unit/app/cli/shard_worker_held_subtree_peak_spec.spl outcome=OK declared>=11 executed=11 passed=11 failed=0 skipped=0 blocked=0 dropped=0`
2. Admission note spec (`test/01_unit/app/cli/shard_pool_admission_note_spec.spl`):
   - `SPEC FILE VERDICT: test/01_unit/app/cli/shard_pool_admission_note_spec.spl outcome=OK declared>=14 executed=14 passed=14 failed=0 skipped=0 blocked=0 dropped=0`
3. Distinct prevention spec (`test/01_unit/app/cli/shard_worker_second_worker_admission_prevention_spec.spl`):
   - Covers 2nd-worker admission under the exact 11.0 GB (`11038668 kB`) budget after a single-sample 13.7 GB (`13726639 kB`) COW spike, negative check confirming an unheld spike refuses worker 2, sustained 2-sample cgroup clamp still admitting worker 2, fresh-cache default-budget round-1 admission, lockstep slot compaction without cross-slot leak, and BFS PID deduplication.
   - `SPEC FILE VERDICT: test/01_unit/app/cli/shard_worker_second_worker_admission_prevention_spec.spl outcome=OK declared>=6 executed=6 passed=6 failed=0 skipped=0 blocked=0 dropped=0`

---

## Target B.1: `stage2_run_large_program_segv_in_hir_2026-12-23` (P2, KEPT `open`)

- Command:
  ```sh
  /usr/bin/time -v timeout 300 env SIMPLE_LIB=src "$S2" run src/app/check/main.spl build/wI_lane2_probes/hi.spl
  ```
- Observed:
  - `CHECK_RUN_RC=124` (300s timeout; `Elapsed (wall clock) time: 5:00.21`)
  - `Signals delivered: 0` (no SIGSEGV)
  - `Maximum resident set size (kbytes): 4542200` (~4.33 GiB)
  - Lowered `188` of `454` modules (`done=188 total=454 remaining=266 succeeded=188`, last completed `compiler.hir.hir_lowering.module_surface_types` at `elapsed_ms=296938`, entering `compiler.hir.hir_lowering.module_surface_declarations`).
- Honest Status: Kept `open`. No signal occurred across 188/454 modules at 4.33 GiB RSS, but the full 454-module run exceeds the 300s bound and active blocker `blk_stage2_run_segv` still requires identifying the root cause of the original `12300caf` (`linux_aarch64`) SIGSEGV.

---

## Target B.2: `stage2_run_unbound_rt_exit_and_thread_spawn_isolated_2026-12-23` (P3, KEPT `open`)

- Live Stage-2 `rt_exit` probe (`build/wI_lane2_probes/rt_exit_probe.spl`: `extern fn rt_exit(code: i64); fn main(): print("before_rt_exit"); rt_exit(0)`):
  - `SIMPLE_LIB=src "$S2" run build/wI_lane2_probes/rt_exit_probe.spl` -> stdout `before_rt_exit`, `RT_EXIT_PROBE_RC=0`, 0 unbound extern errors.
- Fail-closed `rt_thread_spawn_isolated` contract spec:
  - `SIMPLE_LIB=src /home/yoon/dev/simple/bin/simple test test/01_unit/compiler/backend/interpreter_run_abi_tcp_thread_spec.spl --mode=interpreter`
  - `SPEC FILE VERDICT: test/01_unit/compiler/backend/interpreter_run_abi_tcp_thread_spec.spl outcome=OK declared>=9 executed=9 passed=9 failed=0 skipped=0 blocked=0 dropped=0`
- Note: `interpreter_program_args_and_exit_spec.spl` ran 9/10 PASS on seed interpreter (pre-existing unrelated failure in stuck-initializer test: `expected error:exit_main.STUCK... to equal exit:7`).
- Honest Status: Kept `open` on `blk_c11_hir_interp_thread_isolation`. `rt_exit`/`rt_cli_exit`/`exit` remain cleanly bound (`interpreter_run_abi.spl:3717`), while true OS-thread re-entry for `rt_thread_spawn_isolated` remains blocked on thread-isolating process-wide HIR interpreter globals (`interpreter_calls.spl`, `interpreter_places.spl`, `fault_detection.spl`) and `Environment`/`ObjectStore`/`RefStore`/`InterpModuleIndex` (`env.spl`).

All temporary probes in `build/wI_lane2_probes/` were deleted before committing.
