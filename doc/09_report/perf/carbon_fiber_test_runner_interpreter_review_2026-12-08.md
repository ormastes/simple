# Formal Carbon Review: Shared Process-Fiber Pool & Fiber-Launchable Interpreter Test Runner (2026-12-08)

**Date:** 2026-12-08
**Branch:** `work/carbon-fiber-test-runner-20261208` (rebased onto `origin/release/1.0.0` at `c95eef91d7e3`)
**Reviewed Scope:** Plane 5 — `src/lib/common/task_runner/process_fiber_pool_v1.spl`, `src/app/test_runner_new/interp_fiber_runner_v1.spl`, `test/03_system/app/test_runner/carbon_fiber_test_runner_interpreter_spec.spl`, `doc/06_spec/03_system/app/test_runner/carbon_fiber_test_runner_interpreter_spec.md`, `config/build/carbon_lib_packs.sdn`.
**Verdict:** **`PASS`**

---

## 1. 16-Pack Carbon DAG & Semver/ABI Check

- **Pack Affected:** `simple_common` (wave `0`, `deps = none`, `roots = src/lib/common`).
- **Reason for Bump:** Adding `src/lib/common/task_runner/process_fiber_pool_v1.spl` introduces additive `pub` symbols (`ProcessFiberSizingInputV1`, `ProcessFiberSizingResultV1`, `ProcessFiberWorkItemV1`, `ProcessFiberPoolConfigV1`, `ProcessFiberSlotAssignmentV1`, `ProcessFiberCommitRecordV1`, `ProcessFiberPoolV1`, `ProcessFiberDispatchResultV1`, `process_fiber_*`) to `simple_common`.
- **Version Update in `config/build/carbon_lib_packs.sdn`:**
  - `simple_common`: `1.11.0` (`abi_minor: 11`) -> **`1.12.0`** (`abi_minor: 12`), `abi_major` unchanged (`1`).
- **Verification Output (`scripts/build/build-carbon-libs.shs --root . --check-versions`):**
  - `schema: simple-carbon-lib-pack-plan-v1`
  - `version_bump_required: 0`
  - `simple_common, common, library, 1.12.0, 1, 12` (`1745` files)
  - `PASS — 16 pack(s) verified (rebuild=16 relink_only=0, 0 cycles, versions valid)` (`exit 0`).

---

## 2. Slim-Core Closure Check

- `src/lib/common/task_runner/process_fiber_pool_v1.spl` imports ONLY:
  - `std.common.task_runner.fiber_scheduler`
  - `std.common.task_runner.memory_admission`
- Across all `src/**/*.spl`, the ONLY importer of `process_fiber_pool_v1` is `src/app/test_runner_new/interp_fiber_runner_v1.spl` (leaf adapter), and `interp_fiber_runner_v1` has zero callers in `src/app/cli/main.spl` or `src/compiler/15.blocks/blocks/default_composition.spl`.
- **Closure Delta:** `+0` files on `cli/main.spl` (`<= 1669`) and `+0` files on `default_composition.spl` (`<= 26`).

---

## 3. Shared BuildRunner / TestRunner Deduplication Audit

- **Single Shared Infrastructure (`src/lib/common/task_runner/process_fiber_pool_v1.spl`):**
  - Composes `CarbonProcessPoolV1` (`fiber_scheduler.spl`) and `task_memory_charge_v1` / `task_memory_add_v1` / `task_memory_fits_v1` (`memory_admission.spl`) directly rather than duplicating LPT ordering, slot state machines, or reservation arithmetic.
  - Exposes one unified `ProcessFiberPoolV1` + `process_fiber_resolve_count_v1` API parameterized by `role` (`"compiler"` | `"test"`) and `tier` (`"unit_pure"` | `"integration"` | `"isolated_process"` | `"compiler_default"`), usable by both `src/app/buildrunner` and `src/app/test_runner_new`.
- **Plane 1–4 Disjointness:**
  - `src/app/buildrunner/async_build_compiler_linker_v1.spl` and `src/app/buildrunner/compiler_fiber_launcher_v1.spl` are untouched; `src/lib/common/task_runner/fiber_scheduler.spl` is untouched.

---

## 4. `parallel-ownership` & Transient-Scope Safety Audit

1. **Parent-Authoritative Ownership:** `ProcessFiberPoolV1` is owned exclusively by the parent coordinator. Workers receive immutable work descriptors and return sealed `InterpFiberOutcomeV1` values with SHA-256 `payload_digest`.
2. **Idempotent Manifest-Order Commit:** `process_fiber_pool_commit_item_v1` ignores duplicate commits and `process_fiber_pool_ordered_commits_v1` / `interp_fiber_runner_execute_v1` emit final results in deterministic manifest `item_index` order (`0..N-1`), verified with reverse-order commits (`1 -> 0 -> 2` -> ordered `0, 1, 2`).
3. **Crash Quarantine & Preservation:** On pooled process slot crash, already-committed fibers remain `pooled` (`commit_mode = pooled`), while uncommitted fibers in that batch are quarantined (`total_quarantined: 3`, `total_sequential_retries: 3`) into `dedicated_quarantine` `1 x 1` sequential retries (`attempt = 2`).
4. **Transient-Scope & Env/Runtime Guard Safety:**
   - Zero module-level mutable `var` / lazy global arrays in `process_fiber_pool_v1.spl` or `interp_fiber_runner_v1.spl`.
   - Zero direct `rt_*` calls or imports in either module.
   - `scripts/audit/direct-env-runtime-guard.shs --working`: `STATUS: PASS direct-env-runtime-guard` (`exit 0`).
   - `scripts/audit/direct-env-runtime-guard.shs --staged`: verified prior to commit (`PASS`).
   - `doc/06_spec` `*_spec.spl` file count: `0`.

---

## 5. Fiber-Count Sensitivity Matrix

| Scenario | Tier / Role | Sizing Mode | Inputs (`C_proc`, `r_io`, `RAM_proc`, `reserve`, `peak`) | Resolved Fibers/Proc | Clamp Reason | Crash Blast Radius (`K=4`) |
|---|---|---|---|---:|---|---:|
| Unit Pure Default | `unit_pure` (`test`) | `default` | tier default | **`4`** | `none` | `<= 4` fibers |
| Integration Default | `integration` (`test`) | `default` | tier default | **`2`** | `none` | `<= 2` fibers |
| Isolated Process Default | `isolated_process` (`test`) | `default` | tier default | **`1`** | `isolated_process_tier` | `1` fiber |
| Compiler Default | `compiler_default` (`compiler`) | `default` | tier default | **`2`** | `none` | `<= 2` fibers |
| Explicit Override (Unit) | `unit_pure` (`test`) | `explicit` | `explicit_fibers=6` | **`6`** | `none` | `<= 6` fibers |
| Explicit Override (Isolated) | `isolated_process` (`test`) | `explicit` | `explicit_fibers=8` | **`1`** | `isolated_process_tier` | `1` fiber |
| Auto (IO-Scaled) | `unit_pure` (`test`) | `auto` | `C=4, r_io=50%, RAM=2GiB, res=256MiB, peak=256MiB` | **`6`** | `io_scaled` | `<= 6` fibers |
| Auto (CPU 2x Capped) | `unit_pure` (`test`) | `auto` | `C=2, r_io=200%, RAM=4GiB, res=256MiB, peak=128MiB` | **`4`** | `cpu_2x_cap` | `<= 4` fibers |
| Auto (RAM-Bound) | `integration` (`test`) | `auto` | `C=4, r_io=100%, RAM=1GiB, res=256MiB, peak=256MiB` | **`3`** | `mem_bound` | `<= 3` fibers |

- **Trade-off (`K x M` vs `1 x N`):** With $N_{\text{total}} = 16$ specs, a monolithic `1 x 16` process risks up to `16` in-flight specs on one native crash, whereas `4 x 4` (`unit_pure`) bounds the blast radius to `<= 4` uncommitted fibers, preserves committed siblings, quarantines only the un-committed tail to `1 x 1` sequential retries, and cuts process-startup cost by `4x`.

---

## 6. Native Probe Evidence (`simple-stage2-native.exe native-build`)

- Built & executed temporary standalone probe exercising `process_fiber_pool_v1` and `interp_fiber_runner_v1` end-to-end:
  - All `24` assertions passed (`PROBE_PASS: all assertions green`, exit `0`).
  - Verified `unit_pure=4`, `integration=2`, `isolated_process=1`, `compiler=2`, explicit `6` / clamped `1`, auto `6 (io_scaled)` & `3 (mem_bound)`, out-of-order commit sorting, crash quarantine (`total_quarantined: 3`, `total_sequential_retries: 3`, `unit_a` preserved `pooled`, `unit_b`/`c`/`d` recovered via `dedicated_quarantine`), and `simple-interp-fiber-runner-v1` / `simple-process-fiber-pool-v1` SDN receipts.
- Temporary probe source and binary in scratch were removed from the worktree prior to commit.

---

## 7. Review Verdict

**`STATUS: PASS`** — Ready for commit, push (`work/carbon-fiber-test-runner-20261208`), and PR merge into `release/1.0.0`.
