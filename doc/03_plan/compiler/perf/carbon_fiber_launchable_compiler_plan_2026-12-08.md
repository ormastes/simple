# Plan: Carbon Fiber-Launchable Compiler + CPU/IO/Wait Profiler & Fibers-Per-Process Sizer

**Date:** 2026-12-08  
**Branch:** `work/carbon-fiber-compiler-20261208` (`release/1.0.0`)  
**Research:** [carbon_fiber_launchable_compiler_2026-12-08.md](../../../01_research/local/carbon_fiber_launchable_compiler_2026-12-08.md)  
**Agent Tasks:** [carbon_fiber_launchable_compiler.md](../../agent_tasks/carbon_fiber_launchable_compiler.md)

---

## 1. Objective

Eliminate unnecessary per-file subprocess spawning in BuildRunner by introducing a **Carbon Fiber-Launchable Compiler** layer (`src/app/buildrunner/compiler_fiber_launcher_v1.spl`) built directly over `std.common.task_runner.fiber_scheduler` (`FiberSchedV1`, `ByteTokenPipelineV1`, `CarbonProcessPoolV1`), paired with:

1. **CPU / File-I/O / Wait / Arena Profiler** (`CompilerFiberProfileV1`) aggregating per-fiber and per-stage microsecond timings and peak arena residency into deterministic SDN receipts.
2. **Mathematical Fibers-Per-Process Sizer** (`compute_optimal_fibers_per_process_v1`) supporting three user-selectable resolution modes:
   - **`default` (omitted):** **`2`** (`DEFAULT_COMPILER_FIBERS_PER_PROCESS_V1 = 2`, conservative safe default until per-fiber arena shrinking lands),
   - **`explicit` (`--fibers-per-process=<N>` / `SIMPLE_COMPILER_FIBERS=<N>`):** positive integer `N >= 1` (fail-closed on `<= 0` or non-numeric; optional RAM clamp with explicit `ram_clamped` reporting),
   - **`auto` (`--fibers-per-process=auto` / `SIMPLE_COMPILER_FIBERS=auto`):** full `compute_optimal_fibers_per_process_v1(...)` formula over `cores`, `avail_ram_bytes`, `per_fiber_peak_bytes`, and `cpu_us`/`io_us`/`wait_us`.
3. **1-Process Multi-Fiber Dispatch (`CompilerFiberLauncherV1`):** Schedules `1 source file -> .o` inside cooperative/bounded fibers within 1 process (`unit_subprocess_spawns == 0`) with deterministic parent-authoritative commit (`parallel-ownership`).

---

## 2. Phased Roadmap

| Phase | Scope | Key Deliverables | Exit Criteria |
|---|---|---|---|
| **FC-W1: Audit & Research** | Process-global blockers, CPU/IO/Wait baseline, sizing math | `doc/01_research/local/carbon_fiber_launchable_compiler_2026-12-08.md` | All 6 blockers verified in source (`199` AST pools, `ParseContext`, `ParseEnvState`, `rt_transient_array_scope`, `_aop_match_driver_state_v1`, `native_file_worker_v1`). |
| **FC-W2: Architecture & Detail Design** | MDSOC boundaries, `CompilerFiberContextV1`, structs, sizer clamping, SDN receipt | `doc/04_architecture/carbon_fiber_launchable_compiler.md`, `doc/05_design/carbon_fiber_launchable_compiler.md` | All 3 modes (`default=2`, `explicit N`, `auto`), sizer formula, and parent-authoritative commit invariants specified. |
| **FC-W3: Pure-Simple Implementation** | `CompilerFiberLauncherV1` + profiler + sizer over `fiber_scheduler.spl` | `src/app/buildrunner/compiler_fiber_launcher_v1.spl` | Zero duplication of `compiler_service_adapter.spl`, zero direct `rt_*` calls, zero lazy global arrays, zero Carbon pack edits. |
| **FC-W4: SPipe Spec, Manual & Native Probe** | Executable BDD spec (`REQ-FC-001..006`), manual, compiled probe | `test/03_system/compiler/build_perf/carbon_fiber_launchable_compiler_spec.spl`, `doc/06_spec/.../carbon_fiber_launchable_compiler_spec.md` | Native probe exercises `default=2`, `explicit N`, `auto` (CPU/IO/RAM regimes), `unit_subprocess_spawns == 0`, CPU/IO/Wait profiling, SDN receipts. |
| **FC-W5: Carbon Review & Merge** | 16-pack DAG/ABI check, slim-core check, `parallel-ownership` audit, PR merge | `doc/09_report/perf/carbon_fiber_launchable_compiler_review_2026-12-08.md` | `build-carbon-libs.shs --check-versions` (`16/16`), `direct-env-runtime-guard.shs` (`PASS`), `0` `_spec.spl` in `doc/06_spec/`, PR merged to `release/1.0.0`. |

---

## 3. Carbon 16-Pack Boundary & Slim-Core Closure Impact

- **Target Pack Placement:** `src/app/buildrunner/compiler_fiber_launcher_v1.spl` lives in the **BuildRunner application layer** (`app.buildrunner`), outside all 16 library packs in `config/build/carbon_lib_packs.sdn`.
- **Pack Edits:** **0** (`config/build/carbon_lib_packs.sdn` untouched; `0` new cycles; `0` semver/ABI bumps required).
- **Slim-Core Closure Impact:** `src/app/cli/main.spl` and `default_composition.spl` are untouched (`0` new imports; `DEFAULT_COMPOSITION_CLOSURE_CEILING = 26`, `CLI_MAIN_CLOSURE_CEILING` delta `= 0`).
- **Compiler-Side Future Follow-Up (Out of Scope for This PR):** Migrating the 199 frontend AST pools and `ParseEnvState` / `rt_transient_array_scope` / `_aop_match_driver_state_v1` into thread-local or explicit `CompilerFiberContextV1` pointers belongs to follow-up compiler-pack lanes (`compiler_front`, `compiler_driver`) once Stage 3/4 runtime ABI stabilizes.

---

## 4. Verification Plan

1. **Compiled Native Probe (`simple-stage2-native.exe native-build`):** Exercise `resolve_fibers_per_process_v1` across `default` (`2`), `explicit` (`N=4`, invalid `0`/`-1`/`abc`, RAM-clamped `explicit`), and `auto` (CPU-bound, I/O-bound, RAM-constrained), plus `CompilerFiberLauncherV1` multi-fiber execution (`unit_subprocess_spawns == 0`), CPU/IO/Wait aggregation, deterministic parent-authoritative commit, and SDN receipt emission.
2. **Carbon & Guard Gates:**
   - `sh scripts/build/build-carbon-libs.shs --check-versions` (`16/16` packs, `0` cycles)
   - `sh scripts/audit/direct-env-runtime-guard.shs --working` & `--staged` (`STATUS: PASS`)
   - `find doc/06_spec -name '*_spec.spl' | wc -l` (`0`)