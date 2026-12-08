# Agent Tasks: Carbon Fiber-Launchable Compiler + CPU/IO/Wait Profiler & Fibers-Per-Process Sizer

**Date:** 2026-12-08  
**Branch:** `work/carbon-fiber-compiler-20261208` (`release/1.0.0`)  
**Plan:** [carbon_fiber_launchable_compiler_plan_2026-12-08.md](../compiler/perf/carbon_fiber_launchable_compiler_plan_2026-12-08.md)  
**Carbon Packs:** [carbon_lib_packs.sdn](../../../config/build/carbon_lib_packs.sdn)

---

## 1. Coordination, Ownership & Sidecar Policy

- **Merge Owner & Final Reviewer:** Plane 4 Coordinator on `work/carbon-fiber-compiler-20261208` -> `release/1.0.0`.
- **Lower-Model Sidecar Policy:** `N/A` — compiler concurrency sizing, `parallel-ownership` commit semantics, Carbon 16-pack boundary verification, and BuildRunner implementation require full high-capability verification.
- **Worktree Isolation:** Executed strictly inside `C:\dev\wt-bp\carbon-fiber-compiler` (zero edits to `C:\dev\simple` or Planes 1–3 worktrees).
- **Stop Guard:** Max `6` verify/fix cycles; each retry changes code or produces new evidence.

---

## 2. Work Breakdown (`FC-W1` – `FC-W5`)

| Task ID | Phase | Exclusive Files / Directories | Sidecar | Exit Criteria |
|---|---|---|---|---|
| `FC-W1` | Research & Audit | `doc/01_research/local/carbon_fiber_launchable_compiler_2026-12-08.md` | `N/A` | All 6 process-global blockers verified in source; observed Windows `phase3-a` Hello & 1,685-module `P3a` telemetry + `Stage 4b` gap documented; sizing model & 3 modes (`default=2`, `explicit N`, `auto`) specified. |
| `FC-W2` | Plan, Arch & Detail Design | `doc/03_plan/compiler/perf/carbon_fiber_launchable_compiler_plan_2026-12-08.md`, `doc/03_plan/agent_tasks/carbon_fiber_launchable_compiler.md`, `doc/04_architecture/carbon_fiber_launchable_compiler.md`, `doc/05_design/carbon_fiber_launchable_compiler.md` | `N/A` | MDSOC boundaries, `CompilerFiberContextV1`, fiber-scoped transient arena contract, `CompilerFiberProfileV1`, `FiberSizerInputV1`, `FiberSizerRecommendationV1`, `compute_optimal_fibers_per_process_v1`, `resolve_fibers_per_process_v1`, `CompilerFiberLauncherV1`, and SDN schema finalized. |
| `FC-W3` | Pure-Simple Implementation | `src/app/buildrunner/compiler_fiber_launcher_v1.spl` | `N/A` | Built cleanly on `std.common.task_runner.fiber_scheduler` (`FiberSchedV1`, `ByteTokenPipelineV1`, `CarbonPoolConfigV1`); implements `default=2`, `explicit N`, and `auto` modes; `unit_subprocess_spawns == 0`; deterministic parent-authoritative commit; SDN receipt; `0` `rt_*` calls; `0` lazy global arrays. |
| `FC-W4` | SPipe Spec, Manual & Native Probe | `test/03_system/compiler/build_perf/carbon_fiber_launchable_compiler_spec.spl`, `doc/06_spec/03_system/compiler/build_perf/carbon_fiber_launchable_compiler_spec.md` | `N/A` | Covers `REQ-FC-001`..`REQ-FC-006` with built-in matchers only, real assertions, and compiled native probe passing all 3 modes + multi-fiber dispatch + SDN receipt. |
| `FC-W5` | Formal Carbon Review & Merge | `doc/09_report/perf/carbon_fiber_launchable_compiler_review_2026-12-08.md` | `N/A` | `build-carbon-libs.shs --check-versions` (`16/16`, `0` cycles), `direct-env-runtime-guard.shs` (`PASS`), `0` `_spec.spl` in `doc/06_spec/`, PR reviewed and merged onto `release/1.0.0`. |

---

## 3. Carbon 16-Pack Boundary & Slim-Core Closure Impact

| Boundary Check | Expected Result | Rationale |
|---|---|---|
| `config/build/carbon_lib_packs.sdn` | **Unchanged (`0` edits)** | New module lives in `src/app/buildrunner/`, outside all 16 library packs (`simple_*`, `compiler_*`). |
| Pack DAG / Cycles | **`0` new cycles** | `app.buildrunner` imports downward from `std.common.*` and `app.io.*` only. |
| Semver / ABI | **`0` unintended bumps** | No `pub` symbols added to any `src/lib/*` or `src/compiler/*` pack. |
| Slim-Core Closure | **`0` closure growth** | Neither `src/app/cli/main.spl` nor `default_composition.spl` imports `compiler_fiber_launcher_v1.spl` in this lane. |