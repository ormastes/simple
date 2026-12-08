# Agent Tasks: Carbon Fully Async BuildRunner + Compiler + Linker Pipeline

**Date:** 2026-12-08
**Base Branch:** `release/1.0.0`
**Plan:** [carbon_fully_async_build_compiler_linker_plan_2026-12-08.md](../compiler/perf/carbon_fully_async_build_compiler_linker_plan_2026-12-08.md)

---

## 1. Governance, Sidecar Policy & Stop Guard

- **Merge Owner:** Plane 3 isolated owner (`work/carbon-async-pipeline-20261208`), landing via reviewed PR into `release/1.0.0`.
- **Final Reviewer:** High-capability review inspecting `gh pr diff`, Carbon 16-pack DAG/semver check, env-runtime guard, and SPipe / native probe evidence.
- **Sidecar Policy:** `N/A` across all lanes (`CA-W1`..`CA-W5`) — architecture, compiler/linker ownership contracts, and SPipe verification require full-capability execution without lower-model delegation.
- **Stop Guard:** Max 6 verify/fix cycles; each retry changes code or adds new evidence; convergence = stop.

---

## 2. Disjoint Execution Lanes (`CA-W1` – `CA-W5`)

| Lane ID | Scope | Owned Deliverables | Sidecar | Exit Gate |
|---|---|---|---|---|
| `CA-W1` | Seam Audit & Research | `doc/01_research/local/carbon_fully_async_build_compiler_linker_2026-12-08.md` | `N/A` | Every sync seam across BuildRunner, SCV, 199 AST globals, HIR/MIR, codegen `.o` reads, PE/COFF & ELF linker, and `native_file_worker_v1`/`parse-shard` subprocess splits documented |
| `CA-W2` | Carbon Plan, Tasks & Review | `doc/03_plan/compiler/perf/carbon_fully_async_build_compiler_linker_plan_2026-12-08.md`, `doc/03_plan/agent_tasks/carbon_fully_async_build_compiler_linker.md`, `doc/09_report/perf/carbon_fully_async_build_compiler_linker_review_2026-12-08.md` | `N/A` | 16-pack DAG `0` cycles, `0` unintended bumps, slim-core neutrality, single-fiber `source -> .o` (`unit_subprocess_spawns == 0`) & `fibers_per_process` (`default=2` / `explicit` / `auto`) verified |
| `CA-W3` | Architecture & Detail Design | `doc/04_architecture/carbon_fully_async_build_compiler_linker.md`, `doc/05_design/carbon_fully_async_build_compiler_linker.md` | `N/A` | MDSOC boundaries, `parallel-ownership` deterministic commit, bounded byte-token backpressure, per-task `ParseContext`, PE/COFF & ELF streaming link, SDN receipt schema complete |
| `CA-W4` | Pure-Simple Async Orchestrator | `src/app/buildrunner/async_build_compiler_linker_v1.spl` | `N/A` | Compiles via `simple-stage2-native.exe native-build`, passes probe, `unit_subprocess_spawns == 0`, `fibers_per_process` (`default=2`, `N>=1`, `auto`), zero direct `rt_env_get`/`rt_process_run`, zero module-global lazy array caches |
| `CA-W5` | SPipe System Spec & Manual | `test/03_system/compiler/build_perf/carbon_async_build_compiler_linker_spec.spl`, `doc/06_spec/03_system/compiler/build_perf/carbon_async_build_compiler_linker_spec.md` | `N/A` | Covers `REQ-CA-001`..`REQ-CA-007`, built-in matchers only, `0` stubs/`pass_todo`, `0` `*_spec.spl` under `doc/06_spec/` |

---

## 3. Mandatory Exit Gates

1. `sh scripts/build/build-carbon-libs.shs --check-versions` (`16/16`, `0` cycles).
2. `sh scripts/audit/direct-env-runtime-guard.shs --working` and `--staged` (`PASS`).
3. `find doc/06_spec -name '*_spec.spl' | wc -l` prints `0`.
4. Native probe built with `simple-stage2-native.exe native-build` passes all end-to-end assertions (`REQ-CA-001`..`REQ-CA-007`).
5. Reviewed PR merged cleanly onto `release/1.0.0` and worktree cleaned up.