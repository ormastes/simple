# Agent Tasks – Build Performance to Beat Go and Bun (Parallel Carbon Lanes)

**Date:** 2026-12-07 (KST)  
**Base Branch:** `release/1.0.0` (`afa23c9799ae`)  
**Source Proposal:** [build_performance_to_beat_go_and_bun_2026-12-07.md](../compiler/perf/build_performance_to_beat_go_and_bun_2026-12-07.md)  
**Carbon Review & Replan:** [build_performance_to_beat_go_and_bun_carbon_review_replan_2026-12-07.md](../compiler/perf/build_performance_to_beat_go_and_bun_carbon_review_replan_2026-12-07.md)  
**Carbon Architecture v1:** [build_performance_to_beat_go_and_bun_carbon_architecture_v1.md](../../05_design/compiler/perf/build_performance_to_beat_go_and_bun_carbon_architecture_v1.md)

---

## 1. Coordination, Stop Guard & Sidecar Policy

- **Merge Owner & Final Reviewer:** Coordinator on `release/1.0.0` (high-capability model).
- **Isolation Rule:** Never commit on `C:\dev\simple` directly; every lane works in its own isolated non-sparse worktree under `C:\dev\wt-bp\<lane>` on branch `work/bp-<lane>-20261207` and lands via a reviewed PR into `release/1.0.0`.
- **Stop Guard:** Max **6** verify/fix cycles total; each retry must modify code or produce new evidence; never loop on already-passing gates.
- **Lower-Model Sidecar Policy:** `N/A` across all six lanes (`BP-W0` through `BP-W6`) — compiler driver, SCV lockless admission, Carbon pack resolution, task scheduler, and benchmark oracle lanes require full high-capability verification.

---

## 2. Disjoint Parallel Execution Lanes (`BP-W0` – `BP-W6`)

| Lane ID | Wave | Exclusive Owned Files / Directories | Sidecar | Exit Gate |
|---|---|---|---|---|
| `BP-W0` | Wave 0 | `doc/03_plan/compiler/perf/build_performance_to_beat_go_and_bun*`, `doc/05_design/compiler/perf/build_performance_to_beat_go_and_bun_carbon_architecture_v1.md`, `doc/03_plan/agent_tasks/build_performance_to_beat_go_and_bun_carbon.md` | `N/A` | `build-carbon-libs.shs --check-versions` PASS; `direct-env-runtime-guard.shs` PASS; `0` `.spl` in `doc/06_spec/` |
| `BP-W1-SCV` | Wave 1 | `src/lib/scv/**`, `src/app/compiler_entrypoint/source_authority.spl`, `src/app/cli/native_build_warm_receipt.spl`, `test/03_system/compiler/build_perf/scv_incremental_admission_spec.spl`, `doc/06_spec/03_system/compiler/build_perf/scv_incremental_admission_spec.md` | `N/A` | Exact repeat = `0` compile/link & `0` Git execs; missing-output restore; mtime/concurrent-edit/commit-only SPipe specs PASS |
| `BP-W2-PREBUILT` | Wave 2 | `src/compiler/80.driver/libver/**`, `src/compiler/10.frontend/frontend_shared_parse_cas_v1.spl`, `scripts/build/build-carbon-libs.shs`, `src/app/build/targets/{artifact_receipt,target_executor}.spl`, `src/app/io/_CliCompile/native_dependency_inputs.spl`, `test/03_system/compiler/build_perf/prebuilt_library_reuse_spec.spl`, `doc/06_spec/03_system/compiler/build_perf/prebuilt_library_reuse_spec.md` | `N/A` | Two-app reuse (`parsed=0, typed=0, lowered=0, emitted=0`); layered cache separation; API/private/macro/AOP/generic/target mutation SPipe specs PASS |
| `BP-W3-FASTPATH` | Wave 3 | `src/compiler/80.driver/driver_build/**`, `src/compiler/80.driver/cache/**`, `src/compiler/70.backend/linker/**`, `test/03_system/compiler/build_perf/direct_fast_path_and_variants_spec.spl`, `doc/06_spec/03_system/compiler/build_perf/direct_fast_path_and_variants_spec.md` | `N/A` | Auto direct-dispatch + worker parity; correlated phase spans (`<=5%` unattributed); Tarjan SCC wiring; link-recipe cache; retained `ON`/`OFF`/`AUTO` variant SPipe specs PASS |
| `BP-W0B-GO-NATIVE-PLAN` | Wave 0B | `doc/03_plan/compiler/perf/making_simple_competitive_with_go_native_builds_2026-12-07.md`, `doc/03_plan/compiler/perf/making_simple_competitive_with_go_native_builds_carbon_addendum_2026-12-07.md`, `doc/03_plan/compiler/perf/build_performance_to_beat_go_and_bun_carbon_review_replan_2026-12-07.md`, `doc/03_plan/agent_tasks/build_performance_to_beat_go_and_bun_carbon.md` | `N/A` | Go-native competitive plan + Carbon addendum + wave cross-links merged onto `release/1.0.0` |
| `BP-W4-RUNNER` | Wave 4 | `src/app/buildrunner/**`, `src/lib/common/task_runner/**`, `test/03_system/compiler/build_perf/runner_async_pipeline_spec.spl`, `doc/06_spec/03_system/compiler/build_perf/runner_async_pipeline_spec.md` | `N/A` | Orthogonal compiler service API; append-only batched journal; bounded byte-token async pipeline; runner `ON`/`OFF` + crash recovery + cancellation SPipe specs PASS |
| `BP-W4B-COMP-LINK-OPT` | Wave 4B | `src/app/build/std_archive/**`, `src/app/cli/native_build_main.spl`, `src/app/compiler_entrypoint/**`, `src/compiler/70.backend/backend/runtime_compiler.spl`, `src/compiler/70.backend/linker/**`, `test/03_system/compiler/build_perf/compiler_linker_profile_opt_spec.spl`, `doc/06_spec/03_system/compiler/build_perf/compiler_linker_profile_opt_spec.md` | `N/A` | Real `iface_digest` sidecars; early warm restore + 1-dirty inline cutoff; clean native no-Git SCV mode; 3-way packaging orthogonality + phase spans; `rt_core`/`rt_glfw` archive split; linker `latency|throughput` mode + replay manifest + cached ELF GC; SPipe + Carbon gates PASS |
| `BP-W5-BUN-WEB` | Wave 5 | `scripts/check/profile-cross-language-full-matrix.shs`, `scripts/check/lib/cross_language_hello_build.py`, `test/05_perf/build_go_bun/**`, `doc/06_spec/05_perf/build_go_bun/**` | `N/A` | Factorial matrix + 2x2x2 static/shared sweep + isolated compile-only/link-only replay + Bun (`build`, `build --compile`, `run`, web app) & Go (or explicit `unavailable`) + SPipe perf specs PASS |
| `BP-W6-CARBON-VERIFY` | Wave 6 | `doc/09_report/perf/build_performance_go_bun_results_2026-12-07.md`, `doc/08_tracking/check/cold_application_warm_library_acceptance_20261203.md` | `N/A` | Real Stage 3/4 host measurements + cold-app/warm-lib acceptance receipts + Phase 2 follow-up baseline gates + all Carbon & SPipe gates PASS |

---

## 3. Parallel Execution Order

```mermaid
flowchart LR
    W0["BP-W0: Plan & Carbon Arch"] --> W1["BP-W1-SCV"]
    W0 --> W2["BP-W2-PREBUILT"]
    W0 --> W3["BP-W3-FASTPATH"]
    W0 --> W4["BP-W4-RUNNER"]
    W1 --> W5["BP-W5-BUN-WEB"]
    W2 --> W5
    W3 --> W5
    W4 --> W5
    W5 --> W6["BP-W6-CARBON-VERIFY"]
```

- **Batch 1 (Parallel):** `BP-W1-SCV`, `BP-W2-PREBUILT`, `BP-W3-FASTPATH`, `BP-W4-RUNNER` execute concurrently in disjoint worktrees; Coordinator performs serialized Carbon review, `carbon_lib_packs.sdn` version bumps (when additive `pub` symbols exist), slim-core closure check, and PR merges into `release/1.0.0`.
- **Batch 2 (Sequential / Final):** `BP-W5-BUN-WEB` followed by `BP-W6-CARBON-VERIFY` after Batch 1 lands so measurements reflect the integrated compiler, SCV, prebuilt library, and runner stack.

---

## 4. Mandatory Gates Per Lane

1. `sh scripts/build/build-carbon-libs.shs --check-versions` (`16/16` packs, `0` cycles).
2. `sh scripts/audit/direct-env-runtime-guard.shs --working` and `--staged`.
3. Zero `.spl` files under `doc/06_spec/`.
4. Slim-core closure ratchet (`test/01_unit/compiler/driver/slim_core_closure_ratchet_spec.spl`) stays within `CLI_MAIN_CLOSURE_CEILING = 1669` and `DEFAULT_COMPOSITION_CLOSURE_CEILING = 26`.
5. All lane-owned SPipe specs under `test/` pass with real assertions (no `pass_todo`, no `expect(true).to_equal(true)`, no stubs).

## 5. Phase 2 Follow-Ups (Post-W4B / W5 / W6 Baseline)

Tracked in [making_simple_competitive_with_go_native_builds_2026-12-07.md](../compiler/perf/making_simple_competitive_with_go_native_builds_2026-12-07.md) and [making_simple_competitive_with_go_native_builds_carbon_addendum_2026-12-07.md](../compiler/perf/making_simple_competitive_with_go_native_builds_carbon_addendum_2026-12-07.md):
- Cross-app imported Simple library reuse proof after clean cold compile/link.
- Isolated single-unit compiler-only & linker-only replay parity against Go `1.27.4`.
- Continuous regression tracking on Stage 3/4 pure-Simple host binaries.
