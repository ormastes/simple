# Carbon Plan: Shared Multi-Fiber Process Pool & Fiber-Launchable Interpreter Test Runner (2026-12-08)

**Branch Base:** `origin/release/1.0.0` (`4c18dc23bdb8`)
**Research:** [carbon_fiber_test_runner_interpreter_2026-12-08.md](../../../01_research/local/carbon_fiber_test_runner_interpreter_2026-12-08.md)
**Architecture:** [carbon_fiber_test_runner_interpreter.md](../../../04_architecture/carbon_fiber_test_runner_interpreter.md)
**Detail Design:** [carbon_fiber_test_runner_interpreter.md](../../../05_design/carbon_fiber_test_runner_interpreter.md)
**Agent Tasks:** [carbon_fiber_test_runner_interpreter.md](../../agent_tasks/carbon_fiber_test_runner_interpreter.md)

---

## 1. Objective & Carbon Placement

Deliver **shared multi-fiber-per-process pool infrastructure** in `simple_common` usable identically by **both `src/app/buildrunner` and `src/app/test_runner_new`**, plus a **fiber-launchable interpreter test runner adapter** in `src/app/test_runner_new/`, with zero code duplication, zero slim-core closure bloat, zero direct `rt_*` calls, and full `parallel-ownership` parent-authoritative commit safety.

### Disjoint Scope (Plane 5 vs Planes 1–4)
- **Owned implementation modules:**
  - `src/lib/common/task_runner/process_fiber_pool_v1.spl` (`simple_common` pack)
  - `src/app/test_runner_new/interp_fiber_runner_v1.spl` (`test_runner_new` adapter)
- **Explicitly untouched (Planes 1–4):**
  - Never create or edit `src/app/buildrunner/async_build_compiler_linker_v1.spl` or `src/app/buildrunner/compiler_fiber_launcher_v1.spl`.
  - Never modify `src/lib/common/task_runner/fiber_scheduler.spl` (`CarbonProcessPoolV1` is **composed and reused**, not duplicated).

---

## 2. Milestones (`FTR-W1` – `FTR-W5`)

| Wave | Scope | Primary Deliverables | Exit Gate |
|---|---|---|---|
| `FTR-W1` | Research & Sizing Policy | `doc/01_research/local/carbon_fiber_test_runner_interpreter_2026-12-08.md` | Exact `95.interp` + `core.interpreter` + `std.spec` global barrier table; `4`/`2`/`1` tier defaults + `auto` formula + `K x M` crash blast-radius analysis |
| `FTR-W2` | Carbon Plan, Arch & Detail Design | `doc/03_plan/...`, `doc/04_architecture/...`, `doc/05_design/...` | Shared `ProcessFiberPoolV1` contract for BuildRunner + TestRunner; `InterpFiberContextV1` / `SpecCollectorV1` / `VirtualIoCaptureV1`; SDN receipts |
| `FTR-W3` | Shared Pool Infra (`simple_common`) | `src/lib/common/task_runner/process_fiber_pool_v1.spl` | Composes `CarbonProcessPoolV1` + `memory_admission.spl`; `default` / `explicit N >= 1` / `auto`; bounded memory & byte-token admission; crash quarantine -> sequential retry; deterministic parent commit; SDN receipt; zero `rt_*`, zero lazy module-global arrays |
| `FTR-W4` | Interpreter Fiber Runner Adapter & SPipe | `src/app/test_runner_new/interp_fiber_runner_v1.spl`, `test/03_system/app/test_runner/carbon_fiber_test_runner_interpreter_spec.spl`, `doc/06_spec/03_system/app/test_runner/carbon_fiber_test_runner_interpreter_spec.md` | Tier classification (`unit_pure`/`integration`/`isolated_process`), multi-fiber packing, isolated `SpecCollectorV1`, crash-quarantine retry, `REQ-FTR-001`..`007` SPipe spec + manual |
| `FTR-W5` | Probe, Carbon Review & PR Merge | `doc/09_report/perf/carbon_fiber_test_runner_interpreter_review_2026-12-08.md`, `config/build/carbon_lib_packs.sdn` (bump if `--check-versions` requires) | Native probe PASS; `build-carbon-libs.shs --check-versions` (`16/16`, `0` cycles); `direct-env-runtime-guard.shs` (`PASS`); `0` `*_spec.spl` in `doc/06_spec/`; PR reviewed & merged to `release/1.0.0` |

---

## 3. Carbon & Safety Gates

1. **16-Pack Version & DAG Check:** Run `sh scripts/build/build-carbon-libs.shs --check-versions` (and `--base origin/release/1.0.0` / diff audit). Because `src/lib/common/task_runner/process_fiber_pool_v1.spl` adds `pub` symbols to `simple_common`, bump `simple_common` minor semver (`1.11.0 -> 1.12.0`, `abi_minor: 11 -> 12`) in `config/build/carbon_lib_packs.sdn` and verify `16/16`, `0` cycles.
2. **Direct Env/Runtime Guard:** `sh scripts/audit/direct-env-runtime-guard.shs --working` and `--staged` must both exit `0` (`STATUS: PASS`).
3. **Slim-Core Closure Safety:** `process_fiber_pool_v1.spl` sits in `simple_common` (`deps = none`) and is imported only by `interp_fiber_runner_v1.spl` / opt-in runners; `src/app/cli/main.spl` and `default_composition.spl` closure counts do not grow.
4. **SPipe Discipline:** `0` `*_spec.spl` files under `doc/06_spec/`; built-in matchers only; real assertions with zero `pass_todo` or stubs.
5. **Parallel Ownership:** Immutable-step pool transitions, explicit record construction, bounded memory/byte-token admission, isolated `InterpFiberContextV1`, and deterministic parent-authoritative manifest-order commit.
