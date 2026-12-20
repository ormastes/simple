# Agent Tasks: Carbon Fiber Test Runner & Shared Process-Fiber Pool

**Date:** 2026-12-08
**Base Branch:** `origin/release/1.0.0` (`4c18dc23bdb8`)
**Plan:** [carbon_fiber_test_runner_interpreter_plan_2026-12-08.md](../compiler/perf/carbon_fiber_test_runner_interpreter_plan_2026-12-08.md)
**Architecture:** [carbon_fiber_test_runner_interpreter.md](../../04_architecture/carbon_fiber_test_runner_interpreter.md)
**Detail Design:** [carbon_fiber_test_runner_interpreter.md](../../05_design/carbon_fiber_test_runner_interpreter.md)

---

## 1. Coordination, Ownership & Carbon 16-Pack Impact

- **Merge Owner & Final Reviewer:** Coordinator on `release/1.0.0` (Plane 5 isolated lane `work/carbon-fiber-test-runner-20261208`).
- **Lower-Model Sidecar Policy:** `N/A` — shared `simple_common` scheduler primitives, `parallel-ownership` parent-authoritative commit invariants, and Carbon 16-pack ABI checks require full high-capability implementation and review.
- **Shared Runner Infra Ownership (`simple_common`):**
  - `src/lib/common/task_runner/process_fiber_pool_v1.spl` is owned by `simple_common` (`deps = none`, wave `0` in `config/build/carbon_lib_packs.sdn`).
  - Both `src/app/buildrunner` and `src/app/test_runner_new` consume this shared pool/sizing/admission/quarantine/commit contract rather than duplicating process-fiber sizing or dispatch logic.
- **Carbon 16-Pack Impact:**
  - `simple_common` (`1.11.0` -> `1.12.0`, `abi_minor` `11` -> `12` for additive `pub` symbols in `process_fiber_pool_v1.spl` relative to `origin/release/1.0.0`).
  - Zero new dependencies added to `simple_common` (`deps = none` preserved; `0` cycles).
  - `src/app/test_runner_new/interp_fiber_runner_v1.spl` is an app-layer leaf adapter outside the 16 library packs and outside `src/app/cli/main.spl`'s slim-core closure.
  - Strictly disjoint from Planes 1–4 (`async_build_compiler_linker_v1.spl` and `compiler_fiber_launcher_v1.spl` untouched).

---

## 2. Work Packages (`FTR-W1` – `FTR-W5`)

| Task ID | Scope | Exclusive Owned Files | Sidecar | Merge Owner | Final Reviewer | Exit Criteria |
|---|---|---|---|---|---|---|
| `FTR-W1` | Interpreter & Spec Global Barrier Audit + Sizing Model | `doc/01_research/local/carbon_fiber_test_runner_interpreter_2026-12-08.md` | `N/A` | Plane 5 Owner | Coordinator | Full `95.interp`, `core.interpreter`, and `std.spec` global inventory; `4`/`2`/`1` tier defaults + `auto` formula + `K x M` crash blast radius documented |
| `FTR-W2` | Carbon Plan, Architecture, Detail Design & Agent Breakdown | `doc/03_plan/compiler/perf/carbon_fiber_test_runner_interpreter_plan_2026-12-08.md`, `doc/03_plan/agent_tasks/carbon_fiber_test_runner_interpreter.md`, `doc/04_architecture/carbon_fiber_test_runner_interpreter.md`, `doc/05_design/carbon_fiber_test_runner_interpreter.md` | `N/A` | Plane 5 Owner | Coordinator | Shared `ProcessFiberPoolV1` API + `InterpFiberContextV1` / `SpecCollectorV1` / `VirtualIoCaptureV1` + SDN receipts specified |
| `FTR-W3` | Shared Runner Infra in `simple_common` | `src/lib/common/task_runner/process_fiber_pool_v1.spl`, `config/build/carbon_lib_packs.sdn` (if bump needed) | `N/A` | Plane 5 Owner | Coordinator | `default`/`explicit`/`auto` sizing, multi-fiber slot dispatch, bounded memory/byte-token admission, crash quarantine -> sequential retry, deterministic parent commit, SDN receipt; zero `rt_*`, zero lazy module globals |
| `FTR-W4` | TestRunner Adapter, SPipe Spec & Manual | `src/app/test_runner_new/interp_fiber_runner_v1.spl`, `test/03_system/app/test_runner/carbon_fiber_test_runner_interpreter_spec.spl`, `doc/06_spec/03_system/app/test_runner/carbon_fiber_test_runner_interpreter_spec.md` | `N/A` | Plane 5 Owner | Coordinator | Tier classification (`unit_pure`/`integration`/`isolated_process`), multi-fiber packing, isolated spec collection, crash quarantine retry, `REQ-FTR-001`..`007` passing with built-in matchers |
| `FTR-W5` | Native Probe, Formal Carbon Review & PR Merge | `doc/09_report/perf/carbon_fiber_test_runner_interpreter_review_2026-12-08.md` | `N/A` | Plane 5 Owner | Coordinator | Native probe PASS; `build-carbon-libs.shs --check-versions` (`16/16`, `0` cycles); `direct-env-runtime-guard.shs --working` & `--staged` PASS; `0` `*_spec.spl` in `doc/06_spec/`; PR merged to `release/1.0.0` |
