# Agent Task Breakdown — Plan 8: Compiler & Interpreter Verification Completion (`release/1.0.0`)

**Date:** 2026-12-14 (KST)
**Target Branch:** `release/1.0.0` (synchronized `87a02954c012`)
**Sidecar Lanes:** `N/A` for compiler/borrow/runtime/Lean/TLA+ authoring and proof verification (executed directly by high-capability execution lane to avoid stale-context drift across interdependent `55.borrow`, `35.semantics`, `app/verify`, and `src/verification` modules).
**Merge Owner:** Primary Plan 8 execution session (`C:\dev\wt\plan8-verification-20261214`, `work/plan8-w<N>-*` branches).
**Final Reviewer:** Exact-head `gh pr diff` review + Carbon version/seal audit + SPipe/P3/Lean execution receipts (`P0=0`, `P1=0`) prior to `gh pr merge --admin --merge`.
**Carbon Replan:** [plan8_compiler_interpreter_verification_carbon_review_replan_2026-12-14.md](../release/1.0.0/plan8_compiler_interpreter_verification_carbon_review_replan_2026-12-14.md)

---

## 1. Frozen Shared Interfaces & Fail-Fast Helper Contracts

Before Wave 1 starts, shared identifiers across all waves are frozen:
- **SDN Inventory:** `doc/03_plan/release/1.0.0/plan8_verification_inventory_2026-12-14.sdn` (`schema: "simple.plan8.inventory/v1"`).
- **Model Registry:** `src/app/verify/model_registry.spl` (`RegisteredFormalModelV1`, `registered_formal_models_v1`, `find_registered_formal_model_v1`).
- **Differential Runner:** `test/helpers/engine_differential_runner.spl` (`DiffEngineConfigV1`, `DiffEngineOutcomeV1`, `DiffComparisonReportV1`, `run_differential_fixture_v1`).
- **Call-Scoped Pinning:** `pin_begin`, `pin_end`, `pin_can_drop`, `with_pinned_foreign_call` in `src/lib/nogc_sync_mut/ptr/pin.spl`.
- **Fail-Fast Controls:** Every negative test asserts an exact nonzero exit code or error diagnostic and checks an absence marker (e.g. `OWNERSHIP-ENTRY-MUST-NOT-RUN` absent from stdout).

---

## 2. Wave Assignment (`P8-W0` – `P8-W7`)

| Wave | Branch | Primary Owner Scope | Deliverable Summary | Acceptance Gate |
|---|---|---|---|---|
| **P8-W0** | `work/plan8-w0-carbon-plan-inventory-20261214` | Plan & Governance | Saved Plan 8, Carbon Replan, Arch/Design/SysTest/AgentTasks, M0 Inventory SDN + `plan8_verification_inventory_spec.spl` | Inventory spec PASS, `0` `_spec.spl` under `doc/06_spec`, PR merged |
| **P8-W1** | `work/plan8-w1-verify-tooling-diff-runner-20261214` | Verification CLI & Diff Harness | `mutation_check_harness.spl` portability, `model_registry.spl`, `verify` CLI fixes, `engine_differential_runner.spl` + 3 specs | Unit + P3/P1 differential specs PASS, Carbon check PASS, PR merged |
| **P8-W2** | `work/plan8-w2-borrow-pinning-lease-20261214` | `55.borrow`, `35.semantics`, `ptr/{pin,lease}` | `borrowing_spec.spl` rewrite, call-scoped pinning, imported callback/lease contracts, `BOR-01..30` + P3 native probes | All borrow/pin/lease specs + P3 native PASS, Carbon bump/seal PASS, PR merged |
| **P8-W3** | `work/plan8-w3-frontend-hir-types-effects-20261214` | `10.frontend`..`35.semantics` | `FE-01..06`, `HIR-01`, `TY-01..05`, `EF-01..02` specs + seeded AST property/perturbation suite | Unit + P3 differential specs PASS, manuals `0 stubs`, PR merged |
| **P8-W4** | `work/plan8-w4-mir-abi-interp-runtime-20261214` | `50.mir`..`99.loader` | `MIR-01..10`, `OPT-01..10`, `CG-01..18`, `INT/JIT`, `RT/LD/CACHE` specs + P3 opt-level & C ABI probes | Unit + P3 native opt/ABI parity + cache specs PASS, PR merged |
| **P8-W5** | `work/plan8-w5-lean4-proofs-axiom-audit-20261214` | `src/verification/*` | Extended Lean 4.30.0 proofs for `L-FE-01..L-CACHE-01`, `#print axioms` (`0 sorryAx`), mutant rejection spec | `lake build` + `#print axioms` + mutant rejection integration PASS, PR merged |
| **P8-W6** | `work/plan8-w6-tla-models-fv2-bindings-20261214` | `spec/tla/*`, FV2 sidecars | 12 TLA+ models/cfgs, guard-mutant traces, `TlaActionMappingV1` replay, `ToolUnavailable` test, FV2 binding spec | TLA replay & FV2 binding specs PASS, PR merged |
| **P8-W7** | `work/plan8-w7-tracker-reconcile-final-receipts-20261214` | Tracking v2 & Final Settlement | Reconciled §2.1 shards/TODOs, mandatory audits & MCP smoke, Completion Report, Plan 8 checklist update, main sync | All audits & MCP smoke PASS, PR merged, `C:\dev\simple` fast-forwarded (`0 0`) |


## Execution Receipt Summary — 2026-12-14 (`P8-W0`–`P8-W7`)

| Wave | PR | Status | Key Outcome |
|---|---:|---|---|
| `P8-W0` | `#17185` | Merged | Plan 8 docs, Carbon replan, architecture/design, M0 inventory SDN (`2/2 PASS`) |
| `P8-W1` | `#17201` | Merged | Portable verify CLI, 14 TLA+ + 17 Lean registry, P1/P3 diff runner (`15/15 PASS`) |
| `P8-W2` | `#17227` | Merged | HIR/borrow preflight, `ptr/pin.spl`, Carbon 4-pack bump/reseal (`58/58 PASS`) |
| `P8-W3` | `#17235` | Merged | `FE-01..06`, `HIR-01`, `TY-01..05`, `EF-01..02`, 120-program AST property/perturbation (`8/8 PASS`) |
| `P8-W4` | `#17240` | Merged | MIR/OPT, P3 native opt-level vs `clang` C ABI oracle, interp/JIT/cache (`9/9 PASS`) |
| `P8-W5` | `#17243` | Merged | 17/17 Lean `4.30.0` packages, 32+1 roots (`0 sorryAx`), 4 sabotaged mutants (`2/2 PASS`) |
| `P8-W6` | `#17248` | Merged | 14 `spec/tla/` models, `TlaActionMappingV1` replay, 8 FV2 bindings (`5/5 PASS`; live TLC `ToolUnavailable` exit `2`) |
| `P8-W7` | Pending PR | In Progress | §2.1 tracking reconciliation, `plan8_verification_inventory_2026-12-14.sdn` receipts, §15 checklist, final report (`doc/09_report/compiler_interpreter_verification_completion_2026-12-14.md`) |
