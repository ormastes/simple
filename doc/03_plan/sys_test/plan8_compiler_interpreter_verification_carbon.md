# System Test Plan — Plan 8: Compiler & Interpreter Verification Completion (`release/1.0.0`)

**Date:** 2026-12-14 (KST)
**Source Decision Plan:** [plan8_compiler_interpreter_verification_completion_2026-12-14.md](../release/1.0.0/plan8_compiler_interpreter_verification_completion_2026-12-14.md)
**Carbon Replan:** [plan8_compiler_interpreter_verification_carbon_review_replan_2026-12-14.md](../release/1.0.0/plan8_compiler_interpreter_verification_carbon_review_replan_2026-12-14.md)
**Architecture & Design:** [Carbon Architecture v1](../../04_architecture/compiler/compiler_interpreter_verification_completion_carbon.md) · [Carbon Detail Design v1](../../05_design/compiler/compiler_interpreter_verification_completion_carbon_2026-12-14.md)

---

## 1. SPipe & Execution Rules

1. Executable `.spl` specs live strictly under `test/01_unit`, `test/02_integration`, and `test/03_system`; generated `.md` manuals live under `doc/06_spec` (`0` `*_spec.spl` files in `doc/06_spec`).
2. Built-in SPipe matchers only (`to_equal`, `to_be`, `to_be_nil`, `to_contain`, `to_start_with`, `to_end_with`, `to_be_greater_than`, `to_be_less_than`); zero `pass_todo`, zero empty `it` bodies, zero printed `"PASS"` oracles.
3. Every wave pairs source-level SPipe assertions (`P1-seed-interp`) with P3 `rc.75` `native-build` execution receipts (for compiler/native/runtime matrices) or live `Lean 4.30.0` / `Lake 5.0.0` subprocess receipts (for Wave 5), plus explicit `ToolUnavailable` verification for JVM-less TLC (`Wave 6`).

---

## 2. System Verification Matrix (`P8-SYS-01` – `P8-SYS-10`)

| Scenario ID | Scope Covered | Positive & Negative Verification Contract | Primary Spec Path(s) |
|---|---|---|---|
| **P8-SYS-01** | M0 Inventory & No-Duplication | Parse `plan8_verification_inventory_2026-12-14.sdn`; assert 0 duplicate contract/Lean/TLA IDs and real on-disk paths for all 44 `src/verification/*` & `spec/tla/*` references. | `test/01_unit/compiler/verify/plan8_verification_inventory_spec.spl` |
| **P8-SYS-02** | Verify CLI, Model Registry & Differential Runner | Resolve all registered Lean/TLA model IDs, reject unknown `--model` with exit `2`, run portable mutation check, and compare `P1-seed-interp` vs `P3-llvm-aot` + fail-closed mismatch probe. | `test/01_unit/compiler/verify/model_registry_and_cli_spec.spl`, `test/02_integration/compiler/verify/engine_differential_runner_spec.spl` |
| **P8-SYS-03** | System Borrowing (`BOR-01..15`) | Replace 4 `skip` stubs in `borrowing_spec.spl` with live short-borrow shared/exclusive, non-retaining call, move/refill, and strict rejection assertions. | `test/03_system/feature/usage/borrowing_spec.spl` |
| **P8-SYS-04** | Call-Scoped Runtime Pinning & Owned Lease (`BOR-17..22`) | Verify pin/call/reentrant-callback/unpin/drop counts (`Ok`/`Err`), reject drop while pinned, verify imported aliased callback contracts & fresh lease epochs + static escape rejection. | `test/01_unit/compiler/resource/call_scoped_runtime_pin_spec.spl`, `test/02_integration/compiler/borrow/foreign_pin_lifecycle_native_spec.spl` |
| **P8-SYS-05** | Full `BOR-01..30` & Strict Preflight Native Gate | Execute `BOR-01..30` positive/negative controls and prove rejected strict dependency never executes `OWNERSHIP-ENTRY-MUST-NOT-RUN` natively or in interpreter. | `test/01_unit/compiler/borrow/short_borrow_contract_matrix_spec.spl`, `test/02_integration/compiler/borrow/strict_preflight_native_gate_spec.spl` |
| **P8-SYS-06** | Frontend, HIR, Types, Effects & AST Property (`FE/HIR/TY/EF`) | Verify `FE-01..06`, `HIR-01`, `TY-01..05`, `EF-01..02` plus seeded grammar-aware AST generation, alpha-renaming invariance, and single-fault perturbations. | `test/01_unit/compiler/frontend/{fe_lexical_precedence_recovery_matrix,ast_property_and_perturbation}_spec.spl`, `hir_resolution_macro_lowering_matrix_spec.spl`, `ty_inference_adt_value_numeric_matrix_spec.spl`, `ef_effect_async_capture_matrix_spec.spl` |
| **P8-SYS-07** | MIR, Optimizers, Native ABI & Interp/Cache (`MIR/OPT/CG/INT/RT/CACHE`) | Verify `MIR-01..10`, P3 `--opt-level=none` vs `standard`/`aggressive` (`OPT-01..10`), `CG-01..18` (`clang` C ABI + bool/enum/array/receiver regressions), `INT/JIT` & `RT/LD/CACHE`. | `test/01_unit/compiler/mir/mir_and_opt_contract_matrix_spec.spl`, `test/02_integration/compiler/mir/p3_opt_level_differential_spec.spl`, `test/02_integration/compiler/backend/p3_native_abi_codegen_matrix_spec.spl`, `test/02_integration/compiler/interp/interpreter_jit_differential_matrix_spec.spl`, `test/02_integration/compiler/driver/runtime_loader_cache_freshness_spec.spl` |
| **P8-SYS-08** | Lean 4.30.0 Theorem Roots, `#print axioms` & Mutants | Build extended `src/verification/*` packages, assert every root prints zero `sorryAx`/unapproved axioms, and assert sabotaged Lean mutants fail compilation. | `test/02_integration/compiler/verify/lean4_obligations_and_mutants_spec.spl` |
| **P8-SYS-09** | TLA+ 12 Models, Replay & FV2 Bindings | Validate `spec/tla/*.{tla,cfg}` (`TLA-01..12`), replay normal & guard-mutant traces via `TlaActionMappingV1`, assert truthful `--exec-tlc` `ToolUnavailable`, and verify FV2 writer/freshness gates. | `test/02_integration/compiler/verify/plan8_tla_models_and_replay_spec.spl`, `test/02_integration/compiler/verify/plan8_fv2_property_bindings_spec.spl` |
| **P8-SYS-10** | Repo Audits, Tracker Seals & MCP Smoke | Run `direct-env-runtime-guard.shs`, `compiler-sync-io-audit.shs`, `build-carbon-libs.shs --check-versions`, `bug-db-shard.shs check`, `check-bug-close-evidence.shs`, and `mcp_stdio_integration_spec.spl`. | Repo audit scripts + `test/02_integration/app/mcp_stdio_integration_spec.spl` |
