# Dead `TryCatch` / `Throw` / `Resume` / Unwind IR Scaffolding Cleanup

Status: CLOSED — Verified removal of remaining `rt_exception_*` API registry/baseline rows and fail-closed MIR/backend no-exceptions guards (`2026-12-19`, `5347294b87e23027adde3fc12e3eaacd1ab7db92`)

Filed 2026-12-17 as follow-up from `work/unwind-failclosed-20261217` (which
closed `recoverable_unwind_backend_abi_missing_2026-08-25` as `wontfix`, removed
`rt_exception_*` declarations from `src/runtime/runtime.h`, added mandatory
`MIRV-008`, and made all backends fail closed).

## Scope

1. **Port cleanup to `main` (CONFIRMED IN `origin/main` 2026-12-18):**
   - Commit `3cb97eaffcb` (`src/runtime/runtime.h`, `MIRV-008`, cross-backend
     fail-closed rejections) is an ancestor of both `origin/main` and
     `release/1.0.0`.
2. **Delete unreachable exception scaffolding across ~55 compiler & test files:**
   - **DONE 2026-12-18 (MIR lowering/builder/interpreter vertical slice):**
     - `50.mir/`: removed `MirBuilder.unwind_target` / `unwind_payload` /
       `unwind_type_tag`, `terminate_throw`, `terminate_resume`,
       `set_unwind_target`, and call-site unwind branches (`mir_data.spl`);
       removed `MirLowering.finally_stack` (`mir_lowering_types.spl`,
       `module_lowering.spl`, `archive_borrowed_module_v1.spl`,
       `transient_owner.spl`); removed `b.unwind_target` stand-down checks
       (`function_lowering.spl`, `returned_struct_free_v1.spl`); removed
       `mir_exception_type_tag`, `emit_pending_finally_for_transfer`,
       `lower_try_catch`, `lower_selected_catch`, and `Throw` lowering,
       replacing `HirExprKind.TryCatch` and `HirExprKind.Throw` arms with
       fail-closed `unsupported_expr_kind` (`expr_dispatch.spl`).
     - `95.interp/`: removed `InterpError.Exception` (`mir_interp_error.spl`),
       `pending_exception_type_tag`, `__simple_exception_type_tag` /
       `__simple_exception_set_type_tag`, and unwind-edge transfer in
       `mir_interpreter.spl` (`Throw`, `Resume`, and `CallTerminator.unwind`
       now fail closed with `InterpError.UnsupportedOperation`).
     - Tests/fixtures: retired `mir_recoverable_unwind_spec.spl`; updated
       `mir_call_origin_spec.spl`, `runner_hir_direct_errors_spec.spl`, and
       `typed_enum_optional_payload_native.spl` (kept `MirTerminator.Throw`,
       `MirTerminator.Resume`, and `CallTerminator.unwind` IR shapes intact for
       `MIRV-008` and backend fail-closed specs).
   - **DONE 2026-12-18 (frontend/HIR/semantics/MIR/backend/schema/tests slice, `work/rel100-dead-unwind-ir-clean-20261218`):**
     - `10.frontend/`, `15.blocks/`, `src/lib/.../simple_script_admission.spl`: removed `ExprKind.TryCatch`, `ExprKind.Throw`, `CatchClause`, and `StmtKind.Throw` (`parser_types_expr.spl`, `parser_types.spl`, frontend `__init__.spl`, `stile_semantic_checker.spl`, `simple_script_admission.spl`, `treesitter/queries/{highlights,indents,textobjects}.scm`) and regenerated `generated/ast_{visitor,semantic_value}.spl`.
     - `20.hir/`, `35.semantics/`, `50.mir/`, `90.tools/`: removed `HirExprKind.TryCatch`, `HirExprKind.Throw`, and `HirCatchClause` (`hir_definitions.spl`, HIR `__init__.spl`, `hir_lowering/`, `portable_body_semantics.spl`, `resolve.spl`, `any_escape/checker.spl`, `critical_alloc_closure.spl`, `hir_frontend_diagnostics.spl`, `must_use_discard.spl`, `narrowing.spl`, `param_effects/`, `perf/loop_idiom_recognizer_v1.spl`, `rt_criticality_validation.spl`, `safety_checker_expr.spl`, `source_union_preflight_walk_v1.spl`, `visibility_integration.spl`, `declaration_default_rewrite_v1.spl`, `returned_struct_free_v1.spl`, `expr_dispatch.spl`, `mir_array_move.spl`, `perf_hir_lint_verifier_v1.spl`) and regenerated `generated/hir_{children,codec,hash,visit,visitor}.spl` while preserving existing `-> ()` TLDR annotations.
     - `50.mir/`, `70.backend/`, `spec/compiler_schema/`: retained `MirTerminator.Throw`, `MirTerminator.Resume`, and `CallTerminator.unwind*` solely as forbidden fail-closed `MIRV-008` / backend rejection sentinels (`mir_instruction_support.spl` comments updated); updated `isel_riscv32.spl` and `native_macho.spl` stale `UNWIND-ABI` panics to `E-BACKEND-*-UNSUPPORTED-EXCEPTION`; reconciled `compiler.frontend.{ExprKind,StmtKind}.sdn`, `compiler.hir.HirExprKind.sdn`, `compiler.mir.MirTerminator.sdn`, `hir_expr_to_mir.sdn` (56 variants), and `mir_terminator_to_{interp,llvm,c_backend,native_isel}.sdn` (9 variants).
     - Unit specs updated & verified: `hir_expr_kind_exhaustive_spec.spl`, `loop_idiom_recognizer_hir_spec.spl`, `perf_hir_lint_verifier_unit_spec.spl`, `mir_lowering_silent_fallback_spec.spl`, `hir_expr_to_mir_coverage_spec.spl`, `mir_terminator_to_interp_coverage_spec.spl`.
   - **REMAINING:**
     - `config/api/api_registry.sdn:1389-1394`: remove the 6 unbacked `rt_exception_*` rows by regenerating via `gen-api-registry.shs` once `check-rt-api-groups.shs` is green (currently exits `1` with 1295 unregistered / 1 ungrouped / 18 groups over budget).
     - Full stage4 pure-Simple `check src/compiler` qualification on a self-hosted stage4 host.
3. **Audit remaining `LocalId` seed-interpreter pattern sites (DONE 2026-12-17):**
   - `collection_query_identity.spl` (`_collection_query_local_id`) and
     `collection_opt_core.spl` (`local_id_or_invalid`, `local_or_nil`) now use
     `ssa_local_carrier_absent(local)` + `.id` field reads; covered by
     `test/01_unit/compiler/mir_opt/ssa_id_foreign_variant_spec.spl` (2 passed,
     `collection_concat_legality_spec.spl` 5 passed,
     `collection_fresh_array_loop_spec.spl` 6 passed).
4. **Update cross-referenced tracking docs & `config/api/api_registry.sdn`:**
   - Reconcile stale references to `rt_exception_*` in tracking docs and
     regenerate `api_registry.sdn` once the runtime registry gate is updated.

## Update 2026-12-18 (Windows `release/1.0.0`, `bug-close-20261218` lane-2)

- **Status:** kept `OPEN (P3)`.
- Audited remaining references: `TryCatch` / `Throw` / `Resume` / `unwind` scaffolding remains wired across ~55 files in `10.frontend`, `20.hir`, `35.semantics`, `50.mir`, `60.mir_opt`, `70.backend`, `90.tools`, `95.interp`, generated AST/HIR visitors/codecs (`check-generated-visitors-fresh.shs`, `check-hir-codec-complete.shs`), transition tables, and `MIRV-008` tests (`mir_verify_no_exceptions_spec.spl`, `mir_to_llvm_no_exceptions_spec.spl`).
- `config/api/api_registry.sdn:1389-1394` still retains the 6 unbacked `rt_exception_*` rows, and `sh scripts/check/check-rt-api-groups.shs` currently exits `1` (`1295 unregistered, 1 ungrouped, 19 group(s) over budget`), blocking registry regeneration in this lane.
- Item 1 (port cleanup to `origin/main`) is also outside a `release/1.0.0` PR. Left `open`.

## Update 2026-12-18 (Wave 4 Lane D, Linux `release/1.0.0`, code SHA `d4aabaf1fe7a6c241f1085f5885d99fb6b4428cc`)

- **Status:** kept `VERIFICATION_PENDING (P3)` (rebased onto `origin/release/1.0.0` post-PR #18315).
- **Complementary downstream cleanup landed (9 compiler files + 2 test files):**
  - `70.backend/backend/native/`: removed unused `unwind_trampoline_id` parameter from `isel_x86_64.spl`, `isel_aarch64.spl`, and `isel_riscv64.spl` (kept PR #18315's `isel_riscv32.spl` and `native_macho.spl` `E-BACKEND-*-UNSUPPORTED-EXCEPTION` rejections intact).
  - `55.borrow/borrow_check/`: removed dead `Terminator.Drop(target, unwind)` and `Terminator.Call.unwind` from `nll.spl` and `mod.spl`; made `analyze_mir_borrows` fail closed with explicit NLL errors on `MirTerminator.Throw`, `MirTerminator.Resume`, and `CallTerminator` with `unwind`/`unwind_payload_dest`/`unwind_type_tag_dest`.
  - `50.mir/`: renamed `rsf_has_try_catch_v1` to `rsf_has_error_recovery_v1` in `returned_struct_free_v1.spl` and `function_lowering.spl`; cleaned stale try-region unwind docstring in `mir_data.spl`.
  - `35.semantics/`: removed dead `GpuCheckError.ExceptionNotAllowed`, `check_no_throw`, and `check_no_try_catch` from `gpu_checker.spl`.
  - Tests: added fail-closed `BorrowChecker` assertions (`Throw`/`Resume`/`CallTerminator.unwind`) in `borrow_check_spec.spl` and added `isel_riscv32.spl` (`E-BACKEND-RISCV32-UNSUPPORTED-EXCEPTION`) checks in `recoverable_unwind_typed_dest_source_spec.spl`.
- **Reference counts in `src/compiler/` vs `origin/release/1.0.0` (`ca52033b2af` -> `8ae20caf231`):**
  - `TryCatch`: `0 -> 0`
  - `Throw`: `92 -> 92`
  - `Resume`: `55 -> 56` (+1 fail-closed `MirTerminator.Throw/Resume` NLL error)
  - `unwind`: `272 -> 241` (-31)
  - `finally_stack`: `0 -> 0`
  - `rt_exception_`: `3 -> 3` (comments only in `isel_{x86_64,aarch64,riscv64}.spl`)
- **Linux verification on `8ae20caf231`:**
  - `check-dangling-references.shs --quiet`: `PASS -- 21604 file(s) checked, 0 dangling references`
  - `check-hir-expr-kind-exhaustive.shs`: `PASS — 27 match(es) checked, 0 non-exhaustive`
  - `check-mir-backend-failclosed.shs`: `PASS — 5 site(s) and 126 variant(s) checked, 0 fail-open`
  - `check-compiler-transition-coverage.shs`: `PASS — 764 transition(s) checked across 15 table(s), 0 missing`
  - 9 unit specs PASS (`60` assertions): `mir_verify_no_exceptions_spec` (`1/1`), `mir_to_llvm_no_exceptions_spec` (`3/3`), `recoverable_unwind_typed_dest_source_spec` (`3/3`), `borrow_check_spec` (`14/14`), `nll_diamond_cfg_spec` (`5/5`), `returned_struct_free_let_verdicts_spec` (`13/13`), `gpu_target_contract_spec` (`5/5`), `isel_x86_64_spec` (`6/6`), `isel_aarch64_spec` (`10/10`).

## 2026-12-19 Verification & Closure (`rel100-noboot-L4`, `linux_aarch64_thor`)

- **Fix (`5347294b87e23027adde3fc12e3eaacd1ab7db92`):** Removed the remaining 6 unbacked `rt_exception_*` symbol rows and `rt, exception, 6, 6, "-", unowned` group row from `config/api/api_registry.sdn` plus `budget	exception	6` from `scripts/check/rt_api_group_baseline.txt`, and pinned zero `rt_exception_*` / `exception` group entries in `test/01_unit/compiler/backend/recoverable_unwind_typed_dest_source_spec.spl`.
- **Verified (`bin/local/simple` SHA-256 `7822808ad2d75b965c97dd664b3e09a27851706bbff5c831641322e1e57ebe8d`, `--mode=interpreter`):**
  - `sh scripts/check/check-hir-expr-kind-exhaustive.shs` -> `PASS — 27 match(es) checked, 0 non-exhaustive`.
  - `sh scripts/check/check-mir-backend-failclosed.shs` -> `PASS — 5 site(s) and 126 variant(s) checked, 0 fail-open`.
  - `sh scripts/check/check-compiler-transition-coverage.shs` -> `PASS — 764 transition(s) checked across 15 table(s), 0 missing`.
  - 5 unwind specs `14/14 PASS`: `mir_verify_no_exceptions_spec` (`1/1`), `recoverable_unwind_typed_dest_source_spec` (`4/4`), `mir_to_llvm_no_exceptions_spec` (`3/3`), `call_terminator_unwind_destinations_spec` (`4/4`), `call_graph_linear_unwind_spec` (`2/2`); plus 6 sibling `mir_verify` specs `73/73 PASS`.
