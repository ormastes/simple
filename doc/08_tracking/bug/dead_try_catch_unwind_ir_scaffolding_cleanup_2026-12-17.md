# Dead `TryCatch` / `Throw` / `Resume` / Unwind IR Scaffolding Cleanup

Status: VERIFICATION_PENDING (P3) — AST/HIR/semantics/MIR/backend cleanup landed; `api_registry.sdn` regeneration blocked by unrelated `check-rt-api-groups.shs` failure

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
