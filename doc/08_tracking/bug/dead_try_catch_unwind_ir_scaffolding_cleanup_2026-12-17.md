# Dead `TryCatch` / `Throw` / `Resume` / Unwind IR Scaffolding Cleanup

Status: OPEN (P3)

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
   - **REMAINING:**
     - `10.frontend/`: `ExprKind.TryCatch`, `ExprKind.Throw`, `CatchClause`,
       `StmtKind.Throw` (`parser_types_expr.spl`, `generated/ast_*.spl`,
       `treesitter/queries/*.scm`, `15.blocks/blocks/stile_semantic_checker.spl`).
     - `20.hir/`, `35.semantics/`, `90.tools/`: `HirExprKind.TryCatch`,
       `HirExprKind.Throw`, `HirCatchClause`, `hir_lowering/`,
       `generated/hir_*.spl`, `resolve.spl`, `any_escape/`, `param_effects/`,
       `narrowing.spl`, `must_use_discard.spl`, `portable_body_semantics.spl`,
       `hir_expr_to_mir.sdn`, `compiler.hir.HirExprKind.sdn`, plus semantics/lint
       unit specs (`hir_expr_kind_exhaustive_spec.spl`,
       `loop_idiom_recognizer_hir_spec.spl`, `perf_hir_lint_verifier_unit_spec.spl`).
     - `50.mir/`, `60.mir_opt/`, `70.backend/`: decide whether to retire
       `MirTerminator.Throw` / `Resume` / `CallTerminator` unwind fields or
       keep them solely as fail-closed MIRV-008/backend rejection sentinels;
       reconcile `compiler.mir.MirTerminator.sdn`, transition tables, and
       `exceptional_terminator_optimizer_spec.spl` /
       `call_terminator_unwind_destinations_spec.spl` / `ssa_alloca_lookup_indices_spec.spl`
       (and `cuda_optimizer_surface_owner_2026_10_10` reference) accordingly.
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
