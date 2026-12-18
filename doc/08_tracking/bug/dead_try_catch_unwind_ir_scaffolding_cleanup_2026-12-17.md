# Dead `TryCatch` / `Throw` / `Resume` / Unwind IR Scaffolding Cleanup

Status: OPEN (P3)

Filed 2026-12-17 as follow-up from `work/unwind-failclosed-20261217` (which
closed `recoverable_unwind_backend_abi_missing_2026-08-25` as `wontfix`, removed
`rt_exception_*` declarations from `src/runtime/runtime.h`, added mandatory
`MIRV-008`, and made all backends fail closed).

## Scope

1. **Port cleanup to `main`:** Ensure `src/runtime/runtime.h`, `MIRV-008`, and
   cross-backend fail-closed rejections are present on `origin/main`.
2. **Delete unreachable exception scaffolding across ~55 compiler & test files:**
   - `10.frontend/`: `ExprKind.TryCatch`, `ExprKind.Throw`, `CatchClause`,
     `StmtKind.Throw` (`parser_types_expr.spl`, `generated/ast_*.spl`,
     `treesitter/queries/*.scm`, `15.blocks/blocks/stile_semantic_checker.spl`).
   - `20.hir/`, `35.semantics/`, `90.tools/`: `HirExprKind.TryCatch`,
     `HirExprKind.Throw`, `hir_lowering/`, `generated/hir_*.spl`, `resolve.spl`,
     `any_escape/`, `param_effects/`, `narrowing.spl`, `must_use_discard.spl`,
     `portable_body_semantics.spl`, `hir_expr_to_mir.sdn` + `compiler.hir.HirExprKind.sdn`.
   - `50.mir/`, `60.mir_opt/`, `70.backend/`, `95.interp/`: `MirTerminator.Throw`,
     `MirTerminator.Resume`, `CallTerminator` unwind fields (`unwind`,
     `unwind_payload_dest`, `unwind_type_tag_dest`), `MirBuilder.unwind_target`
     (`mir_data.spl`), `lower_try_catch` / `finally_stack` /
     `mir_exception_type_tag` (`expr_dispatch.spl`), `returned_struct_free_v1.spl`,
     `mir_interpreter.spl` (`InterpError.Exception`, `__simple_exception_*`),
     `compiler.mir.MirTerminator.sdn` + transition tables.
   - Retire/update obsolete unwind unit specs (`mir_recoverable_unwind_spec.spl`,
     `exceptional_terminator_optimizer_spec.spl`, `call_terminator_unwind_destinations_spec.spl`,
     unwind cases in `mir_call_origin_spec.spl`, `ssa_alloca_lookup_indices_spec.spl`,
     `typed_enum_optional_payload_native.spl`).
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
