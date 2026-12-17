# `lowering_expr_method`: `copy_pushed_value_struct_place` breaks `Dict<SymbolId, _>` key identity on `push(keys[i])` causing Stage 2 `p2_add-build` SIGSEGV (P1, verification_pending)

## Facts
- Pin: `3b459758985d4fae21310b140880c8fcbce6c861` (`release/1.0.0`, `run-3b45975` Stage 2 `stage2-sanity` `candidate_frontend_smoke`).
- Failure: `p2_add-build failed (raw rc=139)` (`SIGSEGV` at `compiler.mir.mir_json.serialize_mir_function_canonical_v1+1048`, reading `x20=0x3` (`NIL`) / `x23=0x0`), plus `[hir-cache-store] refused reason=codec detail=missing_required_hir_module_function_entry`.
- Root cause (introduced by commit `6ce8e15c0c9`):
  - `copy_pushed_value_struct_place` (`src/compiler_rust/compiler/src/mir/lower/lowering_expr_method.rs:50`) unconditionally emitted `AggregateCopy` (`rt_alloc`) for every value-struct place pushed into an array (`xs.push(p)`), including pure index transfers `result.push(keys[index])` (`src/compiler/80.driver/native_capsule_mir_identity.spl:41`) and `ordered.push(values[index])` (`src/compiler/20.hir/hir_codec_key_order.spl:296`).
  - Under the C runtime (`src/runtime/runtime_native.c:17376`, `rt_core_dict_hash`), `Dict<SymbolId, _>` keys hash and compare by heap address, so copying `keys[index]` during `.push()` gave reordered keys fresh heap addresses that missed `module.functions[key]` (returning `nil` `0x3`).

## Fix
- Added `stmts_mutate_struct_elem_of_local` in `src/compiler_rust/compiler/src/mir/lower/array_move.rs`.
- Added `plan_struct_push_elided_args` / `struct_push_elided_args` in `src/compiler_rust/compiler/src/mir/lower/lowering_core.rs`, eliding `.push()`/`.append()` `AggregateCopy` only for pure-scalar (`holds_no_buffer`) value-struct `HirExprKind::Index` transfers whose source and destination storage locals are uncaptured and have no element/field writes or value-struct method calls in the function body.
- Honored `struct_push_elided_args` in `copy_pushed_value_struct_place` (`lowering_expr_method.rs`), keeping element isolation intact whenever either source or destination mutates or holds mutable containers.
- Reproducer: `test/01_unit/compiler/mir/push_struct_key_index_identity_repro_spec.spl` (plus `for_dict_keys_struct_key_no_copy.rs` `push_unmutated_struct_index_preserves_key_identity`).
- Prevention: `test/01_unit/compiler/mir/push_struct_key_index_identity_prevention_spec.spl`.

## Status
Status: verification_pending (verified via pre-fix RED -> post-fix GREEN Rust MIR & JIT tests and SSpec pair; awaiting full Stage 2 -> Stage 4 qualification pipeline on `release/1.0.0`).
