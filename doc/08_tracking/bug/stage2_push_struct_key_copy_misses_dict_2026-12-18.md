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
Status: CLOSED (verified on `c1f6d40415a5f415c2110f9bb93bbaccd9323a7c` via `SEED_TIP` SSpec pair 4/4, Cargo MIR & JIT tests 11/11, and `STAGE2_TIP` `p2_add` native-build PASS).

## 2026-12-19 Verification Update (`p1-vp-mir-core`, Linux ARM64)
- **Binaries (`source_sha=c1f6d40415a5f415c2110f9bb93bbaccd9323a7c`, post-`dcc2d7cf5e8`):**
  - `SEED_TIP` (`sha256=59dced1d2b11f6fdb920ec5a9757dd0d3bbc44fc4c063c05c7fcf19a331a7c3b`)
  - `STAGE2_TIP` (`sha256=7c97737256b962fc0e5e8c42617ee28e0b48456534c12283ee7a1e84fa700323`, built by `SEED_TIP`)
- **SSpecs (`SEED_TIP --mode=interpreter`):**
  - `test/01_unit/compiler/mir/push_struct_key_index_identity_repro_spec.spl`: `2/2` PASS (`13.49s`).
  - `test/01_unit/compiler/mir/push_struct_key_index_identity_prevention_spec.spl`: `2/2` PASS (`17.33s`).
- **Rust MIR & JIT tests:**
  - `cargo test -p simple-compiler --test for_dict_keys_struct_key_no_copy`: `4/4` PASS.
  - `cargo test -p simple-compiler --test value_struct_container_field_alias`: `7/7` PASS.
- **Stage 2 native smoke (`STAGE2_TIP`):** `native-build --entry src/compiler/bootstrap_admission/p2_add.spl --backend llvm`: PASS (`exit 0`, binary printed `5`, zero `SIGSEGV` in `serialize_mir_function_canonical_v1`, zero `[hir-cache-store] refused`).
- **Disposition:** Closed (`closed`).
