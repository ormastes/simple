# Lane W2-SEED-STAR-IMPORT-OPT-LIST-P2 — Evidence Receipt (2026-12-27)

- **Branch / Base**: `work/rel100-w2-seed-star-opt-p2-20261227` based on `origin/release/1.0.0` (`885a125a82`)
- **Host**: Linux (`x86_64`)
- **Rebuilt candidate seed binary** (temporary, deleted after verification): `cargo build -p simple-driver --bin simple` (debug profile), SHA-256 `ae4d5090e22bbf4226ed5b7fbc17fa4942d49e2e21099ade5ac8aaf04edf193f`
- **Single-writer rule**: `doc/08_tracking/bug/bug_db.sdn` and `doc/08_tracking/bug/db/*.sdn` were NOT modified by this lane.

---

## Summary of 3 Bugs

| # | Bug ID | Root Cause & Fix | Recommended Disposition |
|---|--------|------------------|-------------------------|
| 1 | `two_star_imports_of_one_name_pick_one_silently_2026-12-26` | Core interpreter half was already landed in `c62295d1156` (`[W-HIR-IMPORT-NAME-002]` warning by default; error under `SIMPLE_DUPLICATE_FUNCTION_CHECK=error`). Rust seed native build (`imports.rs`, `mangle.rs`, `compiler.rs`) previously let `ImportTarget::Glob` overwrite `use_map` silently (last import wins). Fixed to track free-function & `pub` visibility, preserve explicit-over-glob and `pub`-over-non-`pub` precedence and same-definition deduplication, and reject any bare call or function-value reference to an ambiguous glob-imported free function before both Cranelift and LLVM codegen while keeping local/own definitions first and unused ambiguous names allowed. | **MOVE TO VP** (source + unit + native compile tests fixed and verified; close once released/admitted seed binary is rebuilt from this commit) |
| 2 | `seed_jit_optional_scalar_list_elements_misread_2026-12-23` | Three coupled defects in the Rust seed: (a) HIR `lower_array` / `lower_array_repeat` (`hir/lower/expr/collections.rs`) collapsed `[T?]` element type to `first.ty` (`u8`/`u64`/`i64`) instead of preserving declared or joined optional types; (b) MIR `lower_array_expr` / `lower_array_repeat_expr` (`mir/lower/lowering_expr_collection.rs`) byte/u64-packed literals whose elements were `u8`/`u64` even when the outer element type was `u8?`/`u64?`, storing `None` (`RuntimeValue::NIL == 3`) as raw `3`; (c) MIR `HirExprKind::Index` assignment (`mir/lower/lowering_stmt.rs`) classified `i64?`/`u8?`/`u64?`/`bool?`/`f64?`/`Option<T>` slots as `elem_is_heap = true`, skipping scalar boxing so `a[1] = 3` stored raw `3` (`NIL`). Fixed all three. | **CLOSE** (satisfies shard resume condition verbatim on a seed built from current source: `seed_optional_scalar_list_elements.spl` prints `5 3 7`, `true`, `5 99 3`, `5 99 3` in default run; or **MOVE TO VP** if DB policy requires a published release seed artifact) |
| 3 | `seed_value_struct_param_copied_when_sibling_param_is_mut_2026-12-23` | `MirLowerer::site_j_keeps_entry_copy` and `copy_erased_generic_struct_args` (`mir/lower/lowering_core.rs`) blocked read-only entry-copy elision whenever *any* sibling parameter was `mut` (`any_mut_param`), even when the `mut` parameter could not reach any mutable storage of the struct. Added sound transitive storage-disjointness analysis `mut_param_may_reach_struct_storage` (scalars/`text` disjoint; composite types intersect nominal structs, element-typed arrays ignoring fixed size, and dicts; conservative `true` on `Any`/unknown/raw `Pointer`/`ExternClass`/`Promise`/`Mixin`, while traversing `optional_inner` for `T?`) and `struct_param_is_read_only_with_disjoint_mut` so disjoint `mut` siblings elide the entry copy while aliasing `mut` siblings keep it. | **MOVE TO VP** (source + MIR zero-copy + aliasing-write protection + rebuilt seed verified; close once admitted release seed binary is rebuilt from this commit) |

---

## Bug 1: `two_star_imports_of_one_name_pick_one_silently_2026-12-26`

### Findings
- **Core interpreter**: Already repaired on `release/1.0.0` by cherry-pick `c62295d1156` (`func_star_import_register` + `func_star_import_pick` in `src/compiler/10.frontend/core/interpreter/eval_tables.spl` and `module_loader_core.spl`). Emits `[W-HIR-IMPORT-NAME-002]` once per used ambiguous name by default and refuses with `FUNC_LOOKUP_STAR_IMPORT_AMBIGUOUS` when `SIMPLE_DUPLICATE_FUNCTION_CHECK=error`.
- **Rust seed native build**: `build_use_map_from_ast` in `src/compiler_rust/compiler/src/pipeline/native_project/imports.rs` unconditionally called `use_map.insert(raw_name.clone(), mangled)` for every `ImportTarget::Glob`, silently taking the last import (and even overwriting earlier explicit named imports).

### Changes
- `src/compiler_rust/compiler/src/pipeline/native_project/imports.rs`:
  - Added `free_fn_symbols` and `public_fn_symbols` to `ImportMapResult` (populated from `ItemSummary::Function` and `ItemSummary::Extern`, excluding types/data/methods).
  - Added `build_use_map_with_glob_ambiguities` preserving: (1) explicit named/aliased import wins over glob regardless of order; (2) identical mangled definition via two routes (e.g. re-export facade) deduplicates to one provider; (3) `pub fn` beats non-`pub fn` in either order; (4) remaining multi-provider bare free functions are omitted from `use_map` and returned in `glob_ambiguous`.
- `src/compiler_rust/compiler/src/pipeline/native_project/mod.rs`: plumbed `free_fn_symbols` and `public_fn_symbols` through `ModuleImports`.
- `src/compiler_rust/compiler/src/pipeline/native_project/mangle.rs`: added `reject_ambiguous_glob_call_targets` rejecting `MirInst::Call`, `MirInst::ClosureCreate`, and `MirInst::GlobalLoad` referencing an ambiguous glob free function unless the current module defines it locally (`mir.functions` with body, `mir.extern_fn_names`, `mir.local_globals`).
- `src/compiler_rust/compiler/src/pipeline/native_project/compiler.rs`: switched `compile_file_to_object` to `build_use_map_with_glob_ambiguities` and invoked `reject_ambiguous_glob_call_targets` immediately after MIR lowering (covering both Cranelift and LLVM native backends).
- `src/compiler_rust/compiler/src/pipeline/native_project/tests.rs`: added `two_star_imports_of_one_function_are_rejected_and_precedence_rules_hold`.

### Verification Evidence
- **Rust unit/native_project tests**:
  - `pipeline::native_project::tests::two_star_imports_of_one_function_are_rejected_and_precedence_rules_hold`: **1/1 PASS** (both import orders rejected with `ambiguous call to 'owner_len'`, unused ambiguous name compiles, own fn wins, explicit import wins in both orders, same def via facade compiles, `pub` wins over non-`pub` in both orders)
  - `entry_reexport_binding`: **6/6 PASS**
  - `same_name_fn_binding`: **3/3 PASS**
- **Existing `_spec.spl` passes (rebuilt seed binary)**:
  - `test/01_unit/compiler/interpreter/star_import_ambiguity_spec.spl`: **7/7 PASS** (`outcome=OK executed=7 passed=7 failed=0`)
  - `test/01_unit/compiler/lint/star_import_ambiguity_rule_spec.spl`: **8/8 PASS** (`outcome=OK executed=8 passed=8 failed=0`)

---

## Bug 2: `seed_jit_optional_scalar_list_elements_misread_2026-12-23`

### Findings
- Old installed seed (`/home/yoon/dev/simple/src/compiler_rust/target/bootstrap/simple`) default run on `test/fixtures/repro/bugclose_o1/seed_optional_scalar_list_elements.spl` printed:
  - `i64 after a[1] = 3: 5 99 7`
  - `i64 a[1].is_some(): false`
  - `u8: 5 3 3`
  - `u64: 5 3 3`
- Root causes:
  1. `hir/lower/expr/collections.rs`: `lower_array` dropped declared `T?` / `Option<T>` element types to `first.ty` (`u8`, `u64`, `i64`), and unannotated literals mixing scalars with `None` did not invoke `optional_scalar_join`. `lower_array_repeat` similarly dropped declared optional element types.
  2. `mir/lower/lowering_expr_collection.rs`: `lower_array_expr` and `lower_array_repeat_expr` selected packed `rt_byte_array_new` / `rt_array_new_with_cap_u64` whenever all literal elements had type `u8`/`u64`, even when the outer array element type was `u8?`/`u64?`.
  3. `mir/lower/lowering_stmt.rs`: `HirExprKind::Index` assignment marked any non-`ANY`, non-primitive element type as `elem_is_heap = true`, which skipped `BoxInt` / `box_u64_runtime_value` / `BoxFloat` / `rt_value_bool` when assigning raw scalars into `[T?]` or `Dict<K, T?>` slots. Raw `3` equals `RuntimeValue::NIL`.

### Changes
- `src/compiler_rust/compiler/src/hir/lower/expr/collections.rs` & `control.rs`: preserved declared `optional_inner` / `Option<T>` element types in `lower_array` and `lower_array_repeat`, and used `optional_scalar_join` for unannotated mixed scalar+`None` literals.
- `src/compiler_rust/compiler/src/mir/lower/lowering_expr_collection.rs`: blocked byte/u64 packing in `lower_array_expr` and `lower_array_repeat_expr` when `slot_holds_tagged_optional(outer_elem)` is true; handled `box_int_for_optional_float` in `ArrayLit`.
- `src/compiler_rust/compiler/src/mir/lower/lowering_stmt.rs`: excluded tagged optional slots (`slot_holds_tagged_value(t) || scalar_option_payload(t).is_some()`) from `elem_is_heap` in `HirExprKind::Index` assignment and applied `box_int_for_optional_float` when applicable.
- `src/compiler_rust/compiler/tests/seed_optional_scalar_list_elements_jit.rs`: added JIT + interpreter parity regression test covering `[i64?]`, `[u8?]`, `[u64?]`, `[bool?]`, all-present-then-`None`, unannotated optional literals, and `Dict<text, i64?>`.

### Verification Evidence
- **Direct reproducer (`test/fixtures/repro/bugclose_o1/seed_optional_scalar_list_elements.spl`) on rebuilt seed**:
  - Default (JIT) run:
    ```
    i64 after a[1] = 3: 5 3 7
    i64 a[1].is_some(): true
    u8: 5 99 3
    u64: 5 99 3
    ```
  - `SIMPLE_EXECUTION_MODE=interpret` run: identical output (`5 3 7`, `true`, `5 99 3`, `5 99 3`).
- **Rust integration tests**:
  - `seed_optional_scalar_list_elements_jit`: **1/1 PASS** (JIT + interpreter parity across all 6 check functions)
  - `optional_int_unwrap_expect_jit`: **3/3 PASS**
  - `list_optional_accessors_jit`: **8/8 PASS**
  - `optional_aggregate_copy_jit`: **2/2 PASS**
- **Existing `_spec.spl` passes (rebuilt seed binary)**:
  - `test/01_unit/compiler/codegen/optional_scalar_payload_roundtrip_spec.spl`: **5/5 PASS** (`outcome=OK executed=5 passed=5 failed=0`)
  - `test/03_system/compiler/optional_call_argument_spec.spl`: **1/1 PASS** (`outcome=OK executed=1 passed=1 failed=0`)

---

## Bug 3: `seed_value_struct_param_copied_when_sibling_param_is_mut_2026-12-23`

### Findings
- In `src/compiler_rust/compiler/src/mir/lower/lowering_core.rs`:
  - `site_j_keeps_entry_copy` guarded read-only leaf and call-tree read-only elision behind `!any_mut_param`, causing any sibling `mut` parameter (even a scalar `mut acc: i64`, disjoint `[u8]`, or disjoint struct) to force a full per-call deep copy of a read-only by-value struct parameter.
  - `copy_erased_generic_struct_args` had the same blanket `!any_mut_param` guard.

### Changes
- `src/compiler_rust/compiler/src/mir/lower/lowering_core.rs`:
  - Added `mut_param_may_reach_struct_storage(mut_ty, struct_ty)` to prove when a `mut` parameter (or mutated local) cannot transitively share mutable storage with a value-struct parameter (pure primitive scalars/`text`/`void`/`nil` are always disjoint; composite types compare reachable nominal structs, element-typed arrays ignoring fixed size, and dicts; `Any`/unknown/raw non-optional `Pointer`/`ExternClass`/`Promise`/`Mixin` conservatively return `true`; optional `T?` fields traverse their inner payload via `optional_inner`).
  - Added `disjoint_mut_target: Option<TypeId>` to `CallTreeReadOnlyCtx` and `struct_param_is_read_only_with_disjoint_mut`, admitting calls to store-free `call_tree_read_only_params` callees and local index/field/array-append mutations only when the mutated local's type is provably disjoint from the by-value struct parameter.
  - Updated both `site_j_keeps_entry_copy` and `copy_erased_generic_struct_args` to skip the copy when every sibling `mut` parameter is provably disjoint and the body satisfies `struct_param_is_read_only_with_disjoint_mut`, while keeping the copy whenever any `mut` sibling can reach the struct or any shared mutable storage.
- `src/compiler_rust/compiler/tests/site_j_disjoint_mut_sibling_elision.rs`: added MIR copy-count and JIT+interpreter parity tests verifying 0 `AggregateCopy` for 5 disjoint-`mut` sibling shapes and `>= 1` `AggregateCopy` + non-aliasing semantics for 4 aliasing-`mut` sibling shapes (same struct, inner `[i64]` array, outer struct, shared array holder).

### Verification Evidence
- **Rust integration tests**:
  - `site_j_disjoint_mut_sibling_elision`: **3/3 PASS** (`disjoint_mut_sibling_elides_entry_copy`, `aliasing_mut_sibling_keeps_entry_copy`, `disjoint_and_aliasing_mut_sibling_jit_and_interpreter_parity`)
  - `mir_escape_alias_hoist`: **8/8 PASS**
  - `site_j_leaf_narrowing`: **3/3 PASS**
  - `jit_struct_call_tree_read_only`: **4/4 PASS**
  - `returned_struct_free`: **15/15 PASS**
  - `struct_param_copy_exit_free`: **11/11 PASS**
- **Existing `_spec.spl` passes (rebuilt seed binary)**:
  - `test/01_unit/compiler/backend/cranelift_function_view_no_copy_spec.spl`: **3/3 PASS** (`outcome=OK executed=3 passed=3 failed=0`)
  - `test/03_system/compiler/value_struct_shared_array_field_spec.spl`: **15/15 PASS** (`outcome=OK executed=15 passed=15 failed=0`)
