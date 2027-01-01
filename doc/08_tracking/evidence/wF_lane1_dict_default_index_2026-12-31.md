# Wave F Lane 1 Evidence: Dict Optional Pair Loop, Default Tuple Suffix/Const, and Double-Index Leftover Values

- **Lane / Branch:** `rel100-wF-lane1` (`work/rel100-wF-lane1-dict-default-index`)
- **Base commit:** `8648c70e2a` (`origin/release/1.0.0`)
- **Host / Seed:** `linux_x86_64`, Rust seed `sha256=c41163d8f6864c2dcfb255ee008e59f89ed7e51c43a4c7ac208922883bf521a9` lowering this tree's pure-Simple `src/compiler/` to LLVM IR and executing native ELF binaries via `native_program_output` / `native_modules_output`
- **Status transition:** `open -> verification_pending` for all 3 bugs (awaiting rebuilt Stage-2 LLVM verification before final closure)

## Bugs Addressed

### 1. `native_dict_of_optional_i64_literal_pair_loop_raw_word_2026-12-31` (P1)
- **Root Cause:** `builtin_dict_entries_array` (`src/compiler/50.mir/_MirLoweringExpr/builtin_method_extras.spl`) rebuilt `rt_dict_entries(d)` into native `(k, v)` tuples by calling `builtin_runtime_tuples_to_native(..., optional_slot1=None, ...)`. For `Dict<text, i64?>` literals (where bare `3` is stored as tagged RuntimeValue `24 = 3 << 3` alongside canonical Option handles `Some(v)`/`None` and `RT_NIL=3`), slot 1 was copied raw without normalizing through `optional_slot_value_v1`, whereas `d[k]` and `d.values()` normalized properly. Additionally, `control_flow_loops_v1.spl` only set `entry_declared_hir` on dict pair loops for native trait values, omitting optional values for inline `if val x = v` destructures.
- **Fixes:**
  - `src/compiler/50.mir/_MirLoweringExpr/builtin_method_extras.spl`: added `declared_value: HirType? = None` to `builtin_dict_entries_array`, setting `optional_slot1 = Some(dv)` for optional `V` so `builtin_runtime_tuples_to_native` normalizes slot 1 via `optional_slot_value_v1`; propagated `declared_value` from `builtin_dict_items` (also recording the tuple element HIR type on `d.items()`) and dict comprehensions; left plain `Dict<K, i64>` and `Dict<K, Any>` untouched.
  - `src/compiler/50.mir/_MirLoweringStmts/control_flow_loops_v1.spl`: passed `dict_value_hir` to `builtin_dict_entries_array` and set `entry_declared_hir` for optional dict values in `for (k, v) in d`.
- **Reproducer & Prevention:**
  - `test/01_unit/compiler/mir/native_dict_opt_i64_pair_loop_repro_spec.spl`: **2/2 PASS** (`a3 bnil`, mixed `Some`/bare/`nil`).
  - `test/01_unit/compiler/mir/native_dict_opt_i64_pair_loop_prevention_spec.spl`: **2/2 PASS** (`i64?`, `f64?`, `bool?`, `text?`, `d.items()`, inline `if val`, plain `Dict<text, i64>`, `Dict<text, text>`, dynamic inserts).

### 2. `native_default_tuple_suffix_or_constant_wrong_number_2026-12-31` (P1)
- **Root Cause:**
  1. `lower_param` (`src/compiler/20.hir/hir_lowering/_Items/class_declaration_lowering.spl`) inferred untyped defaults via `lowered_const_value_type(default_, p.span, false)` (`with_casts = false`), so tuple defaults containing suffixed literals or casts (`(10u64, 1.5)`, `(10 as i32, 1.5)`) failed to settle and stayed `Any`, causing `"{n}"` to print the native tuple pointer address as an integer.
  2. `unannotated_const_type` (`src/compiler/20.hir/hir_lowering/_Items/trait_impl_lowering.spl`) did not pre-declare `ExprKind.TupleLit` constants (`val K = (10, 1.5)`, `val K = (10u64, 1.5)`), so `K`'s symbol remained `Infer` when `lower_param` lowered `pub fn k(n = K)`.
  3. `module_surface_declarations.spl` mirrored both gaps in `_surface_default_type_v1` (tuple elements) and `_surface_default_constant_type_v1` (tuple constants), so cross-module callers also received `any`.
- **Fixes:**
  - `src/compiler/20.hir/hir_lowering/_Items/trait_impl_lowering.spl` & `class_declaration_lowering.spl`: added `lowered_param_default_type_v1` (settling `TupleLit` defaults with numeric casts/suffixes while keeping top-level scalar casts untyped `Any` for dynamic callers such as `k(300)`), handled suffixed numeric literals when `with_casts = true`, and added `TupleLit` + numeric-cast element support to `unannotated_const_type`.
  - `src/compiler/20.hir/hir_lowering/module_surface_declarations.spl`: added matching `_surface_default_tuple_elem_type_v1`, `_surface_const_tuple_elem_type_v1`, and `_surface_const_shape_type_v1` so owner and importer agree on the exact concrete `Tuple([...])` parameter ABI.
- **Reproducer & Prevention:**
  - `test/01_unit/compiler/hir/native_default_tuple_suffix_const_repro_spec.spl`: **2/2 PASS** (single-module & cross-module `native_modules_output` for `(10u64, 1.5)`, `(10 as i32, 1.5)`, `(10 as u64, 1.5)`, `K_PLAIN`, `K_SUFFIX`).
  - `test/01_unit/compiler/hir/native_default_tuple_suffix_const_prevention_spec.spl`: **2/2 PASS** (omitted defaults, explicit args, nested tuples, negative suffixed casts, forward-declared constants, and untouched `f_scalar_u8(300) == 301` locally and across imports).

### 3. `native_double_index_leftover_values_2026-12-31` (P2)
- **Root Cause:**
  1. `lower_unknown_index_get_v1` (`src/compiler/50.mir/_MirLoweringExpr/expr_index_return_match_v1.spl`) did not unwrap canonical `Option` handles before `rt_value_is_array` and `rt_index_get`, so `l[1][0]` on `T = [i64]?` saw the `Option.Some` enum handle and returned `nil`.
  2. `lower_unknown_index_get_v1` passed non-indexable scalars and `nil` straight to `rt_index_get`, which returned `3` (`nil`) and continued execution instead of trapping like the interpreter.
  3. The erased-collection `for` lane (`src/compiler/50.mir/_MirLoweringStmts/control_flow_loops_v1.spl`) passed erased `text` values directly to `lower_for_array_indexed`, where `rt_array_len` returned `0`.
- **Fixes:**
  - `src/compiler/50.mir/_MirLoweringExpr/expr_index_return_match_v1.spl`: in `lower_unknown_index_get_v1`, unwrap canonical `Option` handles via `option_payload_or_self` (`rt_unwrap_or_self`), trap via `emit_runtime_panic_unreachable` when `rt_value_is_nil`/`rt_value_is_int`/`rt_value_is_float`/`rt_value_is_bool` is true, and run list bounds check + `rt_index_get` on the unwrapped target.
  - `src/compiler/50.mir/_MirLoweringStmts/control_flow_loops_v1.spl`: in the erased-collection `for` lane, unwrap `Option` handles via `option_payload_or_self` and branch on `emit_rt_is_tagged_string_cond` to split tagged text via `rt_string_chars` before `lower_for_array_indexed`.
- **Reproducer & Prevention:**
  - `test/01_unit/compiler/mir/native_double_index_leftover_repro_spec.spl`: **3/3 PASS** (form 1 `[i64]?` -> `4`; form 2 int/float/`nil` stop; form 3 `for c in l[1]` -> `d-e-f-`).
  - `test/01_unit/compiler/mir/native_double_index_leftover_prevention_spec.spl`: **3/3 PASS** (optional list/text/dict reads + bounds check `exit 97` on `[i64]?`, bool/`None` trap, erased text / optional text / optional list `for` loops).

## Verification Results

### New Reproducer & Prevention Specs (6/6 PASS, 14/14 examples)
- `test/01_unit/compiler/mir/native_dict_opt_i64_pair_loop_repro_spec.spl`: **2/2 PASS**
- `test/01_unit/compiler/mir/native_dict_opt_i64_pair_loop_prevention_spec.spl`: **2/2 PASS**
- `test/01_unit/compiler/hir/native_default_tuple_suffix_const_repro_spec.spl`: **2/2 PASS**
- `test/01_unit/compiler/hir/native_default_tuple_suffix_const_prevention_spec.spl`: **2/2 PASS**
- `test/01_unit/compiler/mir/native_double_index_leftover_repro_spec.spl`: **3/3 PASS**
- `test/01_unit/compiler/mir/native_double_index_leftover_prevention_spec.spl`: **3/3 PASS**

### Existing HIR & MIR Regression Specs (4/4 PASS, 19/19 examples, 0 regressions)
- `test/01_unit/compiler/mir/list_in_list_index_spec.spl`: **7/7 PASS**
- `test/01_unit/compiler/50.mir/importer_untyped_value_spec.spl`: **5/5 PASS**
- `test/01_unit/compiler/50.mir/dict_get_optional_value_spec.spl`: **6/6 PASS**
- `test/01_unit/compiler/50.mir/dict_get_optional_value_prevention_spec.spl`: **1/1 PASS**
