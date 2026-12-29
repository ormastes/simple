# Wave 5F-17a Evidence: Generic Module Lambdas and Untyped Collection Accessors

- Date: 2026-12-29
- Lane: Wave 5F-17a
- Target branch: `origin/release/1.0.0`
- Work branch: `work/fix-gen-lambda-untyped-coll-wave5f17a-20261229`
- Base SHA (`HEAD^`): `fa19c11f293a421a94cfaac8665ec0fb82b4ad9f`
- Host: `linux_x86_64`
- Seed binary sha256: `bb5668539aaa64c751060858f82138a55f6cb5c2dfca253e6be86461ea6ed395`
- Carbon lib version check: `version_bump_required: 0` (`compiler_mir` body-only `REBUILD_LIB`)

## Bugs Moved to `verification_pending`

1. `native_untyped_module_lambda_for_generic_parameter_refused_2026-12-25`
2. `untyped_var_collection_binding_loses_identity_2026-10-10`

## Root Causes and Fixes

### 1. `native_untyped_module_lambda_for_generic_parameter_refused_2026-12-25`

- **Root cause**:
  - `src/compiler/50.mir/_MirLoweringExpr/calls_direct_invoke_v1.spl` unconditionally invoked `self.refuse_open_module_lambda_v1(...)` whenever a callee parameter mentioned a type parameter (`fn(T) -> T`), without checking whether sibling call arguments already concretely bound every `TypeParam` in the parameter list via `erased_callback_hir_bindings_for_call_v1` and `erased_callback_record_bindings_for_call`.
  - `src/compiler/50.mir/_MirLoweringExpr/calls_lambda_capture_v1.spl` (`erased_callback_hir_bindings_for_call_v1`) only inferred literal kinds when a sibling argument appeared after the callback (`ag(UP, v)`), missing local variables and struct constructor arguments whose `arg_expr.has_type_` was false.
- **Fix (body-only, `version_bump_required: 0`)**:
  - In `calls_direct_invoke_v1.spl`, before `refuse_open_module_lambda_v1`, intercept immutable untyped module `val` lambdas (`not self.lambda_bindings.has(...)`, `untyped_use_lambda_v1` is `Some`, `resolve_lambda_binding_hir_type_v1` is `None`) passed to an effect-free `Function(ep, er, [])` parameter matching arity only when every parameter slot in `ep` and the return slot `er` is each either a bare `TypeParam` concretely (non-`Any`/`Infer`/`Error`) bound in `erased_callback_hir_bindings_for_call_v1` or a concrete type containing no `TypeParam` and not `Any`/`Infer`/`Error`. Save and restore `erased_callback_record_bindings`, `erased_callback_hir_bindings`, and `outside_function_body = true` unconditionally around `lower_lambda_value_for_type(mod_lam, Some(expected_param))`. Unbound, conflicting, or compound `TypeParam` shapes (`solo(UP)`, `both(SAME, "x", 4)`, `maybe(F, 1.5)` for `fn(T) -> T?`, `mk(F, 4)` for `fn(T) -> U`) fall through to `refuse_open_module_lambda_v1` fail-closed.
  - In `calls_lambda_capture_v1.spl`, fall back to `self.enum_match_expr_type(arg_expr) ?? self.call_chain_receiver_type_v1(arg_expr, 0)` (unwrapping `Array`/`Slice` for element binders) and admit concrete non-`Any` ready types.

### 2. `untyped_var_collection_binding_loses_identity_2026-10-10`

- **Root cause (remaining two open shapes)**:
  - `src/compiler/50.mir/_MirLoweringExpr/method_calls_array_hofs_v1.spl` (`lower_array_first_or_last`) returned `None` for both unpushed empty array literals (`val b = []`, `var b = []`) and poisoned heterogeneous arrays (`inferred_array_elem_state == 2` / `Array(Error)`), and did not decode tagged runtime-value indices when invoked with an untyped index parameter (`fn grab(xs, i): xs.get(i)`).
  - `src/compiler/50.mir/_MirLoweringExpr/method_calls_resolution_v1.spl` only dispatched `.get`/`.at`/`.first`/`.last` for `local_is_runtime_array`, leaving untyped parameters (`local_is_list_element_word_v1`) to hit `unresolved method call`.
- **Fix (body-only, `version_bump_required: 0`)**:
  - In `method_calls_array_hofs_v1.spl`, distinguish `is_poisoned_array` (`inferred_array_elem_state == 2` or `HirTypeKind.Error`): for non-poisoned `local_is_runtime_array` or `local_is_list_element_word_v1` receivers, default `elem_hir_type` to `HirTypeKind.Any` (preserving tagged words without scalar shifting), while keeping poisoned heterogeneous arrays fail-closed. Decode tagged runtime-value `access_index` locals via `decode_runtime_value(..., MirType.i64())`.
  - In `method_calls_resolution_v1.spl`, add `elif self.local_is_list_element_word_v1(unresolved_receiver_local):` handling `get`/`at` (1 arg) and `first`/`last` (0 args) via `rt_value_is_array` (array branch checks `rt_value_is_int` for tagged runtime-value indices so `nil`/`bool`/`text` indices trap cleanly before delegating to `lower_array_first_or_last`; non-array `get` checks `rt_dict_scope_read_bound_v1` and `rt_dict_scope_read_owner_v1(recv, bound) > 0` before calling `rt_dict_get` + `normalize_option_handle`, else `rt_panic`; non-array `at`/`first`/`last` calls `rt_panic`), merging into an `Option<Any>` handle. When `dyn_was_plain` is true, emit a direct `rt_unwrap_or_trap(merged_result)` call into a fresh `LocalId` marked via `mark_any_word_v1` (without `option_value_locals`), avoiding leaking the boxed `RtCoreEnum*` Option handle into plain slots.
  - In `src/compiler/50.mir/array_move/boxed_number_rc_v1.spl`, register `rt_dict_scope_read_bound_v1` and `rt_dict_scope_read_owner_v1` in `BNR_NON_BOX_RETURN_FNS` and `BNR_BORROW_CALL_FNS`.

## Native LLVM AOT + C Runtime (`M_PERTURB`) Verification Results

All specs were executed sequentially via `native_program_output` / `ae_run` (compiling with this worktree's pure-Simple HIR/MIR/LLVM backend, linking against this worktree's C runtime with `mallopt(M_PERTURB, 165)`):

1. `test/01_unit/compiler/mir/untyped_module_lambda_generic_param_native_spec.spl`: `3/3 PASS` (scalars `"x"`, `val R: text`, `4`, `1.5`, local var `val s = "hi"`, polymorphic `SAME` across `text`/`i64`/`f64`/`Box(n: 7)`, `GET_N` on `Box` and `Holder`, fail-closed `solo(UP)`, conflicting `both(SAME, "x", 4)`, compound `fn(T) -> T?` `maybe(F, 1.5)`, and unbound return `fn(T) -> U` `mk(F, 4)`).
2. `test/01_unit/compiler/mir/untyped_lambda_place_type_native_spec.spl`: `15/15 PASS` (flipped `mlam_generic`, `mlam_genvalue`, `mlam_genint` pass; `mlam_bodytuple` and `mlam_bodysame` remain refused).
3. `test/01_unit/compiler/mir/untyped_empty_array_and_param_get_native_spec.spl`: `5/5 PASS` (unpushed `val b = []` / `var v = []` `.get(0)`/`.at(0)`/`.first()`/`.last()`, untyped param `grab`/`grab_at`/`head`/`tail`/`grab_a`/`show_inside` across `[i64]`/`[text]`/`[f64]`/`[]`/negative index/OOB and dicts with `42`/`0`/`false`/`""`/`3.5`/missing keys under `M_PERTURB`, plain typed slots `i64`/`text`/`f64`/`val x: i64 = xs.get(0)` plus empty-array trap, non-int `nil`/`true`/`false`/`"a"` index traps, and non-collection `grab(42, 0)` / `head(42)` exiting non-zero cleanly).
4. `test/01_unit/compiler/mir/untyped_var_empty_array_push_get_native_repro_spec.spl`: `1/1 PASS`.
5. `test/01_unit/compiler/mir/untyped_var_empty_array_push_get_native_prevention_spec.spl`: `2/2 PASS` (confirming heterogeneous `var c = []; c.push(1); c.push("x"); c.get(0)` remains fail-closed).

## Stage-2 Rebuild Verification Blockers

Both shards remain `verification_pending` (not `closed`) until a Stage-2 pure-Simple compiler is rebuilt from this tip commit and re-verifies:
- `native_untyped_module_lambda_for_generic_parameter_refused_2026-12-25`: Stage-2 native build of `untyped_module_lambda_generic_param_native_spec.spl` and `untyped_lambda_place_type_native_spec.spl`.
- `untyped_var_collection_binding_loses_identity_2026-10-10`: Stage-2 native build of `test/fixtures/bootstrap/stage2_micro/diff_untyped_var_collection/main.spl` (`crit_fixture_native`) and `untyped_empty_array_and_param_get_native_spec.spl`.
