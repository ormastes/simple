# Wave 5F-14a Evidence: Result Payload Record Guard + Generic Narrow Scalar with Unsuffixed Literal

Date: 2026-12-29
Branch: `work/fix-result-rec-and-u8-nil-wave5f14a-20261229`
Base: `origin/release/1.0.0`
Base SHA: `105da144fbeea7d3f7f31283b47de0e0dec37fda`
Host: `linux_x86_64`
Seed binary: `fresh-seed-bin/simple`
Carbon library version bump: `version_bump_required: 0` (body-only / private top-level helper edits only)

## Summary of Fixes

### 1. `native_result_of_another_record_through_field_list_arg_return_2026-12-25` (Memory Safety / Type Confusion, P2)

Root cause:
- `check_result_slot_payload_records` and `check_result_payload_record_in` existed in `src/compiler/50.mir/_MirLoweringStmts/arm_joins_v1.spl` and were wired for variable reassignments, field assignments, dict values, and array elements, but were missing on explicit returns, implicit tail returns, direct and method call arguments, typed/untyped `if`/`elif`/`match` Result arm joins, typed `let` initializers, and untyped `var` reassignments.
- Additionally, `assignments_v1.spl` cleared `local_hir_type` when reassigning an untyped `Ok(...)`/`Err(...)` constructor to a `Result`-typed variable (such as `var a = behind_any()`), losing its declared `Result<i64, any>` guard on subsequent assignments.

Changes (body-only inside existing `impl MirLowering` methods):
- `src/compiler/50.mir/_MirLoweringExpr/expr_index_return_match_v1.spl` (`lower_return_expr_impl_v1`): wired `check_result_slot_payload_records(result, found_return, "Result return", rv.span)`.
- `src/compiler/50.mir/_MirLowering/function_lowering.spl` (implicit tail return): wired `check_result_slot_payload_records(tail_local, tail_plain_expected, "Result return", ...)`.
- `src/compiler/50.mir/_MirLoweringStmts/call_args_v1.spl` (`lower_method_call_arg`): wired `check_result_slot_payload_records(arg_local, declared_param_type, "Result argument", arg.span)`.
- `src/compiler/50.mir/_MirLoweringExpr/calls_direct_invoke_v1.spl` (`lower_call`): wired `check_result_slot_payload_records(arg_local, declared_param_type, "Result argument", arg_value.span)`.
- `src/compiler/50.mir/_MirLoweringStmts/arm_joins_v1.spl`:
  - `check_result_slot_payload_records`: also inspects `find_local_hir_type(value.id)` when `value` is a typed `Result(val_ok, val_err)` and untyped ctor payload maps are absent.
  - `remember_all_untyped_result_ctor_join` and `remember_merged_result_ctor_arm_type`: fail closed via `check_result_payload_record_in` / `check_result_slot_payload_records` when two concrete record payloads disagree on Ok or Err, gated on `allow_untyped_ctor_join` so expected `Result<T, Trait>` / `Result<T, any>` match joins are checked against their declared expected type rather than arm-0's concrete type.
  - `check_result_var_payload_records`: falls back to local `Result` HIR type or untyped Ok/Err ctor payload maps when the symbol has no settled declared type (while settled trait/`any`/optional/enum Result declarations remain exempt because `payload_record_name` returns empty text).
- `src/compiler/50.mir/_MirLoweringStmts/assignments_v1.spl`: preserves an existing `Result(_, _)` `local_hir_type` when reassigning an untyped Result constructor so `var a = behind_any()` keeps its `Result<i64, any>` type across `a = Err(A(..)); a = Err(B(..))`.
- `src/compiler/50.mir/_MirLoweringExpr/array_accessor_plain_v1.spl` (`lower_assigned_value_v1`), `src/compiler/50.mir/_MirLowering/function_lowering.spl` (`lower_block_expected`), and `src/compiler/50.mir/_MirLoweringStmts/typed_slots_v1.spl` (`lower_expr_for_slot`, `array_literal_for_slot_v1`): forward declared `Result<T, E>` target types into `if` assignments, desugared `HirExprKind.Block` text/tuple-pattern matches, and `Dict<K, Result<T, E>>` literals so `Result<T, Trait>` / `Result<T, any>` contexts never drop their expected slot.
- `src/compiler/50.mir/_MirLoweringStmts/control_flow_loops_v1.spl`, `src/compiler/50.mir/_MirLoweringExpr/switch_enum_match_flat_v1.spl`, `src/compiler/50.mir/mir_lowering_stmts.spl` (rebound `val let_res_type: HirType = type_` before call), `src/compiler/50.mir/_MirLoweringExpr/calls_lambda_lift_v1.spl`, `src/compiler/50.mir/_MirLoweringExpr/switch_try_construct_v1.spl`, and `src/compiler/50.mir/_MirLoweringExpr/method_calls_collection_literals_v1.spl`: check Result branch arms under expected `Result` slots, typed `let` initializers, typed closure tail returns, struct/class literal field initializers, and typed array/dict/tuple literal elements.

Pre-fix reproduction vs post-fix verification:
- Before fix: `result_payload_record_return_arg_join_native_spec.spl` failed 15/15 bad-record cases (silently compiling and printing raw heap pointer addresses such as `err:93987965779985`, `ok:95131853082641`, `err:108498807750673`, `err:99727841435665`, `100422735175697`).
- After fix: `result_payload_record_return_arg_join_native_spec.spl` passed 20/20 (all refusal cases — explicit/tail returns, direct/method/named args, typed/untyped branches, untyped vars, struct/list/dict literals, and typed closure returns — fail closed at MIR lowering with exact diagnostics; all valid trait, `any`, enum, optional, generic, match-arm, if-assign, text-pattern match, and matching concrete record cases compile and execute cleanly under LLVM IR + C runtime with `M_PERTURB`).

### 2. `native_u8_argument_with_plain_literal_beside_nil_times_eight_2026-12-24` (Silent Wrong Value `3 << 3 = 24`, P2)

Root cause:
- In `src/compiler/50.mir/_MirLoweringExpr/calls_erased_payload_v1.spl` (`remember_erased_scalar_call_result` and `decode_erased_scalar_call_payload`), `pick(b: 9, a: v, n: "a")` with `v: u8 = 3` saw unsuffixed literal `9` as `Int(64, true)` and `v` as `Int(8, false)`, failed `hir_types_equal(prior, scalar)`, and returned without recording `erased_scalar_result_types[result.id]`. Downstream `ensure_option_handle` then wrapped the still-tagged RuntimeValue `24` (`3 << 3`) as `Some(24)`.
- Sibling helper `generic_call_option_payload_v1` in `src/compiler/50.mir/_MirLoweringExpr/array_accessor_plain_v1.spl` bailed on named arguments (`given.has_name`) instead of resolving via `named_call_slots_v1`, and also bailed on unsuffixed-literal vs concrete-scalar mismatch.
- `decode_erased_user_enum_call_payload_v1` in `src/compiler/50.mir/_MirLoweringExpr/enum_constructor_payload.spl` shared the same literal unification gap.

Changes (body-only + private top-level `fn` helpers outside `impl` blocks):
- `src/compiler/50.mir/_MirLoweringExpr/calls_erased_payload_v1.spl`: added private helpers `_cep_is_unsuffixed_float_lit_v1`, `_cep_unsuffixed_int_fits_v1`, `_cep_unsuffixed_float_fits_v1` and bidirectional unsuffixed int/float literal unification in `remember_erased_scalar_call_result` and `decode_erased_scalar_call_payload` (tracking min/max across all unsuffixed int literals so signed/unsigned range and sign constraints are enforced, e.g. `-1` does not coerce to `u8`, while `9` unifies with `u8`/`u16`/`i32` and `1.5` unifies with `f32`, and genuine concrete mismatches still bail).
- `src/compiler/50.mir/_MirLoweringExpr/array_accessor_plain_v1.spl`: resolved named args in `generic_call_option_payload_v1` via `named_call_slots_v1` and added private top-level literal unification helpers (`_arr_unsuffixed_int_lit_value_v1`, `_arr_is_unsuffixed_float_lit_v1`, `_arr_unsuffixed_int_fits_v1`, `_arr_unsuffixed_float_fits_v1`).
- `src/compiler/50.mir/_MirLoweringExpr/enum_constructor_payload.spl`: applied the same private literal unification helpers in `decode_erased_user_enum_call_payload_v1`.

Pre-fix reproduction vs post-fix verification:
- Before fix: `generic_u8_literal_beside_nil_native_spec.spl` printed `24`, `72`, `24`, `24`, `24`, `24` instead of `3`, `9`, `3`, `3`, `3`, `3` and `2400`, `56`, `-8`, `f32-bad` instead of `300`, `7`, `-1`, `f32-ok`.
- After fix: `generic_u8_literal_beside_nil_native_spec.spl` passed 6/6 end-to-end via LLVM IR + C runtime (`M_PERTURB`), covering typed and untyped `if ... else: nil`, both argument orders `(9, v)` and `(v, 9)`, named and positional calls, `u8`/`u16`/`i32`/`f32`, negative literals (`-1` with `i32` vs not falsely coercing `-1` to `u8`), and `mk<T>(a: T, b: T, first: bool) -> T?` inside optional joins and array literals.

## Verification Matrix (Linux x86_64, `fresh-seed-bin/simple`, `MemoryMax=5G`, `TasksMax=256`)

- `test/01_unit/compiler/mir/result_payload_record_return_arg_join_native_spec.spl`: 20/20 PASS (new reproducer + prevention)
- `test/01_unit/compiler/mir/generic_u8_literal_beside_nil_native_spec.spl`: 6/6 PASS (new reproducer + prevention)
- `test/01_unit/compiler/mir/result_slot_payload_record_native_spec.spl`: 7/7 PASS (regression)
- `test/01_unit/compiler/mir/result_var_payload_record_native_spec.spl`: 6/6 PASS (regression)
- `test/01_unit/compiler/mir/generic_call_result_payload_type_spec.spl`: 7/7 PASS (regression)
- `test/01_unit/compiler/mir/absent_small_optional_native_spec.spl`: 4/4 PASS (regression)
- `test/01_unit/compiler/mir/generic_coalesce_chain_native_spec.spl`: 5/5 PASS (regression)

Total: 55/55 PASS across 7 MIR/native specs.

## Tracking Status

Both bug shards transition `open -> verification_pending` with `blk_stage2_tip_rebuild_*` blockers pending the next admitted Stage-2 tip native compiler rebuild incorporating these Pure-Simple MIR source edits.
