# Wave C Lane 2 — Native Struct Update Copy & Bounded Generic Function Value Adapter (2026-12-31)

- **Base commit:** `53747865f2` (`origin/release/1.0.0`)
- **Host:** `linux_x86_64` (`amd-192gb`), bootstrap seed `sha256=c41163d8f6864c2dcfb255ee008e59f89ed7e51c43a4c7ac208922883bf521a9`

## 1. P1 `native_struct_update_shares_nested_struct_2026-12-31` (`open -> verification_pending`)
- **Root Cause:** Spread field lowering in `src/compiler/50.mir/_MirLoweringExpr/switch_try_construct_v1.spl` copied the raw field word out of `spread_local` without materializing a value copy of inherited nested value structs, optional value structs, or array/dict fields.
- **Fix:** Refined `spread_field_type` from `spread_instance_field_type_v1` prior to `emit_get_field`, resolved generic field types via `generic_instance_field_hir_arg` / `construct_bindings`, and copied inherited value structs via `maybe_copy_struct_value(..., copy_chain=[struct_name])`, optional value structs via `copy_optional_struct_handle_v1`, and arrays/slices/dicts via `m6_deep_clone_struct_field_value_v1`, while leaving class fields reference-shared and avoiding self-recursive tree blowup.
- **Specs:**
  - `test/01_unit/compiler/mir/native_struct_update_nested_copy_repro_spec.spl`: **1/1 PASS** (`plain=1.5:9.5 gen_infer=1.5:9.5 gen_decl=1.5:9.5 copy=1.5:6.5 ctor=1.5:5.5`)
  - `test/01_unit/compiler/mir/native_struct_update_nested_copy_prevention_spec.spl`: **1/1 PASS** (`leaf=10:99 mxs=1:88 nums=3:77 opt=20:66 cls=55:55`)

## 2. P1 `native_bounded_generic_function_value_crash_2026-12-31` (`open -> verification_pending`)
- **Root Cause:** `adapt_any_param_callable_arg_v1` and `adapt_erased_typeparam_callable_arg_v1` in `src/compiler/50.mir/_MirLoweringExpr/calls_lambda_lift_v1.spl` did not trigger direct-call adapter synthesis when a callee parameter has a native trait object ABI (`native_trait_value_type`, including trait-bounded generics rewritten via `native_bounded_param_types`) and the function-value slot expects a concrete non-trait parameter (`fn(Sq) -> f64`).
- **Fix:** Set `needs_adapt = true` in both helpers when `native_trait_value_type(actual_params[pi])` and `not native_trait_value_type(expected_params[pi])`, so the synthesized direct-call adapter coerces the concrete argument into the trait object before invoking the callee.
- **Specs:**
  - `test/01_unit/compiler/50.mir/bounded_generic_fn_value_repro_spec.spl`: **2/2 PASS** (same-module `12.25` + imported with no direct call `12.25`)
  - `test/01_unit/compiler/50.mir/bounded_generic_fn_value_prevention_spec.spl`: **1/1 PASS** (`sq=6.25 rect=13.5 cb=16.0 trait=9.0 field=11.0 tag=22`)
