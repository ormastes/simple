# Wave C Lane 3 Evidence — `native_generic_optional_field_from_param_word_2026-12-31` (P1)

- **Date:** 2026-12-31
- **Lane:** `rel100-wC-lane3` (`work/rel100-wC-lane3-generic-opt-field`)
- **Base commit:** `911c5a8095` (`origin/release/1.0.0`)
- **Host / Seed:** `linux_x86_64`, Rust seed `sha256=c41163d8f6864c2dcfb255ee008e59f89ed7e51c43a4c7ac208922883bf521a9` lowering this tree's pure-Simple `src/compiler/` to LLVM IR and executing native ELF binaries via `native_program_output`
- **Status transition:** `open -> verification_pending` (awaiting Wave B+C Phase 2 admitted Stage-2 LLVM rebuild + live verification before final closure)

## Root Cause & Fix Summary

1. **Uniform erased `Optional(TypeParam)` field representation (`T?` on non-class-erased generic structs/classes):**
   - `src/compiler/50.mir/_MirLoweringExpr/switch_option_handles_v1.spl`: added `encode_option_handle_for_erased_param_field_v1` to encode concrete scalar/text `Some(v)` payloads into tagged RuntimeValue words matching generic `Some(v)` stores.
   - `src/compiler/50.mir/_MirLoweringExpr/switch_try_construct_v1.spl` and `src/compiler/50.mir/_MirLoweringStmts/assignments_v1.spl`: call `encode_option_handle_for_erased_param_field_v1` when concrete `Some(x)` is written into a `T?` field of a non-class-erased generic struct/class (`Stack(items: [], top: Some(11))`, `si.top = Some(22)`, `Holder(top: Some(4.75))`).
   - `src/compiler/50.mir/_MirLoweringExpr/expr_dispatch.spl`: when reading a `T?` field off a concrete instance (`St<f64>.top`, `SoloSt<i64>.top`, `BoxOpt<i64>.top`, `Holder<f64>.top`), decode the erased Option handle via `decode_erased_option_handle_for_target_v1`.
2. **Generic function & method `-> T?` return decoding:**
   - `src/compiler/50.mir/_MirLoweringExpr/calls_erased_payload_v1.spl`: bind `T` from non-class-erased generic struct/class parameters in `decode_erased_scalar_call_payload` (`fn read_holder<T>(h: Holder<T>) -> T?: h.top`).
   - `src/compiler/50.mir/_MirLoweringExpr/expr_call_return_v1.spl`: decode `Optional(TypeParam)` returns from non-class-erased generic methods (`Stack<i64>.peek() -> T?`) inside `decode_erased_dict_result_v1` (single decode path, preserving `Cell<T>` / `G<T>` without double-decoding) and `finish_erased_generic_method_call_v1`.
3. **Generic struct update `BoxOpt(..b, top: Some(v))` & interpolation:**
   - `src/compiler/50.mir/_MirLoweringExpr/generic_method_result_args_v1.spl` and `src/compiler/50.mir/_MirLoweringStmts/arm_joins_v1.spl`: preserve concrete generic struct `let` annotations (`val bo: BoxOpt<i64> = upd_opt(...)`) over uninstantiated `BoxOpt<T>` return types.
   - `src/compiler/50.mir/_MirLoweringExpr/expr_string_interp_v1.spl`: render erased `Optional(TypeParam)` values in string interpolation (`{bo_u.top}`) via `inner_kind = 7` (same tagged RuntimeValue path as `Any?`) when not inside a class-erased container method.
4. **Optional type argument stored in a bare `T` field (`T = f64?` / `i64?` in `fn mk<T>(a: T) -> W<T>: W(v: a)`):**
   - `src/compiler/50.mir/_MirLoweringExpr/calls_erased_payload_v1.spl`: allow `infer_erased_call_result_instance` to instantiate `Named` generic structs with only bare-`T` fields (`W<f64?>`, `W<i64?>`) for flat-optional arguments passed through `scalar_option_word_v1`.
   - `src/compiler/50.mir/_MirLoweringExpr/expr_dispatch.spl`: load bare-`T` fields instantiated to scalar `Optional` as `i64` words and normalize via `normalize_flat_rv_optional_handle` (handles both canonical handles from `W(v: opt)` and flat tagged RuntimeValue words from `mk(opt)`).

## Verification Results

### New Reproducer & Prevention Specs (2/2 PASS)
- `test/01_unit/compiler/mir/native_generic_optional_field_repro_spec.spl`: **1/1 PASS**
  - Output: `sf=9.5 si=9 sbig=1000000000000 st=hi solof=9.5 soloi=9 wf=3.25 wn=-1.0 wi=17 bo=42 bof=2.5 bot=ok interp=42 unann=55`
- `test/01_unit/compiler/mir/native_generic_optional_field_prevention_spec.spl`: **1/1 PASS**
  - Output: `p=11,22,22,33,-9 f=4.75,4.75,8.25 b=true s=77`

### Generic Struct / Class / Option / Tuple MIR Regression Matrix (15/15 PASS, 62/62 examples)
- `generic_struct_field_word_spec.spl`: 14/14 PASS
- `generic_class_field_word_repro_spec.spl`: 1/1 PASS
- `generic_class_field_word_prevention_spec.spl`: 3/3 PASS
- `generic_call_result_payload_type_spec.spl`: 7/7 PASS
- `native_generic_payload_encoding_spec.spl`: 20/20 PASS
- `generic_tuple_result_native_repro_spec.spl`: 1/1 PASS
- `generic_tuple_result_native_prevention_spec.spl`: 2/2 PASS
- `generic_tuple_other_results_native_repro_spec.spl`: 1/1 PASS
- `generic_tuple_other_results_native_prevention_spec.spl`: 6/6 PASS
- `generic_array_option_native_repro_spec.spl`: 1/1 PASS
- `nested_optional_generic_struct_match_mir_spec.spl`: 2/2 PASS
- `native_generic_class_local_of_field_repro_spec.spl`: 1/1 PASS
- `native_generic_class_local_of_field_prevention_spec.spl`: 1/1 PASS
- `native_generic_class_u64_value_repro_spec.spl`: 1/1 PASS
- `native_generic_class_u64_value_prevention_spec.spl`: 1/1 PASS
