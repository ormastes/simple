# Wave 5F-20 Evidence: Rust Seed unwrap_or_else, Presence Test in Bool Slots, and Module Alias Static Call Refusal

**Date:** 2026-12-30
**Base SHA:** `9db1a1bb850ad7814e22f879ed5f4d90c22d82a3` (`origin/release/1.0.0`, short `9db1a1bb85`)
**Platform:** `linux-x86_64`
**Rebuilt Seed Artifact Digest (SHA-256):** `682a107d3f72a2418dcf4d2fe0b16a28e75fd9f7bbfda0dfeb7edc30af552487` (`src/compiler_rust/target/release/simple`, built with `--features llvm`)
**Old Seed Baseline:** `/home/yoon/dev/simple/bin/local/simple` (rev `15d84798375d50be23a904e96259a18b2387fc53`, sha256 `ce16b73b857f02443b63caf7b4c96ea62c346f1f28e536a907b05ecbe4ba32a1`)
**Bugs Closed:**
1. `seed_jit_unwrap_or_else_not_found_2026-12-24` (P2)
2. `seed_presence_test_of_false_or_zero_in_bool_slot_2026-12-24` (P2)
3. `seed_llvm_module_alias_static_call_wrong_value_2026-12-23` (P2)

---

## Bug 1: `seed_jit_unwrap_or_else_not_found_2026-12-24`

### Root Cause
1. No `rt_unwrap_or_else` runtime helper existed in either the Rust runtime (`src/compiler_rust/runtime/src/value/objects.rs`) or the C runtime (`src/runtime/runtime_native.c`), nor in `RUNTIME_SYMBOL_NAMES`, `runtime_sffi.rs`, `elf_utils.rs`, or `common_backend.rs`.
2. Cranelift codegen (`src/compiler_rust/compiler/src/codegen/instr/closures_structs.rs`) and LLVM codegen (`emitter.rs`, `functions.rs`, `functions/calls.rs`) mapped `"unwrap_or"` to `rt_unwrap_or_value` but omitted `"unwrap_or_else"` from both `is_enum_helper_method_name` / `enum_helper_payload_qualifier` and the runtime dispatch tables, causing JIT execution to fail with `Runtime error: Function 'unwrap_or_else' not found` (exit 70).
3. HIR lowering (`src/compiler_rust/compiler/src/hir/lower/expr/mod.rs`) did not infer unwrapped payload return types, scalar unboxing (`rt_unwrap_or_self`), `f64?` precision preservation, `Result<T, E>` error parameter typing, or `scalar_accessor_as_optional` wrapping for `"unwrap_or_else"`.

### Fix
1. Implemented dual-lane `rt_unwrap_or_else(value, closure)` in `src/compiler_rust/runtime/src/value/objects.rs` and `src/runtime/runtime_native.c` (+ `src/runtime/runtime.h`, `config/api/api_group_overrides.sdn`, `config/api/api_registry.sdn`): returns the payload of present `Option.Some`, `Result.Ok`, or flat-nullable values (including `0`, `false`, `""`) lazily without invoking `closure`; invokes `closure()` on `nil`/`Option.None` and `closure(err)` on `Result.Err(err)`; leaves arbitrary user enums unchanged.
2. Registered `rt_unwrap_or_else` across `runtime/src/value/mod.rs`, `common/src/runtime_symbols.rs`, `compiler/src/elf_utils.rs`, `compiler/src/codegen/runtime_sffi.rs`, and `compiler/src/codegen/common_backend.rs`.
3. Wired `"unwrap_or_else"` into `closures_structs.rs`, `llvm/emitter.rs`, `llvm/functions.rs`, `llvm/functions/calls.rs` (including `qualified_runtime_arity`), `pipeline/native_project/mangle.rs`, `mir/lower/lowering_core.rs` (including `expr_is_fresh_wrapped_call`), `mir/lower/lowering_expr_method.rs`, `mir/lower/returned_struct_free.rs`, `mir/lower/stored_array_copy.rs` (all 4 M6 container/struct alias-copy sites), and `hir/lower/expr/mod.rs` (payload return typing, scalar unboxing, `f64?` precision preservation, `Result` closure error-param typing, and `scalar_accessor_as_optional`).

### Verification (RED -> GREEN)
- **Old seed (RED):**
  - `test/fixtures/repro/rel100_c21f/seed_jit_unwrap_or_else.spl` JIT (`SIMPLE_JIT_STRICT=1`): `Runtime error: Function 'unwrap_or_else' not found`, `EXIT=70`; interpreter: `3 9`.
  - `test/01_unit/bugs/seed_jit_unwrap_or_else_repro_spec.spl` JIT: `Runtime error: Function 'unwrap_or_else' not found`, `0 passed, 1 failed`.
  - `test/01_unit/bugs/seed_jit_unwrap_or_else_prevention_spec.spl` JIT: `outcome=ERROR reason=child-died-by-signal`.
- **Rebuilt seed `682a107d3f72a2418dcf4d2fe0b16a28e75fd9f7bbfda0dfeb7edc30af552487` (GREEN):**
  - `test/fixtures/repro/rel100_c21f/seed_jit_unwrap_or_else.spl`: JIT `3 9` (`RC=0`), interpreter `3 9` (`RC=0`).
  - `test/01_unit/bugs/seed_jit_unwrap_or_else_repro_spec.spl`: JIT `2/2 PASS`, interpreter `2/2 PASS`.
  - `test/01_unit/bugs/seed_jit_unwrap_or_else_prevention_spec.spl`: JIT `4/4 PASS`, interpreter `4/4 PASS` (including M6 value-isolation on unwrapped structs and arrays and nested `Option<BoxedPair?>`).
  - Rust unit tests: `test_unwrap_or_else_lazy_option_result_and_user_enum` PASS; `llvm_unwrap_family_routes_to_the_flat_nullable_aware_helpers` PASS.

### Specs
- Reproducer: `test/01_unit/bugs/seed_jit_unwrap_or_else_repro_spec.spl`
- Prevention: `test/01_unit/bugs/seed_jit_unwrap_or_else_prevention_spec.spl`

---

## Bug 2: `seed_presence_test_of_false_or_zero_in_bool_slot_2026-12-24`

### Root Cause
1. In value position, `expr.?` (`Expr::ExistsCheck`) returns the `T?` payload-or-nil unless the surrounding `bool`-declared place propagates `expected_target_type = bool`.
2. While Wave 2C-6 fixed basic `let`/free-fn/instance-method/struct-field bool slots, six remaining bool-slot paths still dropped `bool` expected target type on `origin/release/1.0.0`:
   - HIR static method calls (`hir/lower/expr/simd.rs`, `lower_static_method_call`, positional and named args)
   - HIR qualified module alias calls (`hir/lower/expr/mod.rs`)
   - HIR trait receiver method calls (`hir/lower/expr/mod.rs`, `method_bool_targets` when receiver is erased to `ANY`)
   - Interpreter static method calls (`interpreter_method/special/objects.rs` evaluated arguments via `evaluate_arguments_with_places` before collecting static candidates)
   - Interpreter field reassignments (`interpreter/node_exec.rs` `Expr::FieldAccess` evaluated RHS without pushing `resolve_assign_slot_type`)
   - Interpreter overload selection helper `presence_selection_values` (`interpreter_call/mod.rs:1661`) preserved `Value::Bool(false)` instead of `Value::Bool(true)` for present `bool?` operands.

### Fix
1. Propagated `TypeId::BOOL` expected target type in HIR via shared `bool_arg_targets_from_rows` (with mixed named+positional slot alignment skipping slots claimed by named arguments):
   - Static method calls in `hir/lower/expr/simd.rs`
   - Qualified module calls in `hir/lower/expr/mod.rs` (`qualified_bool_arg_targets`, pairing `type_names`, `opt_slots`, and `param_names` from the exact matching key so imported `bool?` parameters stay optional)
   - Concrete instance and exact trait receiver calls in `hir/lower/expr/mod.rs` (`method_bool_targets_for_call`: concrete class receivers consult only their own signature and never fall back to trait scans; trait receivers consult only their exact declaring trait via `trait_dispatch_owner`/`type_name_hint`/struct field declared type; plain `any` receivers are left untouched).
2. Added `evaluate_arguments_with_places_for_candidates` (with `.filter(...).nth(positional_idx)` mixed named+positional alignment) in `interpreter_call/core/function_exec.rs` and wired it into both class and impl static-method dispatch in `interpreter_method/special/objects.rs`.
3. Pushed `expected_target_type` for `FastParamTy::Bool` parameters in `interpreter_call/core/fast_fn.rs`, pushed `resolve_assign_slot_type` for plain `Expr::FieldAccess` assignments in `interpreter/node_exec.rs`, and mapped `(Expr::ExistsCheck(_), Value::Bool(_))` to `Value::Bool(true)` in `presence_selection_values` (`interpreter_call/mod.rs`).

### Verification (RED -> GREEN)
- **Old seed (RED):**
  - `test/fixtures/repro/rel100_c21f/seed_presence_test_in_bool_slot.spl` JIT: printed `<special:19> false error false false false` and `false false`; interpreter: printed `got=false ...`, `false true false false true false`, `false true`.
  - `test/01_unit/bugs/seed_presence_test_bool_slot_repro_spec.spl`: JIT `0/1 FAIL`, interpreter `0/1 FAIL`.
  - `test/01_unit/bugs/seed_presence_test_bool_slot_prevention_spec.spl`: JIT `1/3 (2 FAIL)`, interpreter `1/3 (2 FAIL)`.
- **Rebuilt seed `682a107d3f72a2418dcf4d2fe0b16a28e75fd9f7bbfda0dfeb7edc30af552487` (GREEN):**
  - `test/fixtures/repro/rel100_c21f/seed_presence_test_in_bool_slot.spl`: JIT and interpreter both print `got=true got=true got=false got=true` / `true true false true true false` / `true true` (`RC=0`).
  - `test/01_unit/bugs/seed_presence_test_bool_slot_repro_spec.spl`: JIT `1/1 PASS`, interpreter `1/1 PASS`.
  - `test/01_unit/bugs/seed_presence_test_bool_slot_prevention_spec.spl`: JIT `3/3 PASS`, interpreter `3/3 PASS` (including `OptSink` concrete & `any` receiver isolation, `fast_fn` `take_bool_ret_bool`, mixed named+positional args, and imported `bool?` vs `bool` params).
  - Existing `seed_dotq_in_bool_place_repro_spec.spl` (`2/2`) and `seed_dotq_in_bool_place_prevention_spec.spl` (`5/5`): JIT and interpreter ALL PASS.

### Specs
- Reproducer: `test/01_unit/bugs/seed_presence_test_bool_slot_repro_spec.spl`
- Prevention: `test/01_unit/bugs/seed_presence_test_bool_slot_prevention_spec.spl`

---

## Bug 3: `seed_llvm_module_alias_static_call_wrong_value_2026-12-23`

### Root Cause
Commit `4fd96710bf2` repaired the plain `alias.Type.static_fn(...)` path in `src/compiler_rust/compiler/src/hir/lower/expr/mod.rs:2608-2632`, but `vpclean-r2a` reopened the shard on 2026-12-24 because line 2617 used `if let Ok(Some(struct_ty)) = self.qualified_import_constructor_type(...)`, swallowing the `Err` refusal when bare `Type` already named another class in the module and falling back to the broken `MethodCallStatic` path (which hands the receiver word as the first argument on LLVM without any error).

### Fix
1. Changed `hir/lower/expr/mod.rs:2617` from `if let Ok(Some(struct_ty))` to `if let Some(struct_ty) = self.qualified_import_constructor_type(ns, &target, inner_field)?` so shadowed `alias.Type.static_fn(...)` calls are refused with the same diagnostic as `alias.Type(...)`, while non-type module members (`Ok(None)`) continue down the normal path untouched.
2. Added Rust unit test `native_module_alias_static_call_refuses_shadowed_bare_name` beside `native_module_alias_static_call_lowers_as_a_plain_call` in `src/compiler_rust/compiler/src/pipeline/native_project/tests.rs`.

### Verification (RED -> GREEN)
- **Rust unit tests (`cargo test -p simple-compiler --lib --features llvm -- native_module_alias_`):**
  - `native_module_alias_static_call_lowers_as_a_plain_call`: PASS
  - `native_module_alias_static_call_refuses_shadowed_bare_name`: PASS
  - `native_module_alias_constructor_lowers_to_struct_init`: PASS
  - `native_module_alias_constructor_never_rebinds_a_bare_name`: PASS
- **Rebuilt seed `682a107d3f72a2418dcf4d2fe0b16a28e75fd9f7bbfda0dfeb7edc30af552487` (with `--features llvm`, `SIMPLE_NATIVE_BUILD_RUST=1`):**
  - `test/01_unit/bugs/seed_llvm_module_alias_static_call_repro_spec.spl`: `2/2 PASS` (`5` on both `--backend cranelift` and `--backend llvm` for both `use shapes as dg; dg.TimeState.make(5)` and `use shapes.{TimeState}; TimeState.make(5)`).
  - `test/01_unit/bugs/seed_llvm_module_alias_static_call_prevention_spec.spl`: `2/2 PASS` (refuses shadowed `dg.TimeState.make(5)` with `already names another type` on both `--backend cranelift` and `--backend llvm`).
  - Existing `seed_module_alias_constructor_spec.spl` (`1/1`) and `seed_module_alias_constructor_prevention_spec.spl` (`2/2`): PASS.

### Specs
- Reproducer: `test/01_unit/bugs/seed_llvm_module_alias_static_call_repro_spec.spl`
- Prevention: `test/01_unit/bugs/seed_llvm_module_alias_static_call_prevention_spec.spl`
