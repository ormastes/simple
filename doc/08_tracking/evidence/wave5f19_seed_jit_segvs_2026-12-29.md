# Wave 5F-19 Evidence: 2 Open P1 Rust-Seed JIT SIGSEGV Fixes

- **Date:** 2026-12-30
- **Environment:** `linux-x86_64`
- **Base SHA (`origin/release/1.0.0`):** `a095cee527da7ca8bb106fa3029c1fb9ac0b2235` (`a095cee527`)
- **Rebuilt Rust seed binary:** `/home/yoon/dev/wt-wave5f19-p1-seed-jit-segvs/src/compiler_rust/target/debug/simple`
- **Rebuilt seed SHA-256:** `1b3a05de7b516af4a78626785a29d54833528ec2b86a29c441492aac99739e94`
- **Old seed baseline:** `/home/yoon/dev/simple/bin/simple`

---

## Bug 1: `seed_jit_concat_of_reversed_class_list_crashes_2026-12-30` (P1)

### Root Cause
In `test/fixtures/repro/boot_seed/class_list_concat_reversed_jit_crash.spl`, `flat = flat + ring(3).reverse()` crashed with `SIGSEGV` (exit 139) under the Rust seed Cranelift JIT while printing `3 2.0` in interpreter mode:
1. `try_lower_builtin_method_call` in `src/compiler_rust/compiler/src/hir/lower/expr/mod.rs` omitted `"reverse" | "rev"` from the `HirType::Array` result-type arm (`"copy" | "clone" | "unique" | "sorted" | "sort" | "reversed" => Some(receiver.ty)`), and omitted `"reverse"` from the `HirType::String` arm. As a result, `ring(3).reverse()` was typed `TypeId::ANY` instead of `[P]`.
2. In `src/compiler_rust/compiler/src/mir/lower/lowering_expr_ops.rs`, `is_array_add` required both operands to be statically typed `HirType::Array`. Because `flat` had type `[P]` and `ring(3).reverse()` had type `TypeId::ANY`, `flat + ring(3).reverse()` fell through to raw integer `MirInst::BinOp { op: BinOp::Add }`, adding two heap pointers and dereferencing the garbage address on `.len()` / `[0].x` (SIGSEGV).
3. As defense-in-depth, `rt_any_add` in `src/compiler_rust/runtime/src/value/collections.rs` had no `HeapObjectType::Array` arm, so `any + any` or mixed `Array + any` / `any + Array` could also fall through to integer addition on heap pointers.
4. `module_pass.rs` (`infer_module_global_array_type`), `body.rs` (receiver-polymorphic `rt_reverse_mut`), and `closures_structs.rs` (`builtin_method_result_type`) also lacked `"reverse" | "rev" | "sort"` / `"rt_reverse_mut"` entries.

### Fix
1. `src/compiler_rust/compiler/src/hir/lower/expr/mod.rs`: added `"reverse" | "rev"` to the `HirType::Array` arm and `"reverse"` to the `HirType::String` arm of `try_lower_builtin_method_call` (keeping mutating `rt_reverse_mut` vs copying `rt_reverse`/`rt_array_reversed` dispatch intact).
2. `src/compiler_rust/compiler/src/hir/lower/module_lowering/module_pass.rs`: added `"reverse" | "rev" | "sort"` to `infer_module_global_array_type`.
3. `src/compiler_rust/compiler/src/codegen/instr/body.rs` and `closures_structs.rs`: added `"rt_reverse_mut"` to the receiver-polymorphic string type propagator in `body.rs` and `"reverse" | "rev" | "reversed"` to the receiver-gated text arm in `builtin_method_result_type`.
4. `src/compiler_rust/compiler/src/mir/lower/lowering_expr_ops.rs`: split `left_is_array` / `right_is_array` and routed mixed `(left_is_array && right.ty == TypeId::ANY) || (left.ty == TypeId::ANY && right_is_array)` to `emit_any_helper_releasing("rt_any_add", ...)`.
5. `src/compiler_rust/runtime/src/value/collections.rs`: added `HeapObjectType::Array` + `HeapObjectType::Array` dispatch to `rt_array_concat` in `rt_any_add`.

### Verification (RED -> GREEN)
- **Old seed (RED):**
  - `SIMPLE_LIB=src SIMPLE_JIT_STRICT=1 /home/yoon/dev/simple/bin/simple run test/fixtures/repro/boot_seed/class_list_concat_reversed_jit_crash.spl`: `Segmentation fault (core dumped)`, `EXIT=139`.
  - `seed_jit_class_list_concat_reversed_repro_spec.spl`: `1 passed, 1 failed` (verified JIT probe failed with SIGSEGV).
- **Rebuilt seed `1b3a05de7b516af4a78626785a29d54833528ec2b86a29c441492aac99739e94` (GREEN):**
  - `SIMPLE_LIB=src SIMPLE_JIT_STRICT=1 "$NEW_SEED" run test/fixtures/repro/boot_seed/class_list_concat_reversed_jit_crash.spl`: prints `3 2.0`, `EXIT=0`.
  - `SIMPLE_LIB=src SIMPLE_EXECUTION_MODE=interpret "$NEW_SEED" run test/fixtures/repro/boot_seed/class_list_concat_reversed_jit_crash.spl`: prints `3 2.0`, `EXIT=0`.
  - `test/01_unit/compiler/mir/seed_jit_class_list_concat_reversed_repro_spec.spl`: `2 passed, 0 failed` (`EXIT=0`).
  - `test/01_unit/compiler/mir/seed_jit_class_list_concat_reversed_prevention_spec.spl`: `4 passed, 0 failed` (`EXIT=0`).
- **Rust tests (GREEN):**
  - `cargo test -p simple-runtime --lib tagged_add_tests`: `8 passed; 0 failed` (includes `any_add_concatenates_array_operands`).
  - `cargo test -p simple-runtime --lib rt_reverse_mut`: `1 passed; 0 failed`.
  - `cargo test -p simple-compiler --lib cranelift_bare_name_tables_have_no_dead_or_receiver_specific_find_reverse`: `1 passed; 0 failed`.
  - `cargo test -p simple-compiler --test array_concat_chain`: `3 passed; 0 failed`.
  - `cargo test -p simple-compiler --test seed_jit_class_list_concat_reversed`: `3 passed; 0 failed`.

### Specs
- Reproducer: `test/01_unit/compiler/mir/seed_jit_class_list_concat_reversed_repro_spec.spl`
- Prevention: `test/01_unit/compiler/mir/seed_jit_class_list_concat_reversed_prevention_spec.spl`

---

## Bug 2: `seed_jit_scalar_for_class_parameter_crashes_2026-12-30` (P1)

### Root Cause
In `test/fixtures/repro/seed_type_check/scalar_for_class_parameter.spl`, calling `shown(plain)` where `shown(e: Exact)` declares a class parameter and `plain: i64 = 5` was accepted by Rust-seed HIR lowering:
- Under Cranelift JIT, the raw integer `5` was passed into `shown(e: Exact)` and dereferenced as an object pointer for `e.nm`, causing `SIGSEGV` (exit 139).
- Under interpreter mode, the call itself was not rejected; execution failed later inside the callee body with `undefined field 'nm': cannot access field on value of type 'i64'` without naming `argument 1` or `Exact`.

### Fix
1. `src/compiler_rust/compiler/src/hir/lower/error.rs` and `hir/lower/mod.rs`: added and re-exported `SCALAR_FOR_STRUCT_SLOT_MARKER = "E-SCALAR-FOR-CLASS-ARG"`.
2. `src/compiler_rust/compiler/src/hir/lower/lowerer.rs`, `expr/mod.rs`, and `module_lowering/function.rs`: added per-function `guessed_scalar_in_function: Cell<bool>` saved/restored per function and set when `last_method_return_guessed` guesses any primitive scalar, avoiding false positives on suffix-guessed method returns.
3. `src/compiler_rust/compiler/src/hir/lower/module_lowering/function.rs`: added `is_primitive_scalar_type` and `reject_scalar_for_struct_slot`, unwrapping both `T?` and generic `Option<T>` class/struct slots via `self.option_payload(expected)`, matching `HirType::Struct { name, .. }`, guarding suffix-guessed return types, pipe operators, `guessed_scalar_in_function` (non-literals), and `Global` function values, and rejecting primitive scalars (`Int`, `Float`, `Bool`, `Char`, `UnitType`) with `error[E1003] E-SCALAR-FOR-CLASS-ARG type mismatch: <slot> is declared as <class|struct> <Name> but receives <scalar>`.
4. Wired `reject_scalar_for_struct_slot` into free function calls (`calls.rs`, skipping `extern_fn_names`), positional and named instance and trait methods (`expr/mod.rs`, including `trait_param_slot_index` mapping), positional and named static methods (`expr/simd.rs`), struct/class field initializers (`expr/collections.rs`), explicitly typed `val`/`var` bindings (`stmt_lowering.rs`), and non-compound reassignments to typed class/struct variables and fields (`stmt_lowering.rs`).
5. `src/compiler_rust/driver/src/exec_core.rs`: added `SCALAR_FOR_STRUCT_SLOT_MARKER` to `reject_static_type_errors_in_interpreted_code` for exact JIT + interpreter diagnostic parity.

### Verification (RED -> GREEN)
- **Old seed (RED):**
  - `SIMPLE_LIB=src SIMPLE_JIT_STRICT=1 /home/yoon/dev/simple/bin/simple run test/fixtures/repro/seed_type_check/scalar_for_class_parameter.spl`: `Segmentation fault (core dumped)`, `EXIT=139`.
  - `SIMPLE_LIB=src SIMPLE_EXECUTION_MODE=interpret /home/yoon/dev/simple/bin/simple run test/fixtures/repro/seed_type_check/scalar_for_class_parameter.spl`: `error: semantic: undefined field 'nm': cannot access field on value of type 'i64'` (`EXIT=1`, failed to name `argument 1` or `Exact`).
  - `seed_jit_scalar_for_class_param_repro_spec.spl`: `0 passed, 2 failed`.
- **Rebuilt seed `1b3a05de7b516af4a78626785a29d54833528ec2b86a29c441492aac99739e94` (GREEN):**
  - `SIMPLE_LIB=src SIMPLE_JIT_STRICT=1 "$NEW_SEED" run test/fixtures/repro/seed_type_check/scalar_for_class_parameter.spl`: `error: HIR lowering error: Unsupported feature: error[E1003] E-SCALAR-FOR-CLASS-ARG type mismatch: argument 1 of shown is declared as class Exact but receives i64`, `EXIT=1` (no SIGSEGV).
  - `SIMPLE_LIB=src SIMPLE_EXECUTION_MODE=interpret "$NEW_SEED" run test/fixtures/repro/seed_type_check/scalar_for_class_parameter.spl`: identical `error[E1003] E-SCALAR-FOR-CLASS-ARG` diagnostic naming `argument 1` and `Exact`, `EXIT=1`.
  - `test/01_unit/compiler/hir/seed_jit_scalar_for_class_param_repro_spec.spl`: `2 passed, 0 failed` (`EXIT=0`).
  - `test/01_unit/compiler/hir/seed_jit_scalar_for_class_param_prevention_spec.spl`: `8 passed, 0 failed` (`EXIT=0`).
- **Rust tests (GREEN):**
  - `cargo test -p simple-compiler --test scalar_for_class_slot_is_type_error`: `2 passed; 0 failed`.
  - `cargo test -p simple-compiler --test float_into_int_slot_is_type_error`: `3 passed; 0 failed`.
  - `cargo test -p simple-compiler --test float_into_int_method_slot_is_type_error`: `3 passed; 0 failed`.
  - `cargo test -p simple-driver --lib exec_core`: `57 passed; 0 failed`.
- **Regression smoke checks on rebuilt seed (GREEN):**
  - `test/01_unit/compiler/mir/seed_jit_u64_max_float_eq_repro_spec.spl`: `2 passed, 0 failed`.
  - `test/01_unit/compiler/mir/seed_narrow_unsigned_signed_div_repro_spec.spl`: `1 passed, 0 failed`.

### Specs
- Reproducer: `test/01_unit/compiler/hir/seed_jit_scalar_for_class_param_repro_spec.spl`
- Prevention: `test/01_unit/compiler/hir/seed_jit_scalar_for_class_param_prevention_spec.spl`
