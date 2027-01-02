# Wave 5F-60 Evidence: Rust-Seed Optional-Scalar Bare-Format Cluster (2026-12-31)

- **Branch:** `work/fix-seed-optional-scalar-bare-format-wave5f60-20261231`
- **Base (`origin/release/1.0.0`):** `4933ca5bc893021d755c32854071b270c2e1e9a5`
- **Code+Test Commit SHA:** `03ba91e9f98b591f6245fb16f6dd403f47be6179`
- **Host Environment:** `linux-x86_64`
- **Rebuilt Seed Binary (`src/compiler_rust/target/debug/simple`) SHA-256:** `41197d212971f91ec2f42cc715dd9b5e6d4315cab5f8b4ef8f8eb5a5b171b65f`

## Bugs Closed (3)

1. `seed_jit_optional_scalar_text_shows_some_2026-12-24`
2. `seed_jit_static_optional_parameter_text_2026-12-24`
3. `seed_jit_prints_optional_scalar_wrong_2026-12-23`

## Root Cause

Under the 2026-12-05 owner decision (`test/feature/usage/string_interpolation_optional_debug_spec.spl`, `doc/08_tracking/bug/native_option_method_ignores_dict_get_presence_bit_2026-12-04.md`), string interpolation `"{x}"` and `print x` render declared optional scalars (`T?`) bare (payload when present, `nil` when absent), while `"{x:?}"` renders `Option::Some(v)` / `Option::None`.

1. **MIR / JIT / Native (`src/compiler_rust/compiler/src/mir/lower/lowering_expr_builtin.rs`):**
   `optional_scalar_renderer` routed non-join optional scalars (`HirType::Pointer { inner }` for integer, float, and bool types) to `rt_opt_value_to_string` and `rt_opt_f64_value_to_string`, synthetically wrapping flat tagged payloads as `Option::Some(...)` and `nil` as `Option::None` for locals, parameters, struct fields, function results, and `print` arguments.
2. **Interpreter (`src/compiler_rust/compiler/src/interpreter/node_exec.rs`, `literals.rs`, `interpreter_extern/mod.rs`):**
   Parameter binding (`wrap_plain_into_optional_param`) and optional function returns (`function_exec.rs`) wrap scalar values into `Value::Enum { enum_name: "Option", ... }` so `?` and Option methods work; top-level `FStringPart::Expr` (`"{x}"`) and `print` builtins rendered those wrapped values through `to_display_string()` directly, printing `Option::Some(3)` / `Option::None` for static/instance/free-function `T?` parameters and `-> T?` function results.

## Fix Summary

- **MIR/JIT/Native (`lowering_expr_builtin.rs`):**
  Replaced `optional_scalar_renderer` + `optional_scalar_operand` with `render_optional_scalar_to_string`:
  - Preserves `{x:?}` / `{x.?:?}` debug formatting (`rt_opt_f64_value_to_string` / `rt_opt_value_to_string`).
  - Preserves `[T?]` element values (`is_array_optional_element`), untyped/erased `any`-returning calls (`fn relay(x): x`), and explicit `Option<T>` enum formatting (except accessor locals).
  - Renders all declared `T?` scalar optionals (`i8?`..`u64?`, `bool?`, `f32?`, `f64?`) bare for both `"{x}"` and `print x`:
    - Integer/bool `T?`: `rt_unwrap_or_self` then `rt_to_string`.
    - `f64?`: `f64_option_some_as_tagged_float` (releasing any temporary float box via `rt_float_release_fresh` right after `rt_to_string`), `rt_unwrap_or_self`, then `rt_to_string`.
    - `f32?`: `rt_is_none` branch returning `rt_to_string(NIL)` (`nil`) or `rt_raw_f32_to_string(f64::from_bits(rt_option_float_bits(v)))` for shortest `f32` digits.
- **Interpreter (`node_exec.rs`, `mod.rs`, `literals.rs`, `interpreter_extern/mod.rs`):**
  Added `is_optional_scalar_ast_type`, `infer_optional_scalar_expr_type`, `expr_is_optional_scalar_for_bare_display`, and `unwrap_optional_scalar_for_bare_display`, recording inferred `T?` scalar slot types on unannotated `val` bindings (excluding `Expr::Index`, `Option<T>`, and `any`/`any?`) and unwrapping `Option::Some(v)` -> `v` and `Option::None` -> `nil` at top-level `FStringPart::Expr` and `print`/`println`/`print_raw`/`eprint`/`eprintln`/`eprint_raw`/`dprint`.

## RED -> GREEN Verification

### Before Fix (RED, base `4933ca5bc8`)
- `test/fixtures/repro/rel100_c21f/seed_jit_optional_scalar_text_shows_some.spl`:
  - interpreter: `3 3` (rc=0)
  - strict JIT (`SIMPLE_EXECUTION_MODE=jit SIMPLE_JIT_STRICT_ALL=1`): `Option::Some(3) Option::Some(3)` (rc=0)
- `test/fixtures/repro/rel100_c21f/seed_jit_static_optional_parameter_text.spl`:
  - interpreter: `Option::Some(3) Option::Some(3)` (rc=0)
  - strict JIT: `Option::Some(3) Option::Some(3)` (rc=0)
- `test/fixtures/compiler/optional_scalar_slots/printed.spl`:
  - interpreter: bare for locals/fields/dict, `Option::Some(5)` / `Option::None` for `found(5)` / `found(0)` (rc=0)
  - strict JIT: `Option::Some(...)` / `Option::None` for all 22 lines (rc=0)

### After Fix (GREEN, commit `03ba91e9f9`)
- `test/fixtures/repro/rel100_c21f/seed_jit_optional_scalar_text_shows_some.spl`:
  - interpreter: `3 3` (rc=0)
  - strict JIT: `3 3` (rc=0)
  - native (`SIMPLE_NATIVE_BUILD_RUST=1 --backend cranelift --runtime-bundle core-c-bootstrap`): `3 3` (rc=0)
- `test/fixtures/repro/rel100_c21f/seed_jit_static_optional_parameter_text.spl`:
  - interpreter: `3 3` (rc=0)
  - strict JIT: `3 3` (rc=0)
  - native (`SIMPLE_NATIVE_BUILD_RUST=1`): `3 3` (rc=0)
- `test/fixtures/compiler/optional_scalar_slots/printed.spl`:
  - interpreter, strict JIT, and native (`SIMPLE_NATIVE_BUILD_RUST=1`): all 22 lines identical and bare (`3, 0, false, 7, 4611686018427387904, 2.5, 4, true, 5, nil, 30`, each pair equal, rc=0)
- Comprehensive native probe (`i64?`, `i32?`, `u64?`, `f32?`, `f64?`, `bool?` `false`, `nil`, `None`, `S.pick`, `S.at`, `free_opt`, `-> i64?`/`bool?`/`f64?`, and `{x:?}`): rc=0, exact bare + debug output.

## Test Results (`MALLOC_PERTURB_=165`, `MemoryMax=8G`, `CARGO_BUILD_JOBS=2`)

### Rust Integration Tests
- `cargo test -p simple-compiler --test seed_optional_scalar_bare_format_jit`: 4 passed, 0 failed
- `cargo test -p simple-compiler --test array_accessor_places_jit`: 37 passed, 0 failed
- `cargo test -p simple-compiler --test array_bounds_jit`: 4 passed, 0 failed
- `cargo test -p simple-compiler --test class_equality_print_jit`: 11 passed, 0 failed
- `cargo test -p simple-compiler --test enum_display_shape`: 2 passed, 0 failed
- `cargo test -p simple-compiler --test exists_check_string_interpolation_jit`: 2 passed, 0 failed
- `cargo test -p simple-compiler --test option_payload_pattern_jit`: 1 passed, 0 failed
- `cargo test -p simple-compiler --test primitive_option_parity_jit`: 9 passed, 0 failed
- `cargo test -p simple-compiler --test seed_optional_scalar_list_elements_jit`: 1 passed, 0 failed
- `cargo test -p simple-compiler --test scope_object_release raw_f64_option_displays_directly_in_containers_and_across_any`: 1 passed, 0 failed
- `cargo test -p simple-runtime --test f64_option_print_sink`: 2 passed, 0 failed

### Simple Specs (`MemoryMax=5G`, sequential)
- `test/01_unit/compiler/seed/seed_optional_scalar_bare_format_repro_spec.spl`: 3 passed, 0 failed
- `test/01_unit/compiler/seed/seed_optional_scalar_bare_format_prevention_spec.spl`: 3 passed, 0 failed
- `test/01_unit/compiler/seed_optional_scalar_slots_spec.spl`: 4 passed, 0 failed
- `test/01_unit/compiler/jit_erased_option_text_form_spec.spl`: 5 passed, 0 failed
- `test/01_unit/compiler/jit_parse_family_erased_parity_spec.spl`: 3 passed, 0 failed
- `test/01_unit/language/f64_option_some_print_sink_spec.spl`: 3 passed, 0 failed
- `test/01_unit/language/f64_option_some_print_sink_parity_spec.spl`: 1 passed, 0 failed
- `test/01_unit/compiler/jit_parity/primitive_method_parity_spec.spl`: 1 passed, 0 failed (1 pending)
- `test/01_unit/bugs/option_debug_format_repro_spec.spl`: 2 passed, 0 failed (Cranelift JIT)
