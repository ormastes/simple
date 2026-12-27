# W2 Rust-Seed JIT Boxed Integer, Optional Element & u64 Tuple P2 Evidence Receipt (2026-12-27)

**Lane:** `W2-SEED-JIT-BOXED-U64-P2`
**Host:** Linux x86_64
**Base branch / SHA:** `origin/release/1.0.0` at `f05c3601e9`
**Work branch:** `work/rel100-w2-seed-jit-boxu64-p2-20261227`
**Tracker discipline:** Single-writer rule preserved (`doc/08_tracking/bug/bug_db.sdn` and `doc/08_tracking/bug/db/*.sdn` untouched).

---

## Summary & Recommended Dispositions

| Bug ID | Root Cause | Fix | Recommended Disposition |
|--------|------------|-----|-------------------------|
| `seed_jit_prints_optional_number_element_with_wrapper_2026-12-26` | In MIR lowering (`lowering_expr_builtin.rs`), `optional_scalar_renderer` routed every `HirType::Pointer { inner }` scalar optional not recognized by `is_plain_scalar_join` / `accessor_option_locals` to `rt_opt_value_to_string` / `rt_opt_f64_value_to_string`, which synthetically wraps bare tagged scalars as `Option::Some(v)` and `nil` as `Option::None`. Array slots of `[i64?]` (and `[f64?]`, `[bool?]`, `[u64?]`) already store their exact runtime representation (bare tagged scalar / `nil` for `[1, nil]`, or `Option::Some` for `[Some(1), nil]`), whereas `[text?]` bypassed `optional_scalar_renderer` and displayed bare. Additionally, HIR array lowering (`hir/lower/expr/collections.rs`) checked `declared.is_some()` instead of `matches!(declared, Some(TypeId::F32 | TypeId::F64))`, rejecting `nil` in `[f64?] = [1.5, nil]` with `E1003`. | Added `array_elem_option_locals` tracking (`lowering_core.rs`, `lowering_stmt.rs` across `Let`, `Assign`, and `For` loop binders) and `is_array_optional_element` (`lowering_expr_call.rs`), bypassed `optional_scalar_renderer` for array optional scalar elements (`lowering_expr_builtin.rs`) so they render via generic `rt_value_to_string` / `print`, preserved exact array element values across `any` call/return boundaries (`lowering_expr_call.rs`), and narrowed the float-array coercion guard in `hir/lower/expr/collections.rs` to non-optional `f32`/`f64` declarations. | **CLOSE** |
| `seed_jit_read_of_boxed_integer_gives_address_bits_2026-12-25` | Boxed wide integers (`>= 2^60`, `HeapUInt` / `HeapInt`) pushed as `any` into a `[u32]` or an unpacked `[u8]` (such as a struct field initialized empty `H(items: [])`) store a heap pointer (`TAG_HEAP == 1`) in the 8-byte slot. In Cranelift codegen (`codegen/instr/calls.rs`), `maybe_packed_u64_load_word` (`width == 4`), `compile_inline_typed_words_data_at` (`width == 4`), `compile_inline_bytes_u8_at` (`slot_block`), `compile_inline_typed_bytes_data_at`, and `hosted_bytes_le_load` masked the slot word directly without decoding non-inline integers. In the Rust runtime (`runtime/src/value/collections.rs`), `rt_bytes_u8_at`, `rt_typed_words_u32_unchecked`, `rt_typed_bytes_u8_data_at`, `rt_typed_words_u32_data_at`, `rt_bytes_u32_le_at`, and `rt_bytes_u64_le_at` likewise masked `raw.to_raw()` without calling `slot_word`. | Updated `maybe_packed_u64_load_word` (widths 1, 4, 8), `compile_inline_typed_words_data_at` (`width == 4`), `compile_inline_bytes_u8_at`, `compile_inline_typed_bytes_data_at`, and `hosted_bytes_le_load` in `codegen/instr/calls.rs` to decode non-inline slots cold via `rt_value_as_u64` (preserving packed/inline fast paths and FAM/baremetal behavior); updated all six runtime readers in `runtime/src/value/collections.rs` to decode via `slot_word` (and `as_typed_ptr_packed!` + `is_u64_packed()` on the array-handle readers). | **CLOSE** |
| `seed_jit_u64_tuple_slot_shifts_signed_2026-12-25` | Extracting a `u64` from a tuple (`t.0`) lowers in MIR (`lowering_expr_struct.rs`) to `rt_tuple_get` followed by `unbox_u64_runtime_value`, which emits `MirInst::Call { target: "rt_value_as_u64" }`. `build_vreg_types` in `codegen/instr/body.rs` did not stamp `TypeId::U64` on `rt_value_as_u64` call results, so `compile_binop` (`codegen/instr/core.rs`) saw `lhs_signed == None`, defaulted to signed `sshr`, and sign-filled `(2^64 - 1) >> 60` to `-1` instead of `15`. | Added `"rt_value_as_u64" => Some(TypeId::U64)` to `build_vreg_types` in `src/compiler_rust/compiler/src/codegen/instr/body.rs` so `BinOp::ShiftRight` (as well as unsigned `/`, `%`, `<`, `>`) dispatches to `ushr` / unsigned ops for every `u64` unboxed via `rt_value_as_u64`. | **CLOSE** |

---

## Red Control vs Green Verification (Direct Repro Fixtures)

- **Red control (pre-existing Dec 25 Rust seed binary, `SIMPLE_EXECUTION_MODE=jit`):**
  - `test/fixtures/repro/slice_search_faults/optional_element_print_seed_jit.spl` -> `Option::Some(1) Option::None Option::Some(1) a nil`
  - `test/fixtures/repro/vpclean_r2a5/boxed_integer_read.spl` -> `u32 3754027774 3754027778` / `u8 241 241 254 255` / `u8 empty 254 255`
  - `test/fixtures/repro/vpclean_r3b/tuple_slot_width.spl` -> `-1 -1 -1 -2147483648 -2147483648`
- **Green (rebuilt Rust seed binary from `work/rel100-w2-seed-jit-boxu64-p2-20261227`):**
  - `test/fixtures/repro/slice_search_faults/optional_element_print_seed_jit.spl`:
    - `SIMPLE_EXECUTION_MODE=jit` -> `1 nil 1 a nil`
    - `SIMPLE_EXECUTION_MODE=interpret` -> `1 nil 1 a nil`
  - `test/fixtures/repro/vpclean_r2a5/boxed_integer_read.spl`:
    - `SIMPLE_EXECUTION_MODE=jit` -> `u32 4294967295 4294967295` / `u8 255 255 255 255` / `u8 empty 255 255`
    - `SIMPLE_EXECUTION_MODE=interpret` -> `u32 4294967295 4294967295` / `u8 255 255 255 255` / `u8 empty 255 255`
  - `test/fixtures/repro/vpclean_r3b/tuple_slot_width.spl`:
    - `SIMPLE_EXECUTION_MODE=jit` -> `15 15 15 -2147483648 -2147483648`

---

## Bug 1: `seed_jit_prints_optional_number_element_with_wrapper_2026-12-26`

### Files Modified
- `src/compiler_rust/compiler/src/mir/lower/lowering_core.rs`: added `array_elem_option_locals` field (initialized and cleared per function alongside `plain_join_locals`).
- `src/compiler_rust/compiler/src/mir/lower/lowering_expr_call.rs`: added `is_optional_scalar_pointer` and `is_array_optional_element`, and preserved exact array-element optional representation across `any` argument and return boundaries.
- `src/compiler_rust/compiler/src/mir/lower/lowering_expr_builtin.rs`: returned `None` from `optional_scalar_renderer` when `is_array_optional_element(arg)` is true.
- `src/compiler_rust/compiler/src/mir/lower/lowering_stmt.rs`: tracked `array_elem_option_locals` on `HirStmt::Let`, `HirStmt::Assign`, and `HirStmt::For` over optional-scalar arrays.
- `src/compiler_rust/compiler/src/hir/lower/expr/collections.rs`: guarded `float_array_input` coercion with `matches!(declared, Some(TypeId::F32 | TypeId::F64))` so `[f64?] = [1.5, nil]` is accepted.
- `src/compiler_rust/compiler/tests/seed_jit_boxed_u64_optional_elem.rs`: added `optional_element_print_seed_jit_repro` and `optional_number_elements_index_loop_local_param_and_some_wrapper`.

### Verification Evidence
- **Rust integration tests:**
  - `cargo test -p simple-compiler --test seed_jit_boxed_u64_optional_elem -- --test-threads=1`: `4 passed; 0 failed` (includes both Bug 1 tests)
  - `cargo test -p simple-compiler --test primitive_option_parity_jit --test array_bounds_jit --test exists_check_string_interpolation_jit --test array_accessor_places_jit --test seed_jit_f64_option_exact_payload -- --test-threads=1`: `9 + 4 + 2 + 32 + 5 = 52 passed; 0 failed`
- **SSpec passing paths (`--mode=interpreter --no-db`, with rebuilt seed binary in `SIMPLE_SEED_BIN` & `SIMPLE_BINARY`):**
  - `test/01_unit/compiler/seed/seed_jit_optional_number_elem_print_repro_spec.spl`: `executed=2 passed=2 failed=0`
  - `test/01_unit/compiler/seed/seed_jit_optional_number_elem_print_prevention_spec.spl`: `executed=2 passed=2 failed=0`
  - `test/01_unit/language/f64_option_some_print_sink_spec.spl` (existing): `executed=3 passed=3 failed=0`
  - `test/01_unit/language/f64_option_some_print_sink_parity_spec.spl` (existing): `executed=1 passed=1 failed=0`
  - `test/feature/usage/string_interpolation_optional_debug_spec.spl` (existing): `executed=6 passed=6 failed=0`

---

## Bug 2: `seed_jit_read_of_boxed_integer_gives_address_bits_2026-12-25`

### Files Modified
- `src/compiler_rust/runtime/src/value/collections.rs`: updated `rt_bytes_u8_at`, `rt_typed_words_u32_unchecked`, `rt_typed_bytes_u8_data_at`, `rt_typed_words_u32_data_at`, `rt_bytes_u32_le_at`, and `rt_bytes_u64_le_at` to decode slots via `slot_word` (and `as_typed_ptr_packed!` + `is_u64_packed()` where applicable).
- `src/compiler_rust/compiler/src/codegen/instr/calls.rs`: added `decode_byte_from_slot_hosted`, marked `fast_value_or_runtime_1` fallback block cold, extended `maybe_packed_u64_load_word` to decode boxed slots for `width == 1` and `width == 4` (as well as `width == 8`), and updated `compile_inline_bytes_u8_at`, `compile_inline_typed_bytes_data_at`, `hosted_bytes_le_load`, and `compile_inline_typed_words_data_at`.
- `src/compiler_rust/runtime/src/value/collection_tests.rs`: added `typed_u8_and_u32_readers_decode_boxed_wide_integers`.
- `src/compiler_rust/compiler/tests/seed_jit_boxed_u64_optional_elem.rs`: added `boxed_integer_read_repro_and_struct_u8_field`.

### Verification Evidence
- **Rust unit & integration tests:**
  - `cargo test -p simple-runtime --lib -- --test-threads=1 typed_u8_and_u32_readers_decode_boxed_wide_integers rt_array_u8_index_checked_packed_and_tagged_parity byte_list_stores_the_low_byte_of_every_integer`: `3 passed; 0 failed`
  - `cargo test -p simple-compiler --test seed_jit_boxed_u64_optional_elem --test jit_hoisted_u8_read_slot_layout -- --test-threads=1`: `4 + 6 = 10 passed; 0 failed`
  - `cargo test -p simple-compiler --lib -- --test-threads=1 codegen_instr_tests::calls fam_abi_tests`: `90 passed; 0 failed`
- **SSpec passing paths (`--mode=interpreter --no-db`, with rebuilt seed binary in `SIMPLE_SEED_BIN` & `SIMPLE_BINARY`):**
  - `test/01_unit/compiler/seed/seed_jit_boxed_int_read_repro_spec.spl`: `executed=2 passed=2 failed=0`
  - `test/01_unit/compiler/seed/seed_jit_boxed_int_read_prevention_spec.spl`: `executed=2 passed=2 failed=0`
  - `test/01_unit/compiler/95.interp/interpreter/byte_list_store_jit_spec.spl` (existing): `executed=2 passed=2 failed=0`
  - `test/01_unit/compiler/95.interp/interpreter/byte_list_store_numbers_prevention_spec.spl` (existing): `executed=2 passed=2 failed=0`

---

## Bug 3: `seed_jit_u64_tuple_slot_shifts_signed_2026-12-25`

### Files Modified
- `src/compiler_rust/compiler/src/codegen/instr/body.rs`: stamped `TypeId::U64` on `MirInst::Call` results of `"rt_value_as_u64"` in `build_vreg_types`.
- `src/compiler_rust/compiler/tests/seed_jit_boxed_u64_optional_elem.rs`: added `u64_tuple_slot_shift_right_and_unsigned_ops`.

### Verification Evidence
- **Rust integration tests:**
  - `cargo test -p simple-compiler --test seed_jit_boxed_u64_optional_elem -- --test-threads=1`: `4 passed; 0 failed` (covers bound, inline, declared, heterogeneous, and nested tuples plus `>>`, `/`, `%`, `>` unsigned ops)
- **SSpec passing paths (`--mode=interpreter --no-db`, with rebuilt seed binary in `SIMPLE_SEED_BIN` & `SIMPLE_BINARY`):**
  - `test/01_unit/compiler/seed/seed_jit_u64_tuple_slot_shift_repro_spec.spl`: `executed=2 passed=2 failed=0`
  - `test/01_unit/compiler/seed/seed_jit_u64_tuple_slot_shift_prevention_spec.spl`: `executed=1 passed=1 failed=0`
  - `test/01_unit/compiler/mir/u64_shift_right_unsigned_spec.spl` (existing): `executed=6 passed=6 failed=0`
  - `test/01_unit/compiler/mir/untyped_operand_width_spec.spl` (existing): `executed=6 passed=6 failed=0`
  - `test/01_unit/compiler/u64_shift_param_spec.spl` (existing): `executed=8 passed=8 failed=0`
