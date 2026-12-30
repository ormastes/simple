# Lane W2-SEED-JIT-COLLECTIONS-P2 Evidence Receipt (2026-12-27)

- **Branch**: `work/rel100-w2-seed-coll-p2-20261227` (base `origin/release/1.0.0` at `4c58a03d25`)
- **Host**: `linux_x86_64`
- **Patched seed binary**: freshly built from worktree via `CARGO_BUILD_JOBS=4 cargo build --bin simple` (dev profile, verified under `SIMPLE_EXECUTION_MODE=jit SIMPLE_JIT_STRICT_ALL=1` and `SIMPLE_EXECUTION_MODE=interpret`).
- **Tracker rule**: Per single-writer rule, `doc/08_tracking/bug/bug_db.sdn` and `doc/08_tracking/bug/db/*.sdn` were NOT modified directly.

---

## Summary Table

| Bug ID | Root Cause & Fix | Passing Specs (`>= 2` distinct `_spec.spl`) | Unit / C Selfcheck Evidence | Recommended Disposition |
|---|---|---|---|---|
| `seed_jit_list_extend_non_list_silent_noop_2026-12-25` | `rt_array_extend_i64` returned early on `count <= 0` / silently returned `false` on non-array `src`, MIR/codegen called inlined `rt_array_len(arg)` first (segfaulting on tagged ints/bools), and HIR only rejected static scalar args for `concat`. Fixed across Rust/C/simple-core runtimes, HIR, and MIR/codegen (`count = -1` copy-all + non-array trap exit 70). | `test/01_unit/bugs/seed_jit_list_extend_non_list_repro_spec.spl` (2/2 PASS)<br>`test/01_unit/bugs/seed_jit_list_extend_non_list_prevention_spec.spl` (2/2 PASS)<br>`test/01_unit/compiler/95.interp/interpreter/list_join_jit_spec.spl` (2/2 PASS) | `simple-runtime`: `extend_by_an_element_of_another_type_traps` (`extend_nonarray_*`, 373/373 PASS)<br>C runtime: `rt_array_join_refusal_selfcheck` (`extend_nonarray=3`, 18/18 PASS) | **CLOSE** |
| `seed_u8_list_takes_non_integer_without_stopping_2026-12-25` | Rust `int_store_word` and C `spl_core_packed_element_arg` decoded non-integers into tag/address bytes (`nil` -> `0` in Rust, `3` in C), and MIR routed `any`/non-int `[u8]` `push`/`set`/`insert` through raw byte helpers or `UnboxInt`+`BoxInt`. Checked integer decoding (`int_list_extend_trap`, exit 70) in Rust (`collections.rs`) and C (`runtime_native.c`) + MIR generic routing for `any`/non-int `[u8]` stores. | `test/01_unit/bugs/seed_u8_list_non_integer_store_repro_spec.spl` (1/1 PASS, 12 cases)<br>`test/01_unit/bugs/seed_u8_list_non_integer_store_prevention_spec.spl` (2/2 PASS)<br>`test/01_unit/compiler/95.interp/interpreter/byte_list_store_jit_spec.spl` (2/2 PASS)<br>`test/01_unit/compiler/95.interp/interpreter/byte_list_store_numbers_prevention_spec.spl` (2/2 PASS) | `simple-runtime`: `extend_by_an_element_of_another_type_traps` (`byte_{push,pushnogrow,set,insert}_{text,float,bool,nil}`, 373/373 PASS)<br>`simple-compiler`: `any_push_into_u8_array_is_decoded` (117/117 PASS)<br>C runtime: `rt_array_join_refusal_selfcheck` (`byte_store_refused=12`, 18/18 PASS) | **CLOSE** |
| `seed_jit_large_u64_from_list_prints_negative_2026-12-25` | Word-packed `[u64]` readers (`element_at`, `rt_array_get`, `rt_array_at`, `rt_array_pop`, `rt_array_remove`, `rt_array_min`, `rt_array_max`) and `encode_unpacked_u64_slot` boxed raw `u64` words with signed `from_int` instead of unsigned `HeapUInt` (`!is_lazy_words()`). Also `var extended = [1]` / `var pushed = [1]` stayed statically `[i64]` in HIR after `extend([u64])` / `push(u64)`, unboxing `HeapUInt` to signed `i64`. Fixed word-to-value decoding, `as_int()` `HeapUInt` decode, `rt_array_sort_in_place` direct word sort, `equality.rs` hash parity, and HIR widening for undeclared `[i64]` locals receiving `u64`/`[u64]`. | `test/01_unit/bugs/seed_jit_large_u64_from_list_repro_spec.spl` (2/2 PASS, exact `jit_large_u64_from_list.spl` reproducer)<br>`test/01_unit/bugs/seed_jit_large_u64_from_list_prevention_spec.spl` (2/2 PASS) | `simple-runtime`: `u64_packed_large_values_preserve_unsigned_and_lazy_i64_stays_signed` (373/373 PASS) | **CLOSE** |

---

## Detailed Findings & Fixes

### 1. `seed_jit_list_extend_non_list_silent_noop_2026-12-25`

- **Findings**:
  1. `src/compiler_rust/runtime/src/value/collections.rs` (`rt_array_extend_i64`): returned `true` immediately when `count <= 0` (before validating `dst` and `src`), and silently returned `false` when `src` was not a `RuntimeArray`, while callers dropped the `bool` result.
  2. `src/compiler_rust/compiler/src/mir/lower/lowering_expr_method.rs` and `src/compiler_rust/compiler/src/codegen/instr/methods.rs`: emitted `rt_array_len(arg)` before `rt_array_extend_i64`, which inlined a pointer dereference on non-pointer tagged ints/bools (`5`, `true`), crashing with `SIGSEGV` before `rt_array_extend_i64` could run.
  3. `src/compiler_rust/compiler/src/hir/lower/expr/mod.rs`: compile-time non-array scalar/text check only covered `concat`, not `extend`/`merge`.
  4. `src/compiler_rust/compiler/src/mir/lower/lowering_expr_method.rs`: `emit_narrow_int_array_extend` bypassed `rt_array_extend_i64` for `[u8]` and unknown/non-integer sources, turning non-list `extend` on `[u8]` into a silent no-op and bypassing non-integer traps.
- **Fixes**:
  - `src/compiler_rust/runtime/src/value/collections.rs`: added `array_extend_non_array_trap()` (`Runtime error: array extend expects an array argument.`, exit 70); validated `dst` and `src` with `get_typed_ptr_mut`/`get_typed_ptr` before checking `count`, and supported `count < 0` as copy-all (matching C runtime and `simple_core`).
  - `src/runtime/runtime_native.c` and `src/runtime/simple_core/core_array_ops.spl`: mirrored the exact non-array trap (`Runtime error: array extend expects an array argument.`, exit 70) before `count == 0`.
  - `src/compiler_rust/compiler/src/hir/lower/expr/mod.rs`: extended static scalar/text argument rejection to `matches!(method, "concat" | "extend" | "merge")`.
  - `src/compiler_rust/compiler/src/mir/lower/lowering_expr_method.rs` and `src/compiler_rust/compiler/src/codegen/instr/methods.rs`: pass `count = -1` directly to `rt_array_extend_i64` (avoiding `rt_array_len` on non-arrays), and restrict `emit_narrow_int_array_extend` to non-`U8` narrow int destinations with known integer array sources.
- **Close evidence line**:
  `close_evidence reproducer=test/01_unit/bugs/seed_jit_list_extend_non_list_repro_spec.spl prevention=test/01_unit/bugs/seed_jit_list_extend_non_list_prevention_spec.spl`

### 2. `seed_u8_list_takes_non_integer_without_stopping_2026-12-25`

- **Findings**:
  1. `src/compiler_rust/runtime/src/value/collections.rs` (`int_store_word`): fell back to `value.as_int()` for non-integers, storing `(raw >> 3) & 0xff` (`nil` -> `0`, floats/strings -> address bytes, `true` -> `1`).
  2. `src/runtime/runtime_native.c` (`rt_array_set`, `rt_array_push`, `spl_core_store_element`): used `spl_core_packed_element_arg` which stored raw low byte (`nil` -> `3`).
  3. `src/compiler_rust/compiler/src/mir/lower/lowering_stmt.rs` and `lowering_expr_method.rs`: `push` into `[u8]` routed `any` (and non-integer) arguments through `rt_typed_bytes_u8_push` or `UnboxInt`+`BoxInt`, `set` only excluded `TypeId::ANY` (not `f64`/`text`/`bool`/`nil`), and `insert` unboxed `any` into `BoxInt` and boxed `bool` with `BoxInt` instead of `rt_value_bool`.
- **Fixes**:
  - `src/compiler_rust/runtime/src/value/collections.rs`: `int_store_word` accepts only inline ints, `HeapInt`, and `HeapUInt`, and calls `int_list_extend_trap()` (exit 70, `Runtime error: array extend: a list of integers takes only integers. Refusing to copy.`) for all other values; `rt_array_push_grow` validates before buffer growth so trapped pushes leave arrays unmodified.
  - `src/runtime/runtime_native.c`: added `spl_core_byte_store_arg` with the identical check, message, and exit 70; used it in `rt_array_set`, `rt_array_push` (before reserve/growth), and `spl_core_store_element` for `RT_CORE_ARRAY_FLAG_BYTES` (`rt_array_insert` delegates to `rt_array_push` + `rt_array_set`).
  - `src/compiler_rust/compiler/src/mir/lower/lowering_stmt.rs` and `lowering_expr_method.rs`: restricted `rt_typed_bytes_u8_set` and `rt_typed_bytes_u8_push` to statically known integer types (`i8..i64`, `u8..u64`); skipped `UnboxInt`+`BoxInt` rewriting for `TypeId::ANY` pushed/inserted into `[u8]`; boxed `TypeId::BOOL` in `insert` with canonical `box_scalar_for_tagged_slot` (`rt_value_bool`).
- **Close evidence line**:
  `close_evidence reproducer=test/01_unit/bugs/seed_u8_list_non_integer_store_repro_spec.spl prevention=test/01_unit/bugs/seed_u8_list_non_integer_store_prevention_spec.spl`

### 3. `seed_jit_large_u64_from_list_prints_negative_2026-12-25`

- **Findings**:
  1. `src/compiler_rust/runtime/src/value/collections.rs`: `element_at`, `rt_array_get`, `rt_array_at`, `rt_array_pop`, `rt_array_remove`, `rt_array_min`, and `rt_array_max` decoded every `U64_PACKED` word via `RuntimeValue::from_int(word as i64)`, ignoring that `!is_lazy_words()` uniquely identifies `[u64]` (while `LAZY_WORDS` identifies lazily-packed signed `[i64]`). Moreover, `encode_unpacked_u64_slot` checked `fits_inline_int(value)`, which was `true` for `-1` (`u64::MAX as i64`).
  2. `src/compiler_rust/runtime/src/value/core.rs` (`as_int`): decoded `HeapObjectType::Int` but not `HeapObjectType::UInt`, returning pointer bits for `HeapUInt`.
  3. `src/compiler_rust/runtime/src/value/sffi/equality.rs` (`value_hash_inner`): hashed `U64_PACKED` words using signed `fits_inline_int` even when `!is_lazy_words()`.
  4. `src/compiler_rust/compiler/src/hir/lower/`: undeclared locals like `var extended = [1]` and `var pushed = [1]` defaulted to `[i64]` and stayed `[i64]` after `extended.extend(big)` (`[u64]`) or `pushed.push(18446744073709551615u64)`, so reads like `extended[1]` and `pushed[1]` lowered through `rt_typed_words_i64_at` + `rt_raw_i64_to_string`, printing `-1`.
- **Fixes**:
  - `src/compiler_rust/runtime/src/value/collections.rs`: fixed `encode_unpacked_u64_slot` to check `(value as u64) <= (i64::MAX as u64 >> 3)` (matching `rt_array_write_span`), added `RuntimeArray::word_to_value(&self, word: u64)` branching on `self.is_lazy_words()`, wired all 7 packed-word read/pop/remove/min/max entries through it, and changed `rt_array_sort_in_place` to sort `(*arr).data as *mut u64` in place.
  - `src/compiler_rust/runtime/src/value/core.rs`: extended `RuntimeValue::as_int` to decode `HeapObjectType::UInt` alongside `HeapObjectType::Int`.
  - `src/compiler_rust/runtime/src/value/sffi/equality.rs`: aligned `U64_PACKED` element hashing with `is_lazy_words()` vs unsigned `<= (1u64 << 60) - 1`.
  - `src/compiler_rust/compiler/src/hir/lower/{lowerer.rs,module_lowering/function.rs,stmt_lowering.rs,expr/mod.rs}`: tracked `undeclared_i64_array_locals` (sibling of `untyped_empty_array_locals`) and widened undeclared `[i64]` locals to `[Any]` when `push`/`append`/`insert` receives `TypeId::U64` or `extend`/`merge` receives `[u64]`.
- **Close evidence line**:
  `close_evidence reproducer=test/01_unit/bugs/seed_jit_large_u64_from_list_repro_spec.spl prevention=test/01_unit/bugs/seed_jit_large_u64_from_list_prevention_spec.spl`

---

## Verification Matrix

| Check | Result |
|---|---|
| `cargo test -p simple-runtime --lib -- value::collections value::sffi::equality value::core` | **373 passed, 0 failed** (11 ignored) |
| `cargo test -p simple-compiler --lib -- mir::lower::tests::f64_array_lane mir::lower::tests::array_push_header_abi mir::lower::tests::branch_coverage::control mir::lower::tests::branch_coverage::types` | **117 passed, 0 failed** |
| `sh scripts/check/check-runtime-misc-dedup-selfcheck.shs` | **PASS — 18 run(s)** (`rt_array_extend_packed_selfcheck`, `rt_array_join_refusal_selfcheck`, `rt_array_packed_reverse_index_enumerate_selfcheck`, ASan/UBSan, syntax, source contract) |
| `test/01_unit/bugs/seed_jit_list_extend_non_list_repro_spec.spl` | **2/2 PASS** (strict JIT + interpreter) |
| `test/01_unit/bugs/seed_jit_list_extend_non_list_prevention_spec.spl` | **2/2 PASS** (strict JIT + interpreter) |
| `test/01_unit/bugs/seed_u8_list_non_integer_store_repro_spec.spl` | **1/1 PASS** (12/12 non-int store traps exit 70 in strict JIT) |
| `test/01_unit/bugs/seed_u8_list_non_integer_store_prevention_spec.spl` | **2/2 PASS** (list param trap + wide integer control in strict JIT) |
| `test/01_unit/bugs/seed_jit_large_u64_from_list_repro_spec.spl` | **2/2 PASS** (exact `jit_large_u64_from_list.spl`, all 6 places `18446744073709551615` in strict JIT + interpreter) |
| `test/01_unit/bugs/seed_jit_large_u64_from_list_prevention_spec.spl` | **2/2 PASS** (pop/remove/min/max/concat/insert + signed `[i64]` control in strict JIT + interpreter) |
| `test/01_unit/compiler/95.interp/interpreter/list_join_jit_spec.spl` | **2/2 PASS** |
| `test/01_unit/compiler/95.interp/interpreter/byte_list_store_jit_spec.spl` | **2/2 PASS** |
| `test/01_unit/compiler/95.interp/interpreter/byte_list_store_numbers_prevention_spec.spl` | **2/2 PASS** |
| `test/01_unit/bugs/seed_jit_byte_list_field_extend_repro_spec.spl` | **1/1 PASS** |
| `test/01_unit/bugs/seed_jit_byte_list_field_extend_prevention_spec.spl` | **1/1 PASS** |
| `test/01_unit/compiler/95.interp/interpreter/list_join_type_errors_spec.spl` | 4/5 PASS (all JIT + compile-time + valid-join checks PASS; 1 pre-existing interpreter failure on `bytes extended by floats` from unrelated `interpreter_method/collections.rs` commit `8229e97faa`) |
