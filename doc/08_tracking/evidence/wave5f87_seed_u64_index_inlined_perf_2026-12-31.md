# Wave 5f87 Evidence: Seed u64 Index Inlined Unsigned Bounds Performance Fix

- **Bug ID:** `seed_u64_index_costs_four_instructions_per_loop_turn_2026-12-24`
- **Branch:** `work/perf-seed-u64-index-inlined-wave5f87-20261231` (base `origin/release/1.0.0`, `458870a6b6`)
- **Fix Commits:** `c5112c382f36c9af1a549c565b28147b00ebde1e`, `d0768f362823d6a70b8d0f797eeabc60704ca231`
- **Environment:** `linux-x86_64` (Cranelift native/JIT release seed)
- **Before Release Seed SHA-256:** `c92f14ec6d24484d2b8bc2043274ba835e74d04d6d72eddd687b59843aa46810`
- **After Release Seed SHA-256:** `7276984afccac3c79021388143960ee849047ea48d2703d742768a24fba180a0`
- **Date:** `2026-12-31`

## Root Cause and Fix Summary

`mir/lower/lowering_expr_struct.rs` and `mir/lower/lowering_stmt.rs` previously emitted `position_of_index` (two 64-bit masks, a shift, and a bitwise OR) unconditionally before dispatching typed/inlined array reads and stores at a `u64` index. In addition, Cranelift did not inline `rt_typed_words_u64_set`, and `compile_inline_bytes_u8_set` / `compile_inline_typed_words_u32_set` still normalized `u64` indices as signed.

Changes landed in `c5112c382f36c9af1a549c565b28147b00ebde1e`:
- Added `stamp_unsigned_index` in `src/compiler_rust/compiler/src/mir/lower/lowering_core.rs` emitting a zero-cost identity `MirInst::Cast { from_ty: U64, to_ty: U64 }` so `build_vreg_types` always classifies `u64` literals (`18446744073709551615u64`), folded expressions (`0u64 - 1u64`), and opaque call results as unsigned in both Cranelift and LLVM.
- Skipped `position_of_index` for inlined array readers (`rt_typed_bytes_u8_at`, `rt_typed_words_u32_at`, `rt_typed_words_u64_at`, `rt_typed_words_i64_at`, `rt_array_get`, `rt_array_get_text`) and inlined array writers (`rt_typed_bytes_u8_set`, `rt_typed_words_u32_set`, `rt_typed_words_u64_set`, `rt_array_set_text`, `arr.set` via `rt_array_set`). Kept `position_of_index` for out-of-line signed runtime calls (`rt_tuple_get`, `rt_typed_f64_at`, `rt_index_get`, `rt_typed_f64_set`, `rt_typed_words_i64_set`, `rt_index_set`).
- Unified `compile_inline_typed_words_set` in `src/compiler_rust/compiler/src/codegen/instr/calls.rs` to inline both `rt_typed_words_u32_set` and `rt_typed_words_u64_set` with a single 16-bit header guard, unsigned bounds comparison (`IntCC::UnsignedLessThan`), packed/unpacked `u64` slot encoding using unsigned `ushr_imm(value, 60) == 0` (also fixed in sibling `maybe_packed_u64_store_word` in `d0768f362823d6a70b8d0f797eeabc60704ca231` so values in `[0xF000_0000_0000_0000, u64::MAX]` box via `rt_value_u64` instead of sign-flipping on unpacked `[u64]` arrays), and hosted OOB/type traps (wired trap symbols in `common_backend.rs`).
- Added unsigned bounds comparison to Cranelift and LLVM `compile_inline_bytes_u8_set` (and LLVM `compile_inline_bytes_u8_at`), plus a `u64` position clamp in LLVM's non-inlined C runtime call path.

## Before vs After Benchmark and Disassembly (`linux-x86_64`)

Copy loop `dst[i] = src[i]`, `i: u64`, 1,000,000 elements x 200 reps (200M element copies), `simple compile --native` (Cranelift aggressive opt), alternating BEFORE vs AFTER, 5 runs each:

| Benchmark | BEFORE median user (range) | AFTER median user (range) | Speedup (user CPU) | `0x0F00_0000_0000_0000` mask count | Inner loop codegen change |
| --- | --- | --- | --- | --- | --- |
| `[u64]` copy loop | 0.47 s (0.46-0.48 s) | 0.40 s (0.40-0.41 s) | -14.9% | 1 -> 0 | Removed 6-instruction `position_of_index` sequence + 1 spill + indirect `call *rt_typed_words_u64_set`; replaced with inline 16-bit header check + single unsigned `cmp/jae` + inline store |
| `[u8]` copy loop | 0.36 s (0.36-0.37 s) | 0.23 s (0.23-0.25 s) | -36.1% | 1 -> 0 | Removed 6-instruction `position_of_index` sequence + 10-instruction signed negative-index normalization; replaced with single unsigned `cmp/jae` |

## Verification Matrix

- Rust MIR/codegen unit tests:
  - `cargo test -p simple-compiler --lib array_index_by_position`: 5/5 PASS
  - `cargo test -p simple-compiler --lib codegen_inline_typed_words_`: 12/12 PASS (including new `codegen_inline_typed_words_u64_set_does_not_emit_runtime_symbol`)
  - `cargo test -p simple-compiler --lib codegen_aot_`: 2/2 PASS
  - `cargo test -p simple-compiler --lib fam_abi_tests`: ALL PASS
- Rust Cranelift JIT & AOT integration tests:
  - `cargo test -p simple-compiler --test u64_index_inlined_bounds_jit`: 4/4 PASS (valid u64 + negative i64 across 8 lanes; unpacked `[0u64; n]` high-bit boxing `1<<60`, `1<<63`, `0xF000_0000_0000_0000`, `u64::MAX` format and `[any]` equality; 19/19 OOB trap subprocesses covering `1<<60`, `1<<63`, `u64::MAX - 1`, `u64::MAX`, `0u64 - 1`; MIR 0-mask + AOT ELF zero-relocation proof)
  - `cargo test -p simple-compiler --test array_bounds_jit --test field_array_insert_jit --test u64_runtimevalue_jit`: 16/16 PASS
  - `cargo test -p simple-compiler --test seed_jit_u8_into_word_array_reader --test f64_array_lane_jit --test unsigned_array_sum_engine_parity --test packed_array_extern_and_slice_no_materialize`: 19/19 PASS
- Rebuilt release seed (`7276984afccac3c79021388143960ee849047ea48d2703d742768a24fba180a0`) Simple specs, benchmark sanity check (3/3 runs `[u64]` 0.40 s, `[u8]` 0.23 s, 0 masks), and fixtures (`linux-x86_64`, `MemoryMax=5G`):
  - `test/01_unit/compiler/seed/seed_u64_index_inlined_perf_repro_spec.spl`: executed=2, passed=2, failed=0
  - `test/01_unit/compiler/seed/seed_u64_index_inlined_perf_prevention_spec.spl`: executed=3, passed=3, failed=0 (includes interpreter, JIT, and native unpacked `[u64]` high-bit check)
  - `test/01_unit/compiler/seed/seed_native_oob_write_remove_insert_repro_spec.spl`: executed=2, passed=2, failed=0
  - `test/01_unit/compiler/seed/seed_native_oob_write_remove_insert_prevention_spec.spl`: executed=2, passed=2, failed=0
  - `test/fixtures/compiler/array_store_index_types/{main,writes,max_store,max_read_*}.spl`: ALL PASS across interpreter, JIT, and native binary.
