# Pure-Simple HIR interpreter has no binding for `rt_typed_bytes_*` / `rt_bytes_u*` / `rt_typed_words_*`

- **Severity:** P2 (hashing and typed byte/word readers fail when executed via HIR interpreter)
- **Found:** 2026-12-17
- **Component:** `src/compiler/70.backend/backend/interpreter_run_abi.spl` (`interpreter_run_abi_typed`)
- **Status:** fixed (pending release/main PR merge)

## Symptom

Running `test_db_lane_main.spl` (and stdlib callers such as `std.common.crypto.xxh3`, `std.common.crypto.xxhash`, and `std.common.crypto.crc32`) through the pure-Simple HIR interpreter stops with:

```
unbound extern function: rt_typed_bytes_u64_le_at
```

and the same unbound-extern failure applies to the sibling byte/word readers (`rt_bytes_u8_at`, `rt_typed_bytes_u8_at`, `rt_typed_bytes_u8_unchecked`, `rt_bytes_u32_le_at`, `rt_typed_bytes_u32_le_at`, `rt_typed_bytes_u32_le_unchecked`, `rt_bytes_u64_le_at`, `rt_typed_bytes_u64_le_at`, `rt_typed_bytes_u64_le_unchecked`, `rt_typed_words_u32_at`, `rt_typed_words_u32_unchecked`, `rt_typed_words_u64_at`, `rt_typed_words_u64_unchecked`).

## Root Cause

The Rust seed interpreter registers these externs in `src/compiler_rust/compiler/src/interpreter_extern/sffi_array.rs` (`rt_bytes_u8_at_fn`, `interpreter_bytes_le_at`, `rt_typed_words_u32_at_fn`, `rt_typed_words_u64_at_fn`), and the native runtime / Cranelift / LLVM backends emit or link them, but `interpreter_run_abi_typed` in `src/compiler/70.backend/backend/interpreter_run_abi.spl` had no dispatch arms for any of the five byte/word read families.

## Fix

Added `_interp_norm_array_index`, `_interp_typed_bytes_le_abi`, and `_interp_typed_words_at_abi` in `src/compiler/70.backend/backend/interpreter_run_abi.spl` matching `sffi_array.rs` semantics (negative index normalization, out-of-bounds returning `0`, little-endian byte accumulation for widths 1/4/8, 32-bit masking `0xFFFFFFFF` for `rt_typed_words_u32_*`, and arity/type validation), and wired all 13 extern names in `interpreter_run_abi_typed`.

## Verification

Covered by `test/01_unit/compiler/backend/interpreter_typed_bytes_abi_spec.spl` (in-bounds, negative index, out-of-bounds/partial-width returning `0`, MSB `0x80` 32-bit/64-bit behavior, 32-bit word masking vs 64-bit words, and arity error checks).
