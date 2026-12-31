# Seed: a `u64` index costs four more instructions

**Status:** closed (fixed on 2026-12-31, commits `c5112c382f36c9af1a549c565b28147b00ebde1e` and `d0768f362823d6a70b8d0f797eeabc60704ca231`). **Severity:** P3 (speed). **Date:** 2026-12-24

`position_of_index` keeps a `u64` of 2^60 and more from being read as a negative position
(`seed_loses_struct_store_at_u64_index_2026-12-23`). It is not a compare: two masks, a shift and an `or`, shared by a read and a
store at the same index.

Copy loop `dst[i] = src[i]`, `i: u64`, 246 million elements, `native-build`, aarch64, pinned to one fast core, the seed
without and with the rule alternating, 15 runs each, processor time:

| Elements | without | with |
| --- | --- | --- |
| `[u8]` | 0.38 s (0.37 to 0.38) | 0.38 s (0.37 to 0.38) |
| `[u64]` | 0.69 s (0.69 to 0.70) | 0.78 s (0.78 to 1.09) |

The two seeds come from release 2d6841e1801 and 3abb0d3631a, so other changes between them are in the numbers too; the
machine code of both loops differs by the four instructions only, apart from moves and saved registers.

## Repair

The inlined readers already compare the index unsigned with the length and need no rule. The native bounds step gives the
stores such a check as well; then only the calls into the runtime keep the rule.

## Closure (2026-12-31, Wave 5f87)

- **Fix commits:** `c5112c382f36c9af1a549c565b28147b00ebde1e`, `d0768f362823d6a70b8d0f797eeabc60704ca231` (`linux-x86_64` release seed SHA-256 `7276984afccac3c79021388143960ee849047ea48d2703d742768a24fba180a0`).
- **Evidence:** `doc/08_tracking/evidence/wave5f87_seed_u64_index_inlined_perf_2026-12-31.md`.
- **Changes:**
  - Inlined array readers (`rt_typed_bytes_u8_at`, `rt_typed_words_u32_at`, `rt_typed_words_u64_at`, `rt_typed_words_i64_at`, `rt_array_get`, `rt_array_get_text`) and inlined stores (`rt_typed_bytes_u8_set`, `rt_typed_words_u32_set`, `rt_typed_words_u64_set`, `rt_array_set_text`, `rt_array_set`) stamp `TypeId::U64` via a zero-cost identity `MirInst::Cast` and use unsigned bounds checks (`UnsignedLessThan` / `icmp ult`) instead of `position_of_index`.
  - Inlined `rt_typed_words_u64_set` alongside `rt_typed_words_u32_set` in Cranelift (`compile_inline_typed_words_set`) with a single 16-bit header guard, unsigned bounds check, packed/unpacked slot encoding, and hosted OOB/type traps; updated Cranelift and LLVM `compile_inline_bytes_u8_set` (and LLVM `compile_inline_bytes_u8_at`) to compare unsigned, and guarded LLVM non-inlined C runtime array calls.
  - Kept `position_of_index` on out-of-line runtime calls (`rt_tuple_get`, `rt_typed_f64_at`, `rt_index_get`, `rt_typed_f64_set`, `rt_typed_words_i64_set`, `rt_index_set`).
- **Measured (`linux-x86_64`, 200M copies, 5 alternating runs, `compile --native`):**
  - `[u64]` copy loop: `0.47 s` -> `0.40 s` median user CPU (-14.9%), `0` `position_of_index` masks, inline store (no `call *rt_typed_words_u64_set`).
  - `[u8]` copy loop: `0.36 s` -> `0.23 s` median user CPU (-36.1%), `0` `position_of_index` masks, single unsigned `cmp/jae`.
- **Reproducer and prevention specs:** `test/01_unit/compiler/seed/seed_u64_index_inlined_perf_repro_spec.spl` (2/2 PASS), `test/01_unit/compiler/seed/seed_u64_index_inlined_perf_prevention_spec.spl` (3/3 PASS), plus `src/compiler_rust/compiler/tests/u64_index_inlined_bounds_jit.rs` (4/4 PASS).
