# Goal Easy Externs — Seed Extern Registry Fix & Gate Re-Measurement (2026-12-22)

- **Branch:** `work/goal-easy-seed-extern-registry-20261222`
- **Base commit:** `origin/release/1.0.0` (`034a1fc5c2fc5dfdd76c214fff2420c26c526a16`)
- **Host:** Windows x86_64 (`C:\dev\wt-goal-easy-externs`, Git `sh.exe`)
- **Build slot constraint:** No heavy `simple.exe` compiler build and no `cargo build --release` were run (`W2-2` owns the sole heavy local build slot).
- **Bug:** `check_gates_remaining_red_2026-09-02`
- **Verdict:** **Kept at `verification_pending` (NOT closed).** `blk_seed_extern_mlkem_simd_20261218` is resolved and removed, and `check-seed-extern-registry.shs` now passes with `0 new, 0 stale`, but `check-interpreter-extern-registry-gap.shs` currently fails on `origin/release/1.0.0` with 16 unrelated `rt_file_view_*` symbols.

## 1. Baseline Failure (`check-seed-extern-registry.shs`)

Before edits on `034a1fc5c2fc5dfdd76c214fff2420c26c526a16`:

```text
selftest: 7 fixture(s) OK (4 must-fail, 3 must-error)
== section (a) src/compiler — GATED ==
compiler_extern_total=282
compiler_extern_unregistered=38
== section (b) src/lib — GATED ==
lib_extern_total=2568
lib_extern_unregistered=424
unregistered_lib_NEW=rt_mlkem_ntt_simd_backend
unregistered_lib_NEW=rt_mlkem_ntt_simd_batch
unregistered_lib_NEW=rt_mlkem_ntt_simd_hits
unregistered_lib_NEW=rt_mlkem_ntt_simd_observed_rvv_vlen_bits
unregistered_lib_NEW=rt_mlkem_ntt_simd_reset
unregistered_lib_NEW=rt_value_as_int_wide
== section (c) src/app — informational only ==
app_extern_total=499
app_extern_unregistered=252
seed_registry_tokens=6668
FAIL — 2850 extern(s) checked, 6 new unregistered, 0 stale baseline entry(ies): rt_mlkem_ntt_simd_backend rt_mlkem_ntt_simd_batch rt_mlkem_ntt_simd_hits rt_mlkem_ntt_simd_observed_rvv_vlen_bits rt_mlkem_ntt_simd_reset rt_value_as_int_wide
```

## 2. Changes Implemented

Following `2b1c52fee90f83d415116589c8a51a0266ed6a71` (`rt_channel_recv_checked` / `rt_channel_try_recv_checked`) and existing `rt_value_*` / `rt_simd_engine2d_neon_*` ownership:

- **`rt_value_as_int_wide`**:
  - Matches `src/runtime/runtime_native.c:5301` and `src/runtime/simple_core/core_values.spl:275`:
    - heap-boxed wide signed int (`HeapObjectType::Int`) -> full 64-bit value
    - any other `TAG_HEAP` handle -> passed through unchanged
    - tagged immediate / special sentinel -> arithmetic `>> 3`
  - Added to `src/compiler_rust/runtime/src/value/sffi/value_ops.rs` (NOT added to `CORE_REQUIRED_RUNTIME_SYMBOLS`, matching `rt_value_unbox_int`).
  - Re-exported in `src/compiler_rust/runtime/src/value/mod.rs` and `src/compiler_rust/runtime/src/lib.rs`.
  - Registered in `src/compiler_rust/common/src/runtime_symbols.rs` (`RUNTIME_SYMBOL_NAMES`), `src/compiler_rust/compiler/src/codegen/runtime_sffi.rs` (`RUNTIME_FUNCS`, signature `(&[I64], &[I64])`, tier `Core`), `src/compiler_rust/compiler/src/interpreter_extern/sffi_value.rs` (`rt_value_as_int_wide_fn`), and `src/compiler_rust/compiler/src/interpreter_extern/mod.rs`.
- **`rt_mlkem_ntt_simd_{backend,batch,hits,observed_rvv_vlen_bits,reset}`**:
  - Added `src/compiler_rust/runtime/src/value/mlkem_simd_ops.rs` implementing the portable scalar `backend == 0` contract of `src/runtime/runtime_simd_dispatch.c`:
    - `rt_mlkem_ntt_simd_backend()` honestly returns `0` (scalar; no AVX2/NEON/RVV intrinsics executed in the Rust seed).
    - `rt_mlkem_ntt_simd_hits()` and `rt_mlkem_ntt_simd_observed_rvv_vlen_bits()` read per-thread counters (reporting `0` on the scalar path).
    - `rt_mlkem_ntt_simd_reset()` resets both per-thread counters and returns `0`.
    - `rt_mlkem_ntt_simd_batch(coefficients, inverse)` runs the exact q=3329 NTT/INTT using the 128-entry `MLKEM_NTT_ZETAS` table, returns an empty array for empty or non-multiple-of-256 inputs, and zero-wipes its stack scratch buffer via `core::ptr::write_volatile`.
    - Includes 3 unit tests (`scalar_backend_reports_honest_zeroes_and_resets`, `batch_rejects_empty_and_non_multiple_of_256`, `forward_and_inverse_ntt_round_trip_mod_q`).
  - Re-exported in `src/compiler_rust/runtime/src/value/mod.rs` and `src/compiler_rust/runtime/src/lib.rs`.
  - Registered in `src/compiler_rust/common/src/runtime_symbols.rs` (`symbol_tier_of` `rt_mlkem_*` -> `Ext`, plus `RUNTIME_SYMBOL_NAMES`), `src/compiler_rust/compiler/src/codegen/runtime_sffi.rs` (`tier_of` `rt_mlkem_*` -> `Ext`, `RUNTIME_FUNCS`, plus test assertions in `simd_queries_preserve_native_return_widths`), `src/compiler_rust/compiler/src/interpreter_extern/simd.rs`, and `src/compiler_rust/compiler/src/interpreter_extern/mod.rs`.

## 3. Check Results

| Check | Result | Output summary |
|---|---|---|
| `sh scripts/check/check-seed-extern-registry.shs` | **PASS** (exit 0) | `2850 extern(s) checked (282 compiler + 2568 lib), 0 new, 0 stale (baselined: 38 compiler + 418 lib)` |
| `sh scripts/check/check-core-lib-purity.shs` | **PASS** (exit 0) | `1832 file(s) scanned, 0 new, 0 stale` |
| `sh scripts/check/check-rules-sdl.shs --group quick` | **PASS** (exit 0) | `10 gates checked, 0 shrank, 0 skipped (ref HEAD, group quick)` |
| `sh scripts/check/check-type-walk-constructor-parity.shs` | **PASS** (exit 0) | `14 constructor(s) checked, 0 unprojected and unallowlisted` |
| `simple.exe test test/01_unit/compiler/parser/parser_bodyless_block_header_parity_spec.spl` | **PASS** (exit 0) | `outcome=OK declared>=4 executed=4 passed=4 failed=0` |
| `sh scripts/check/check-interpreter-extern-registry-gap.shs` | **FAIL** (exit 1) | `282 symbol(s) checked, 16 new, 0 stale — new: rt_file_view_close_v1 rt_file_view_device_v1 rt_file_view_inode_v1 rt_file_view_map_copy_v1 rt_file_view_map_ro_close_v1 rt_file_view_map_ro_open_v1 rt_file_view_map_ro_read_slice_v1 rt_file_view_map_ro_read_u32_le_v1 rt_file_view_map_ro_read_u64_le_v1 rt_file_view_map_ro_read_utf8_v1 rt_file_view_map_ro_size_v1 rt_file_view_mapping_supported_v1 rt_file_view_open_beneath_no_follow_v1 rt_file_view_pread_exact_v1 rt_file_view_prefetch_v1 rt_file_view_size_v1` |
| `sh scripts/check/check-sffi-v2-authority.shs` | NOT RUN | Linux gate; prior receipt on `90727ac933d145bfbdbbe693d6224f78f644f8c5` passed 40/40 guards |
| Rust `cargo test` / seed rebuild | NOT RUN | Deferred per heavy-build slot lock (`W2-2` owns sole local build slot) |

## 4. Acceptance Criteria Audit for `check_gates_remaining_red_2026-09-02`

1. `bodyless_parser_unit_spec` (`one_eligible`): **PASS** (prior `linux_aarch64` 4/4 + fresh `windows_x86_64` 4/4).
2. `bodyless_live_cli_parity` (`all_required_routes`, route `tip-stage4-full-cli`): **PASS** (existing `rcpt_p4b_bodyless_p4_20261218`, `linux_aarch64`, `f7bbffe2a51c937170c9ffa8ba303a12a28a675d`, 8/8, 0 divergent).
3. `static_check_gates_linux` (`all_required_routes`): **OPEN / PARTIAL** — `check-seed-extern-registry.shs` is now **PASS**, but `check-interpreter-extern-registry-gap.shs` is **FAIL** on HEAD (16 new `rt_file_view_*` symbols, out of scope for this lane), and `check-sffi-v2-authority.shs` was not re-run on Linux HEAD.

Because `static_check_gates_linux` is not fully green on HEAD, `check_gates_remaining_red_2026-09-02` remains `verification_pending` with blocker `blk_interp_extern_gap_file_view_20261222`.
