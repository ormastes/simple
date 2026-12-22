# Wave 3 Lane 25 — Rust `src/compiler_rust` LLVM AOT Wide-Int Verification & Closure (2026-12-22)

- **Host:** `linux_aarch64` (LLVM `23.1.0`, LLD `23.1.2`, clang `23.1.0`)
- **Base SHA:** `517e56760ba67cf697454f4addcdcfd7405bc83b`
- **Rust `libsimple_runtime.a` (release):** `sha256:d8775ed51b9a4b95ba23e35c2f77940db0ece10ed03f16b8659aef3d17a2d7a8`
- **Tip seed binary:** `sha256:8fa24ec3f70f7103e1b59f238edf6d55e88568f2faa5bcbda5d64ee35d58eb11`

## Closed (1 bug — P3, `common` / `runtime.memory` / `reviewed`)

### `runtime_from_int_still_truncates_61bit_2026-08-17`
- **Disposition:** `fixed` -> `closed` (`tracking close --dry-run`: `verdict: allowed_common_global`, `DRY_RC=0`).
- **Remaining blocker cleared (`blk_w3b_llvm_aot_and_cargo_boxed_int`):** Genuine end-to-end **`src/compiler_rust` `--features llvm` AOT** object emission (`LlvmBackend::emit_object`), static linking against release `libsimple_runtime.a` (`RuntimeValue::from_int` / `rt_value_int` / `rt_value_as_int` / `rt_array_get`) with `clang-23`, and standalone `linux_aarch64` ELF execution across all wide 64-bit boundary values (`2^60`, `-2^60 - 1`, `2^61`, `2^62`, `i64::MAX`, `i64::MIN`, `0`, `-1`, `42`) covering `MirInst::BoxInt`+`UnboxInt`, `MirInst::BoxInt`+`rt_value_as_int`, and `generate_module_init` global `[i64]` array initialization.

## Primary Verification Evidence (`src/compiler_rust` LLVM AOT + Rust Runtime)

### 1. New Regression Test — `llvm_aot_wide_int_object_executes_against_rust_runtime`
- **File:** `src/compiler_rust/compiler/src/codegen/llvm/functions.rs`
- **Command:** `cargo --locked test --manifest-path src/compiler_rust/Cargo.toml -p simple-compiler --features llvm --lib -- --nocapture llvm_aot_wide_int_object_executes_against_rust_runtime shared_emitter_box_int_uses_runtime_helper global_wide_int_array_init_uses_rt_value_int` (with `SIMPLE_RUNTIME_STATICLIB` pointing to release `libsimple_runtime.a`, `CC=clang-23`, `MemoryMax=12G`)
- **Result:** **3/3 PASS** (`0.55s`):
  - `shared_emitter_box_int_uses_runtime_helper`: `ok`
  - `global_wide_int_array_init_uses_rt_value_int`: `ok`
  - `llvm_aot_wide_int_object_executes_against_rust_runtime`: `ok` — `BOX_OK 0..8` (`1152921504606846976`, `-1152921504606846977`, `2305843009213693952`, `4611686018427387904`, `9223372036854775807`, `-9223372036854775808`, `0`, `-1`, `42`) and `GLOBAL_OK 0..5` (all 6 wide `[i64]` global array elements) -> `RUST_LLVM_AOT_WIDE_INT: ALL PASS`.
- Note: When `SIMPLE_RUNTIME_STATICLIB` is unset, `llvm_aot_wide_int_object_executes_against_rust_runtime` returns early cleanly so standalone `cargo test -p simple-compiler --features llvm --lib` stays self-contained.

### 2. Rust Runtime Integration Test — `boxed_int_wide_roundtrip`
- **Command:** `cargo --locked test --manifest-path src/compiler_rust/Cargo.toml --release -p simple-runtime --test boxed_int_wide_roundtrip`
- **Result:** **7/7 PASS** (`0.01s`).

### 3. Tip Seed Unit Specs (`MemoryMax=4G`, `MemorySwapMax=0`)
- `test/01_unit/compiler/codegen/wide_int_box_roundtrip_class_spec.spl`: **3/3 PASS** (`RC=0`)
- `test/01_unit/compiler/codegen/wide_int_boundary_class_spec.spl`: **3/3 PASS** (`RC=0`)

- **Close evidence:** `reproducer=test/01_unit/compiler/codegen/wide_int_box_roundtrip_class_spec.spl`, `prevention=test/01_unit/compiler/codegen/wide_int_boundary_class_spec.spl`.

## Supplementary Pure-Simple `rc.78` Shipping-Lane Check (prebuilt earlier snapshot, not used as Rust `compiler_rust` closure receipt)

- Prebuilt self-hosted `rc.78` (`simple-runtime` `sha256:737153014fed8853d82bcb003a9786ddc26317362cd1adb2531edc4f75829a08`, built from an earlier snapshot than `517e56760ba67cf697454f4addcdcfd7405bc83b`) `native-build --backend llvm --mode one-binary` (`clang 23.1.0`, `LLD 23.1.2`):
  - `probe_wide_int_boundary_jit.spl` (`sha256:e60622ecce3f334df11458d4a573eed8985666ba1d011f167dc86dc1f70eb0ec`): 22/22 PASS (`RUN_RC=0`).
  - `probe_wide_int_box_roundtrip.spl` (`sha256:64c89ca8d2987b44f94e96cfd21d69983a6d33219fea392dccdb7d320c85730e`): 15/15 PASS + exact `INTERP_*` decimals (`RUN2_RC=0`).
  - Global `[i64]` array init & wide-int arithmetic probe (`sha256:bdce4058fdbd4af1e8b5cf2b92108edbbabc1573150a41d20287ba608448f8b9`): 12/12 exact decimals (`RUN3_RC=0`).
