# Wave O1 Evidence — Wide-Int Boxing Fixes (`runtime_from_int_still_truncates_61bit_2026-08-17`)

- **Date:** 2026-12-22
- **Lane:** O1 (`wave-h-rust-fixer`)
- **Branch:** `work/rel100-carbon-wave-o1-rust-box-int-wide-20261222`
- **Base SHA:** `e884b5cb2911625f48d82396a800d86e74ad9ae2`
- **Environment:** `linux_aarch64_gb10` (`Linux 6.17.0-1032-nvidia aarch64`, LLVM `23.1.0`)
- **Base seed SHA-256:** `a8f042a865d3ff529da55ac11b299f76e706df66f61d987166fbea1752ef39e1`
- **Rebuilt bootstrap seed SHA-256:** `b971462491a23d668f82529274bed61f1fa738cad10d7ef8bcfbb326270668d5`
- **Disposition:** `verification_pending` (honest hold — LLVM AOT end-to-end execution not yet run)

## Rust Fixes Applied

1. **`src/compiler_rust/compiler/src/codegen/mir_interpreter.rs` (`emit_box_int`, `emit_unbox_int`)**
   - Replaced open-coded `self.get(value) << 3` with `simple_runtime::value::RuntimeValue::from_int(self.get(value)).to_raw() as i64`.
   - Replaced open-coded `self.get(value) >> 3` with `simple_runtime::value::RuntimeValue::from_raw(self.get(value) as u64).as_int()`.
   - Inline 61-bit signed values keep the exact `(v << 3) | TAG_INT(0)` encoding; wide values (`>= 2^60` or `< -2^60`) are heap-boxed via `HeapInt` and decoded without truncation.

2. **`src/compiler_rust/compiler/src/codegen/codegen_shared_tests/interpreter_tests.rs`**
   - Added `interpreter_value_checks::box_unbox_int_wide_roundtrip` covering inline boundaries (`0`, `42`, `-1`, `(1i64 << 60) - 1`, `-(1i64 << 60)`) and wide values (`1i64 << 60`, `-(1i64 << 60) - 1`, `1i64 << 62`, `i64::MAX`, `i64::MIN`).

3. **`src/compiler_rust/compiler/src/codegen/llvm/emitter.rs` (`emit_box_int`)**
   - Replaced open-coded `build_left_shift(int_v, three, "box_shl")` for 64-bit runtime ints (`rv_width == 64`) with `self.call_runtime("rt_value_int", &[int_v.into()])?`, matching `codegen/llvm/functions.rs` (`MirInst::BoxInt`) and symmetric to `emit_unbox_int` calling `build_unbox_int_value` (`rt_value_unbox_int`).
   - Kept the shift fallback strictly for non-64-bit targets, matching `functions.rs`.
   - Note: an earlier tracking note described `llvm/emitter.rs` as SIMD-dispatch-only; in fact `LlvmEmitter` is constructed directly in `codegen/llvm/functions.rs:4433`.

## Remaining Unchanged Site (Audit Note)

- `src/compiler_rust/compiler/src/codegen/llvm/backend_core.rs:1114` still emits `build_left_shift(raw, shift, "box")` for global array literal initializers (commented "Box small ints"). Left untouched to keep this lane strictly scoped to `mir_interpreter.rs` and `llvm/emitter.rs`; should be audited/fixed if wide integer constants can reach global array init.

## Verification Commands & Verbatim Results

All Cargo commands ran serially inside `systemd-run --user --scope -p MemoryMax=8G` with `CARGO_BUILD_JOBS=2` and the lane's isolated target directory.

### 1. Runtime wide-int roundtrip suite

```
cargo test --manifest-path src/compiler_rust/Cargo.toml --release -p simple-runtime --test boxed_int_wide_roundtrip
```

```
running 7 tests
test fits_inline_int_matches_the_actual_inline_capacity ... ok
test every_i64_survives_the_inline_boundary ... ok
test rt_value_raw_i64_decodes_signed_wide_sffi_results ... ok
test rt_value_unbox_int_decodes_the_wide_box ... ok
test the_inline_boundary_is_exactly_where_it_is_claimed_to_be ... ok
test wide_boxes_compare_by_value_not_by_pointer ... ok
test wide_ints_from_the_bug_report_roundtrip ... ok

test result: ok. 7 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.00s
RC=0
```

### 2. Compiler MIR interpreter tests (including new wide-int test)

```
cargo test --manifest-path src/compiler_rust/Cargo.toml -p simple-compiler --lib codegen::codegen_shared_tests::interpreter_tests
```

```
running 40 tests
...
test codegen::codegen_shared_tests::interpreter_tests::interpreter_value_checks::box_unbox_int_roundtrip ... ok
test codegen::codegen_shared_tests::interpreter_tests::interpreter_value_checks::box_unbox_int_wide_roundtrip ... ok

test result: ok. 40 passed; 0 failed; 0 ignored; 0 measured; 6294 filtered out; finished in 0.00s
RC=0
```

### 3. Bootstrap seed rebuild

```
cargo build --manifest-path src/compiler_rust/Cargo.toml --profile bootstrap -p simple-driver --bin simple
```

```
Finished `bootstrap` profile [optimized] target(s) in 2m 46s
RC=0
sha256:b971462491a23d668f82529274bed61f1fa738cad10d7ef8bcfbb326270668d5
```

### 4. Simple wide-int unit specs on rebuilt seed

```
SIMPLE_BIN=<rebuilt-seed> SIMPLE_LIB=src <rebuilt-seed> test test/01_unit/compiler/codegen/wide_int_box_roundtrip_class_spec.spl
SPEC FILE VERDICT: test/01_unit/compiler/codegen/wide_int_box_roundtrip_class_spec.spl outcome=OK declared>=3 executed=3 passed=3 failed=0 skipped=0 blocked=0 dropped=0
Results: 3 total, 3 passed, 0 failed
RC1=0

SIMPLE_BIN=<rebuilt-seed> SIMPLE_LIB=src <rebuilt-seed> test test/01_unit/compiler/codegen/wide_int_boundary_class_spec.spl
SPEC FILE VERDICT: test/01_unit/compiler/codegen/wide_int_boundary_class_spec.spl outcome=OK declared>=3 executed=3 passed=3 failed=0 skipped=0 blocked=0 dropped=0
Results: 3 total, 3 passed, 0 failed
RC2=0
```

### 5. LLVM feature compile check (verifying `llvm/emitter.rs`)

```
LLVM_SYS_231_PREFIX=<llvm-23-prefix> cargo check --manifest-path src/compiler_rust/Cargo.toml -p simple-compiler --features llvm
```

```
warning: aya-llvm-sys@231.0.0-rc2: LLVM 23.1.0 admitted by major 23 (reference 23.1.1)
...
warning: `simple-compiler` (lib) generated 11 warnings (run `cargo fix --lib -p simple-compiler` to apply 3 suggestions)
Finished `dev` profile [unoptimized + debuginfo] target(s) in 52.01s
RC=0
```

Zero errors and zero warnings in `compiler/src/codegen/llvm/emitter.rs`.

## Why Still Held at `verification_pending`

- Although LLVM 23.1.0 headers/libraries are present on this host and `cargo check -p simple-compiler --features llvm` succeeds, the acceptance criterion `crit_llvm_aot_and_cargo_test` requires `route_ref=llvm_aot` end-to-end execution of an LLVM AOT-compiled binary (linking LLVM statically into `simple-driver` exceeds the conservative 8 GiB bootstrap lane scope and was not built here).
- `src/compiler_rust/compiler/src/codegen/llvm/backend_core.rs:1114` remains an unaudited global-array-init `<< 3` site.
- Blocker `blk_w3b_llvm_aot_and_cargo_boxed_int` is therefore narrowed strictly to LLVM AOT end-to-end wide-int execution (and auditing `backend_core.rs:1114`).
