# Wave 3 Lane 14 — Verification-Pending Bug Closure Evidence (2026-12-22)

- **Lane:** `wave3-lane14`
- **Base commit:** `14a0779ff03637ff2035c2c3212c0b8dfc312107` (`origin/release/1.0.0`, post-`#19649`)
- **Host:** `linux_aarch64`
- **Disposable Rust seed (`--features llvm`, built from `14a0779ff03637ff2035c2c3212c0b8dfc312107`):** SHA-256 `45c320ffa853a405de429dcfae75ad2dcb1133148f9efab31dd024041a28a91d` (`release` profile, LLVM 23)

## Summary

| Bug ID | Severity | Fix Commit | Disposition | Result |
|---|---|---|---|---|
| `f32_literal_operand_keeps_f64_width_2026-12-22` | P1 | `aaa76f271ae` | `closed` (`fixed`) | 4/4 lanes identical + 2 specs PASS (2/2, 2/2) |
| `seed_i32_extern_return_not_sign_extended_2026-12-22` | P1 | `275b06ea2b7` | `closed` (`fixed`) | 4/4 lanes identical + 2 specs PASS (2/2, 2/2) |
| `seed_llvm_extern_f64_return_read_as_word_2026-12-22` | P1 | `351eadd1a28` | `closed` (`fixed`) | 4/4 lanes identical + `cargo test` 1/1 PASS + 2 specs PASS (2/2, 2/2) |
| `seed_llvm_int_narrowing_cast_is_noop_2026-12-22` | P1 | `d686c39cbb0` | `closed` (`fixed`) | 4/4 lanes identical + `cargo test` 1/1 PASS + 2 specs PASS (2/2, 2/2) |
| `seed_import_alias_rebound_by_same_named_class_2026-12-22` | P1 | landed on `release/1.0.0` | `closed` (`fixed`) | `cargo test` 3/3 PASS + 2 specs PASS (4/4, 3/3) |

## Four-Lane Probe Matrix (16/16 Identical, `rc=0`)

Every probe ran under `interpreter`, strict `jit` (`SIMPLE_JIT_STRICT=1`), `cranelift` native (`native-build --entry-closure --backend cranelift`), and real `llvm` native (`native-build --entry-closure --backend llvm`) on seed `45c320ffa853a405de429dcfae75ad2dcb1133148f9efab31dd024041a28a91d`:

| Probe | Output (all 4 lanes byte-identical) | Exit |
|---|---|---:|
| `probe_f32` | `same=true sum=true zero=true arg=true wide=0.10000000149011612` | `0` |
| `probe_i32` | `direct=-1 true local=-1 true wide=-1 wrap=-1 true` | `0` |
| `probe_f64_ret` | `sqrt=1.118033988749895 floor=1.0 pow=1.5625` | `0` |
| `probe_narrow` | `u8=44 i8=-56 i16=-25536 i32=-1` | `0` |

## Rust Compiler Unit Tests (`--release -p simple-compiler --lib --features llvm`)

`test result: ok. 5 passed; 0 failed; 0 ignored; 0 measured; 6470 filtered out; finished in 0.02s` (`rc=0`):

- `codegen::llvm::functions::tests::extern_runtime_f64_return_is_declared_as_double ... ok`
- `codegen::llvm::functions::casts::tests::llvm_int_narrowing_cast_drops_the_high_bits ... ok`
- `hir::lower::tests::call_site_arity_tests::aliased_import_keeps_its_class_when_a_same_named_class_is_also_imported ... ok`
- `hir::lower::tests::call_site_arity_tests::aliased_import_still_checks_arity_against_its_own_class ... ok`
- `hir::types::tests::update_named_over_import_alias_does_not_rewrite_the_aliased_class ... ok`

## Simple Specs (10/10 PASS, 23/23 Assertions, `rc=0`)

| Spec | Verdict |
|---|---|
| `test/01_unit/compiler/jit/float_literal_f32_width_spec.spl` | `outcome=OK executed=2 passed=2 failed=0` |
| `test/01_unit/compiler/jit/f32_interpolation_digits_spec.spl` | `outcome=OK executed=2 passed=2 failed=0` |
| `test/01_unit/compiler/jit/seed_i32_extern_return_sign_spec.spl` | `outcome=OK executed=2 passed=2 failed=0` |
| `test/01_unit/compiler/jit/seed_i32_extern_return_sign_prevention_spec.spl` (added) | `outcome=OK executed=2 passed=2 failed=0` |
| `test/01_unit/compiler/jit/seed_llvm_extern_f64_return_repro_spec.spl` (added) | `outcome=OK executed=2 passed=2 failed=0` |
| `test/01_unit/compiler/jit/seed_llvm_extern_f64_return_prevention_spec.spl` (added) | `outcome=OK executed=2 passed=2 failed=0` |
| `test/01_unit/compiler/jit/seed_llvm_int_narrowing_cast_repro_spec.spl` (added) | `outcome=OK executed=2 passed=2 failed=0` |
| `test/01_unit/compiler/jit/seed_llvm_int_narrowing_cast_prevention_spec.spl` (added) | `outcome=OK executed=2 passed=2 failed=0` |
| `test/01_unit/compiler/20.hir/import_alias_same_named_class_spec.spl` | `outcome=OK executed=4 passed=4 failed=0` |
| `test/01_unit/compiler/hir/phase3_io_import_alias_regression_spec.spl` | `outcome=OK executed=3 passed=3 failed=0` |

Note: `seed_import_alias_rebound_by_same_named_class_2026-12-22` has no separate `doc/08_tracking/bug/<id>.md` file; this evidence doc serves as its `review_ref`.
