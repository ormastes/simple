# Self-hosted native: arithmetic on a record field, converted to an integer, gives 0

- Status: closed (2026-12-30, Lane A1 on `linux_aarch64`). Severity: P1. Date: 2026-12-30.
- Reproducer: `test/fixtures/native/field_arithmetic_to_int/main.spl`
- Spec: `test/01_unit/compiler/50.mir/field_arithmetic_to_int_spec.spl`

## Symptom

With `r: Ref?` narrowed by `is_none()`, `== nil` or similar:

| Form | Release tip before the fix |
| --- | --- |
| `(r.big + 1).to_i64()`, `(-r.big)`, `(r.big & 3)` with an `i64` field | read as a text, 0 |
| `val n = r.row + 1` then `n.to_i64()`, any integer field | read as a text, 0 |
| `(r.unwrap().big + 1).to_i64()`, `(r.inner.big + 1)`, `(r.xs[0] + 1)` with an `i64` value | read as a text, 0 |
| `(r.row + 1).to_i64()` and `(r.unwrap().row + 1).to_i64()` with an `i32` field | right |
| `r.big.to_i64()`, any `f64` field, `val u = r.unwrap()` first | right |

## Cause

`builtin_numeric_expr_kind` proves that an expression is a number from its
parts. It had no case for a record field, so `r.big + 1` was not proven, the
receiver was an untyped 64-bit word and `to_i64()` took it for a text
(`rt_string_to_int_lenient`). A narrower field was safe only in the direct form,
by its MIR type; a local made from it is a 64-bit word again.

## Fix

A field is now proven by its declared type (`field_read_declared_type_v1`), also when
its owner is a call, an element or another field, read through the optional layer
the source narrowed. A field that is not a declared number proves nothing.

Second change: an operand declared `i64?` counts as a number in arithmetic, which
unwraps it (`(r.opt + 1).to_i64()`, `(a + 1).to_i64()` with `a: i64?`; both gave 0).
Alone it still proves nothing. A generic field behind an optional is open:
`native_generic_field_arithmetic_behind_optional_to_int_2026-12-30`.

## Related forms that were wrong in 1.0.0-rc.89

rc.89 was cut from main and lacks the release fixes. On the release tip these are
right, and the spec now holds them: `.to_i64()` and `.to_i32()` of an `f64` field
(gave the raw bits), `val a = if c: 1 + n else: n` then `a.to_i64()` (gave 0), and a float local or field plus a constant, as in
`_round_half_away` of `src/lib/common/math/financial.spl` (fixed by
`2db85905710`, see `selfhosted_llvm_float_truncated_across_blocks_2026-12-22.md`).

## Verification (2026-12-30, Lane A1, `linux_aarch64`)

Closed on real Stage-2 LLVM native fixture execution plus unit & prevention specs on `spark-f0ce` (`linux_aarch64`):

- Fresh Stage-2 LLVM binary (`/home/yoon/.cache/vp-close-20261230/stage2/bin/simple`, built from `6092edd06d1c694e8d178b9288e4bdf03f578e97`, `sha256: d431057fd662765258af06769c15ea9d96dfc078616d4f344b93b167669d4d81`, contains `field_read_declared_type_v1`):
  `native-build --backend llvm --source test/fixtures/native/field_arithmetic_to_int --entry test/fixtures/native/field_arithmetic_to_int/main.spl -o <scratch>/b1.bin` -> `BUILD_RC=0` (`6.691s`), `<scratch>/b1.bin` -> `RUN_RC=0`, exact diff match with `expected.txt`.
- Fresh Stage-1 Rust seed (`/home/yoon/.cache/vp-close-20261230/cargo-target/bootstrap/simple`, `sha256: 60980a2cfab66e2bebc0577320c6d8957388314f3dbceda0153a3347b407bc21`) `--mode=interpreter --no-db` at `f192200e23c19d9b2d10f749006a86d4c80a80fa`:
  - `test/01_unit/compiler/50.mir/field_arithmetic_to_int_spec.spl`: `20 total, 20 passed, 0 failed` (`RC=0`, `136071ms`).
  - `test/01_unit/compiler/50.mir/field_arithmetic_to_int_prevention_spec.spl` (added): `3 total, 3 passed, 0 failed` (`RC=0`).
- Evidence: [vp_a1_stage2_fast_fixture_2026-12-30.md](evidence/vp_a1_stage2_fast_fixture_2026-12-30.md).
