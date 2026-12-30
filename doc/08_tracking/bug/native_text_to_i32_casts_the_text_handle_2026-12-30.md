# Self-hosted native: `text.to_i32()` casts the text handle instead of parsing the text

- Id: native_text_to_i32_casts_the_text_handle_2026-12-30
- Status: closed (2026-12-30, Lane A1 on `linux_aarch64`).
- Seen with: 1.0.0-rc.89, Linux x86_64 (simple-ide native specs); a comment in `render_jobs.spl` names rc.71
- Reproducer: `test/fixtures/native/text_and_float_to_int/main.spl`

| `t.METHOD()`, t = "300" | Before |
|---|---|
| `to_i32`, `to_u32`, `to_u64` | a number from the address of the text, no error |
| `to_i8`, `to_i16`, `to_u16` | build stops: "unsupported LLVM value conversion from ptr" |
| `to_i64`, `to_f64` | right |

## Cause

The numeric conversion arm of `_MirLoweringExpr/method_calls_resolution_v1.spl` had a text case for
`to_u8` only. For every other width it cast the receiver, which is the text handle.

## Fix

A proven text receiver goes through `lower_text_parse_to_numeric` (the parse of `to_i64()`), and the
number is then narrowed. The result is that of `to_i64().to_i32()`: a number that does not fit wraps,
as in the seed JIT. The self-hosted interpreter knew only `to_i32`, unwrapped; it now has every width
except `to_u8`.

Specs: `test/01_unit/compiler/50.mir/text_to_fixed_width_int_spec.spl` (LLVM IR built with clang and
run; the C side stands in for the text runtime) and
`test/01_unit/compiler/backend/interpreter_text_ord_spec.spl`.

## Still different between engines

- `"65".to_u8()`: self-hosted native takes the first byte (54), as `text_to_u8_and_void_conversion_spec`
  requires for `for ch in name: ch.to_u8()`. The seed JIT parses (65). Both interpreters have no such method.
- The seed interpreter does not wrap (`"300".to_i8()` is 300) and has no `to_u16`, `to_u32`, `to_u64` on text.
- `"a".to_i64()` is 97 in the seed and 0 with `rt_string_to_int_lenient`.
- `text.to_int()` is `i64?`. The seed refuses to use it as a plain `i64` (E1003). rc.89 native accepted
  that and gave the tagged value (300 -> 2400). Not looked into on the release tip.

## Verification (2026-12-30, Lane A1, `linux_aarch64`)

Closed on real Stage-2 LLVM native fixture execution plus unit specs on `spark-f0ce` (`linux_aarch64`):

- Fresh Stage-2 LLVM binary (`/home/yoon/.cache/vp-close-20261230/stage2/bin/simple`, built from `6092edd06d1c694e8d178b9288e4bdf03f578e97`, `sha256: d431057fd662765258af06769c15ea9d96dfc078616d4f344b93b167669d4d81`, contains `lower_text_parse_to_numeric`):
  `native-build --backend llvm --source test/fixtures/native/text_and_float_to_int --entry test/fixtures/native/text_and_float_to_int/main.spl -o <scratch>/b2.bin` -> `BUILD_RC=0` (`1.891s`), `<scratch>/b2.bin` -> `RUN_RC=0`, exact diff match with `expected.txt`.
- Fresh Stage-1 Rust seed (`/home/yoon/.cache/vp-close-20261230/cargo-target/bootstrap/simple`, `sha256: 60980a2cfab66e2bebc0577320c6d8957388314f3dbceda0153a3347b407bc21`) `--mode=interpreter --no-db` at `f192200e23c19d9b2d10f749006a86d4c80a80fa`:
  - `test/01_unit/compiler/50.mir/text_to_fixed_width_int_spec.spl`: `11 total, 11 passed, 0 failed` (`RC=0`, `66746ms`).
  - `test/01_unit/compiler/backend/interpreter_text_ord_spec.spl`: `5 total, 5 passed, 0 failed` (`RC=0`, `6110ms`).
- Evidence: [vp_a1_stage2_fast_fixture_2026-12-30.md](evidence/vp_a1_stage2_fast_fixture_2026-12-30.md).
