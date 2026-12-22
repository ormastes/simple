# Cranelift (JIT and native): an f32 enum payload reads 0.0

Status: FIXED (P2) — 2026-12-22 (`lane-vp-3`, `linux_aarch64`, `205bda09dc5ef79bfad6f29845e0e35584c1748b`): Cranelift JIT (`f32_enum_payload_tail_match_jit_spec.spl` 4/4, `f32_payload_merge_shapes_jit_spec.spl` 6/6), parity (`float_backend_parity_spec.spl` 6/6), and Cranelift native AOT (`compile --native --backend=cranelift` standalone ARM64 ELF printing `1.25 0.5`, `f32_enum_payload_cranelift_native_spec.spl` 2/2) all PASS (`doc/08_tracking/evidence/lane_vp3_jit_interp_runtime_closures_2026-12-22.md`).
Refreshed 2026-12-22 on Windows x86-64 (`351bd663b0b347f6f3f6a3f826a2c9adffab923f`, `doc/08_tracking/evidence/goal_easy_f32_native_2026-12-22.md`): source fix is present in `lowering_stmt.rs`, but the available Windows Rust seed (`3643a5c531ad38988479da82b235f8fcdf310e7d`, 2026-12-10) predates the 2026-12-11/2026-12-12 fix and `compile --native --backend=cranelift` fails to link (`undefined symbol: __declspec(dllimport)` with VS `lld`). Kept `verification_pending`.
Refreshed 2026-12-21 on tip-rebuilt Rust seed (`b85c5cfd21cb5af6d010806dcedfbfe85bd34b2d4868b7bc4d04e74952c36d6e`, `doc/08_tracking/evidence/wave_e1_jit_vp_closures_2026-12-21.md`). Live strict Cranelift JIT (`jit=true`) == interpreter (`jit=false`): `1.25 0.5`; `f32_enum_payload_tail_match_jit_spec.spl` 4/4 PASS (strict JIT); `f32_payload_merge_shapes_jit_spec.spl` 6/6 PASS (strict JIT); `float_backend_parity_spec.spl` 6/6 PASS. Kept `verification_pending` because Cranelift native lane (explicitly held open in db log 2) remains unverified in this JIT wave.

Found reviewing `work/llvm-pow-f32-20261209` (2026-12-10). Measured on that branch's seed. Originally filed as P2, open (prior status).

```simple
enum E:
    A(f32)
    B
fn pay(e: E) -> f32:
    match e:
        E.A(v): v
        E.B: 0.5
fn main():
    val g: f32 = 1.25
    print "{pay(E.A(g))} {pay(E.B)}"
```

Interpreter and LLVM native: `1.25 0.5`. Cranelift JIT and Cranelift
native: `0.0 0.0` (even the `E.B` arm's literal 0.5 reads 0.0, so the
f32 return of the match is lost too, not only the payload). Not
investigated.

## Root cause and fix (2026-12-11, `kimi-win-rel100-sub1-716bd966`)

Reproduced on Windows x86-64 (`x86_64-pc-windows-gnu`). `SIMPLE_DUMP_MIR=pay`
showed the tail `match` lowering to a `__if_merge_*` local typed `I64`: arm 1
(`E.A(v): v`) produced `F32` (`TypeId(10)`), while arm 2 (`E.B: 0.5`) produced
`F64` (`TypeId(11)`, unsuffixed float literal). `if_merge_local_ty` in
`mir/lower/lowering_stmt.rs` only handled identical float types or float+int,
so `F32`+`F64` fell back to `I64` and `compile_store` zeroed both arms.
`if_merge_local_ty` now widens `F32`+`F64` to `F64`, and
`if_merge_int_arm_to_float` emits the `F32 -> F64` cast before the merge store
(matching how `arm_only` already merged two `F64` literals and demoted on
return). Regression tests: `compiler/tests/f32_tail_match_merge_jit.rs`,
`mir::lower::tests::seed_regression_tests::tail_match_merge_slot_widens_f32_payload_and_f64_literal_to_f64`,
and `test/01_unit/compiler/95.interp/interpreter/float_backend_parity_spec.spl`.

## 2026-12-22 verification (linux_x86_64)

Independent x86_64 confirmation of the closure above. Seed Cranelift native build prints 1.25 0.5; f32_enum_payload_tail_match_jit_spec.spl 4/4 and f32_payload_merge_shapes_jit_spec.spl 6/6 PASS on strict JIT.

Compiler source `3197bf1c1ab590d5eab8c6421a7bed2d05eb3b73`; details in `doc/08_tracking/evidence/rel100_bug_verify_2026-12-22.md`.
