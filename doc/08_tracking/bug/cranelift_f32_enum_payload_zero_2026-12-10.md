# Cranelift (JIT and native): an f32 enum payload reads 0.0

Found reviewing `work/llvm-pow-f32-20261209` (2026-12-10). Measured on that branch's seed. P2, open.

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
