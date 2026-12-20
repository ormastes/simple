# Integer `**` on a narrow type does not wrap at its own width (native)

Found reviewing `work/llvm-pow-f32-20261209` (2026-12-09). P3, **fixed** (2026-12-11, `work/subsystem1-seed-numeric-20261211`).

```simple
fn ipu8(b: u8, e: u8) -> u8:
    b ** e
fn main():
    print "{ipu8(2, 8)}"
```

Interpreter prints `0` (u8 wraps); Cranelift native and LLVM native print
`256`. The native lanes compute `**` in the 64-bit runtime word and never
narrow the result to the declared width (Cranelift `narrow_arith_width`
excludes Pow; LLVM `build_int_pow` multiplies at i64). Measured: `ipu8(2, 8)`
and `ipu8(16, 2)` are `0 0` on the interpreter, `256 256` on both native lanes. Same for `i32`.
Fix: narrow the pow result to the operand's declared width in both backends,
as for the other narrow arithmetic ops.

## Resolution (2026-12-11)

- Cranelift `narrow_arith_width` (`codegen/instr/core.rs`) now accepts
  `BinOp::Pow` alongside `Add | Sub | Mul | Div`.
- LLVM `compile_binop` (`codegen/llvm/instructions.rs`) now includes
  `BinOp::Pow` in the `normalize_integer_width` result match (source-only;
  LLVM is not built on the Windows verification host).
- Rust interpreter (`interpreter/expr/ops.rs`): `static_int_width` now
  includes `BinOp::Pow` (so unannotated `i32` locals narrow), and the general
  `BinOp::Pow` arm uses `uint_arith_wrap_width` + `wrap_uint` for unsigned
  operands (`u8`/`u16`/`u32`) and `wrapping_pow` otherwise.

Tests: `src/compiler_rust/compiler/tests/int_pow_lane_parity.rs` and
`test/01_unit/compiler/95.interp/interpreter/int_pow_semantics_parity_spec.spl`.
