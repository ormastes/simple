# Integer `**` on a narrow type does not wrap at its own width (native)

Found reviewing `work/llvm-pow-f32-20261209` (2026-12-09). P3, **verification_pending** (source fixed 2026-12-11, `work/subsystem1-seed-numeric-20261211`; awaiting LLVM-native execution receipt).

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

## Wave I1 Verification (2026-12-21, HELD `verification_pending`)

- Host: `linux_aarch64`, base `ec3a81ca2d421df1d3d027f71ec4217c8ce04626`, tip Rust seed `<tip-seed>` (SHA-256 `c72b931ea488489cc2d7e59a71ba7650acdd5d572a24d64ab5dee90f9a16fc0e`).
- Interpreter, strict Cranelift JIT, and Cranelift native (`compile --native --backend=cranelift`) all wrap narrow widths cleanly: `u8=0 0`, `u16=0 u32=0`, `i32=0 -2147479015` (`RC=0`).
- `int_pow_semantics_parity_spec.spl`: 2/4 pass under default env (bootstrap-seed stderr warning banner fails `expect(err).to_equal("")`); 4/4 pass with `SIMPLE_RUST_SEED_WARNING=0` (`RC=0`). `llvm_integer_pow_wrap_spec.spl`: 1/1 pass (`RC=0`).
- **Held:** LLVM native backend is unavailable in `<tip-seed>` (`error: native backend 'llvm' is not available in this build; rebuild with --features llvm or use --backend cranelift`), and `native-build --backend=llvm` on a `/tmp` entry exits 0 at `SCV-E-ADMISSION` without an artifact. Evidence: `doc/08_tracking/evidence/wave_i1_p3_seed_jit_rt_2026-12-21.md`.
