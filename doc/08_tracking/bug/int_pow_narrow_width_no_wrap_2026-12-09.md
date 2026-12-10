# Integer `**` on a narrow type does not wrap at its own width (native)

Found reviewing `work/llvm-pow-f32-20261209` (2026-12-09). P3, open.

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
