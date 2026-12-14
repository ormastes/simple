# LLVM native: f32 `g.max(h)` returns the f64 bits as an integer

Found reviewing `work/llvm-pow-f32-20261209` (2026-12-10). Measured on that branch's seed. P2, open.

```simple
fn main():
    val g: f32 = 1.25
    val h: f32 = -0.375
    val m: f32 = g.max(h)
    print "{m} {g.min(h)} {h.abs()}"
```

Interpreter, JIT, Cranelift native: `1.25 -0.375 0.375`. LLVM native:
`4608308318706860032.0 -0.375 0.375` (`0x3FF4000000000000` = the f64 bits
of 1.25, converted as an integer). Base `6626b24708d` printed `1.0` (reviewer's
measurement), also
wrong. `min` and `abs` are right, so the `max` method result reaches the
f32 slot as an integer word that is value-converted. Not investigated.

## Fixed 2026-12-13

LLVM register inference looked for binary methods inside the zero-argument
branch. The receiver is separate, so these methods take one explicit argument.
The untyped result went through an integer slot and a signed integer-to-float
conversion. The linked compiler-library fixture reproduced this before the
change and printed both expected lines afterward. The LLVM integration test
guards the conversion directly. The Stage 2 system test also covers reversed
inputs, negative inputs, and the original controls.
