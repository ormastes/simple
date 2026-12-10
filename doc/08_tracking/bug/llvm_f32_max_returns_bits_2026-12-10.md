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
