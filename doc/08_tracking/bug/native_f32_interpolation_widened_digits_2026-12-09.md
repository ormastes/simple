# Native lanes print an f32 with its f64-widened digits

Found reviewing `work/llvm-pow-f32-20261209` (2026-12-09). P3, open.

```simple
fn twice(x: f32) -> f32:
    x + x
fn main():
    print "{twice(0.1)}"
```

Cranelift native and LLVM native print `0.20000000298023224` (the f32 value
widened to f64 and printed with f64 shortest-repr digits). An f32 should
print the shortest digits that round-trip at f32 precision (`0.2`). Values
exactly representable in f32 (1.5, 7.0) are unaffected, which is why
`test/fixtures/native/pow_f32_matrix` only uses those.

Measured 2026-12-09 on the `work/llvm-pow-f32-20261209` seed: interpreter and
JIT print `0.2`; Cranelift native and LLVM native print
`0.20000000298023224`. Same class: an f32 loop accumulator prints `-0.65` vs
`-0.6499999761581421`, and an f32 `sqrt` result prints `1.118033988749895`
(interpreter, computed at f64) vs `1.1180340051651` (native, at f32) — the
interpreter may not round f32 arithmetic to f32 at all.
