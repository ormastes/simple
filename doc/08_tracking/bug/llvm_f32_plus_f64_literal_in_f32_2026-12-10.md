# Native lanes disagree with the interpreter on f32 arithmetic precision

Found reviewing `work/llvm-pow-f32-20261209` (2026-12-10). Measured on that branch's seed. P3, open.

```simple
fn main():
    val e: i32 = -2000000000
    val g: f32 = 16777216.0
    val h = e as f32
    print "{(e as f32) + 1.0} {h + 1.0} {g + 1.0} {g + 1} {(g + 1.0) as f64} {g * 1.0000001}"
```

| lane | output |
|---|---|
| interpreter | `-1999999999.0 -1999999999.0 16777217.0 16777217.0 16777217.0 16777217.6777216` |
| JIT, Cranelift native | `-1999999999.0 -1999999999.0 16777217.0 16777216.0 16777217.0 16777217.6777216` |
| LLVM native | `-2000000000.0 -2000000000.0 16777216.0 16777216.0 16777216.0 16777218.0` |

LLVM computes f32 + f64-literal in f32; the interpreter and Cranelift promote
to f64. f32 + INT (`g + 1`) is f32 on every compiled lane but f64 in the
interpreter, and `g / n` (f32 / int) is `0.4166666567325592` on JIT,
Cranelift and LLVM vs `0.4166666666666667` in the interpreter. Needs one
rule for the result type of mixed f32 arithmetic, applied to all lanes. See
also `native_f32_interpolation_widened_digits_2026-12-09.md`.
