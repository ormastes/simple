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

## Implementation (2026-12-11) — f32 x f64 fixed pending LLVM verification; f32 x int needs no change

**Rule (documented).** f32 x f64 is f64 in either operand order ("Float64
wins"): `test/01_unit/compiler/interpreter/f32_matrix_precision_spec.spl`
(`[f64] @ [f32] -> Float64 (Float64 wins over Float32)`, "matching scalar Mul
behaviour"), and the seed interpreter's scalar ops
(`interpreter/expr/ops.rs`: `(Float32, Float) -> Float`). An unsuffixed
float literal (`1.0`) is f64. The same spec pins int x f32 -> f32
(`[i64] @ [f32] -> Float32`), matching the interpreter's
`(Int, Float32) -> Float32` arms.

**Root cause (Rust seed).** `hir/lower/expr/operators.rs` typed a binop as its
LEFT operand when both sides were floats, so `h + 1.0` (`h: f32`) was HIR
F32 although every backend computes it in f64 (Cranelift `fpromote`, LLVM
`fmix_ext_*`). The LLVM vreg type map (`codegen/llvm/functions.rs`
`binop_result_type`) repeated the same left-operand rule. Fixed both: an
f32/f64 pair now has type F64. The pure-Simple MIR lowering already follows
the rule (`src/compiler/50.mir/_MirLoweringExpr/expr_dispatch.spl`, the
`left_f32 and (right_f64 or result_f64)` widening cast).

**f32 + int / f32 / int.** No longer split. On the current seed the interpreter
gives `g2 + 1` = `16777216.0` and `g2 / 24` = `699050.6875` (both f32, the
same as the compiled lanes and the documented int x f32 -> f32 rule). The f64 interpreter values in the
table above are not reproducible at `origin/release/1.0.0` (2026-12-11, `bin/simple.exe run`).

**Specs.** Reproducing: `test_lower_f32_plus_f64_literal_is_f64`
(`compiler/src/hir/lower/tests/expression_tests.rs`). Generalization:
`test_lower_mixed_float_width_binop_result_types` (every arithmetic op, both
orders, f64 literal on the left, unchanged f32 x f32 / f32 x int, f32-slot
binding/compound-assign still lowers) and
`llvm_binop_result_type_mixed_float_width_is_f64`
(`compiler/src/codegen/llvm/functions.rs`, `llvm` feature).

**Not run.** The `llvm`-feature test was not executed: this Windows host has
no LLVM 23 import library (`aya-llvm-sys` build.rs: `missing LLVM 23 C API
import library: C:/llvm/install\lib\libLLVM-23.dll.a`). No end-to-end LLVM
native-build of the repro program was run either. Run it on Linux with
`cargo test -p simple-compiler --features llvm --lib -- llvm_binop_result_type_mixed_float_width_is_f64`.
