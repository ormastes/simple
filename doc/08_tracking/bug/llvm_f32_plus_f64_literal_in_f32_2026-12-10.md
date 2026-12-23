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

## Decision 13 (2026-12-23): a plain literal beside an f32 is f32

This reverses, for a literal only, the rule of 2026-12-11 above. A plain literal has no type of its own beside a typed operand: `g + 1.0`, `1.0 + g`, `g == 0.1` and `g / 24` are f32 for an f32 `g`, for `+ - * / % **` and the six comparisons, with the literal negated or in parentheses. An expression of two literals, an untyped `val K = 1.0` and a suffixed literal are f64, and f32 beside f64 still widens to f64. An integer literal that f32 cannot hold exactly is a compile error (`E-HIR-F32-LITERAL`).

Self-hosted lanes (done, `rel100-value-gaps4-c21f`):

- HIR lowering (`20.hir/hir_lowering/statements.spl`, `f32_literal_operand_v1`, called from the binary arm of `expression_core.spl`) writes the literal as a cast to f32, so MIR and both backends read one type and the widening cast of `50.mir/_MirLoweringExpr/expr_dispatch.spl` has nothing to widen. Arithmetic of two f32 operands carries the f32 type, so a literal beside the result is f32 too.
- HIR interpreter: an f32 result is rounded to f32 (`interp_round_f32_result`); before, `16777216.0f32 + 1.0f32` was 16777217. Float `%` was missing there (`invalid operands for %`) and is added.

Spec `test/01_unit/compiler/mir/f32_literal_operand_type_spec.spl`, each program on the HIR interpreter and as LLVM IR built with clang, on the Rust seed (sha256 471f3e4839dc) running `src/compiler` as source: 3 of 10 before, 10 of 10 after. Before, both lanes gave the f64 answers (-1999999999, 16777217), also for `g + 1` and `g / 24` with `g` a call result.

Rust seed (source and tests written, **not built and not run**; the seed follows with its next redeploy): `hir/lower/expr/operators.rs` casts the literal in `lower_binary`, so `binop_result_type` and the Cranelift promote path see f32 beside f32 and need no change; `interpreter/expr/ops.rs` takes a left literal as f32 when the right side turns out f32. `test_lower_f32_plus_f64_literal_is_f64` is now `test_lower_f32_plus_f64_literal_is_f32`; `test_lower_mixed_float_width_binop_result_types` keeps f64 for typed operands and expects f32 for the literal.

Not decided and not changed: the implicit f64 to f32 store (`val y: f32 = <f64 expression>`).

Open until the twelve examples agree on LLVM and Cranelift native binaries of a self-hosted compiler and on the redeployed seed.
