# LLVM native: integer `a ** b` returns `a`

Found while reviewing the LLVM f64-to-int fix
(`llvm_f64_to_int_returns_ieee_bits_2026-12-09.md`). P2, wrong value, open.

## Repro

```simple
fn main():
    val n = -7
    print "pow {n ** 2} {3 ** 2}"
```

| lane | output |
|---|---|
| interpreter | `pow 49 9` |
| Cranelift JIT | `pow 49 9` |
| Cranelift native | `pow 49 9` |
| LLVM native (seed `native-build --backend llvm`) | `pow -7 3` |

Measured on aarch64, both on release/1.0.0 base `1ac61bfa31d` and on the
f64-to-int fix branch. The fix did not change this.

## Cause

`compile_binop`'s integer arm in
`src/compiler_rust/compiler/src/codegen/llvm/instructions.rs` (`BinOp::Pow`)
is a placeholder that returns the left operand: "return a placeholder ...
will be replaced with rt_pow call". The float arm and the mixed int/float
arm already compute a real power.

## Fix direction

Call the runtime integer power helper (`__simple_pow(i64, i64) -> i64`,
see `llvm_power_declaration_workaround_2026-10-14.md`) or emit the same
square-and-multiply Cranelift emits, with Cranelift's overflow and
negative-exponent semantics. Add a 4-lane fixture row.
