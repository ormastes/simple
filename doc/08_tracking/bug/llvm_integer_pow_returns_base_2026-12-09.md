# LLVM native: integer `a ** b` returns `a`

Found while reviewing the LLVM f64-to-int fix
(`llvm_f64_to_int_returns_ieee_bits_2026-12-09.md`). P2, wrong value. **Fixed** on `work/llvm-pow-f32-20261209` (2026-12-09).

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

## Fix (2026-12-09)

`build_int_pow` (`codegen/llvm/instructions.rs`) emits exponentiation by
squaring inline (`ipow_header` / `ipow_body` / `ipow_done`, phi-carried
accumulator, base and exponent): `acc *= base` when the low exponent bit is
set, `base *= base`, `exp >>= 1`, while `exp > 0`. The multiplies wrap, so the
result equals the interpreter's `wrapping_pow` and Cranelift's repeated `imul`
modulo 2^64. No runtime symbol: `__simple_pow` is not linked in the
core-c-bootstrap lane and a new `rt_*` would hit the dual-implementation gate.

Exponent semantics, as measured (record, not changed):

| lane | `e < 0` | overflow | narrow (`i32`) base |
|---|---|---|---|
| interpreter | error `negative exponent not supported for integers` | `wrapping_pow` | i64 result, not narrowed (`i32pow(3, 25)` = 847288609443) |
| Cranelift JIT / native | 1 (loop never runs) | wraps | i64, not narrowed (`narrow_arith_width` excludes Pow) |
| `semantics::int_pow` (const-eval) | 0 | wraps | — |
| LLVM native (fixed) | 1, like Cranelift | wraps | i64, not narrowed |

The negative-exponent split (error / 1 / 0) is pre-existing and left as is;
the fixture does not exercise it.

**Update 2026-12-11 (`work/subsystem1-seed-numeric-20261211`):** resolved by
`int_pow_negative_exponent_lanes_differ_2026-12-09.md` (all lanes now reject
negative integer exponents via `rt_trap_negative_exponent` / const-eval error)
and `int_pow_narrow_width_no_wrap_2026-12-09.md` (`BinOp::Pow` added to
`normalize_integer_width` and Cranelift `narrow_arith_width`).

### `2 ** 0.5` printed 1.414213562373094 on LLVM: not a pow bug

Float `**` already called `rt_math_pow` (`pow(3)`) on both native lanes. The
difference was the float BOX: the LLVM 64-bit `build_box_float_value` inlined
`(bits >> 3) << 3 | TAG_FLOAT`, zeroing the low 3 mantissa bits of every float
that entered a RuntimeValue (an interpolated `{x}`, a container element, an
`any` argument). `0.1 + 0.2` printed `0.2999999999999998` and `1.0 / 3.0`
`0.33333333333333304` the same way. Cranelift's BoxFloat heap-boxes through
`rt_value_float` (lossless) and the C runtime documents the inline form as
"legacy lossy". The LLVM box now calls `rt_value_float` and the unbox
`rt_value_as_float` (reads both forms), matching Cranelift. `BoxFloat`'s dest
is typed `ANY` in the LLVM vreg map (it was `F64`, which spilled the box word
as a double; an `any` closure argument then boxed it twice and
`conv_cast(-8.7)` read 0 once the box became a pointer).
`test/fixtures/native/float_chain_repeat` went from `FAIL mask=128` (rc 128)
to `PASS` on LLVM.

### Evidence

- Native matrix `test/fixtures/native/pow_f32_matrix` (17 rows): interpreter,
  JIT, Cranelift native and LLVM native byte-identical after; on base LLVM
  differed in 13 rows (`ipow_*` 4, `fpow_*`/`fprec` 3, `f32_*` 6).
- Unit tests `llvm_integer_pow_squares_and_wraps`,
  `test_x86_64_float_boxing_is_lossless_runtime_call`,
  `test_i686_hosted_float_boxing_is_lossless_i64` (the last two replace the
  tests that pinned the inline shape).
- 27 other `test/fixtures/native/*/main.spl` built and run on LLVM, base vs
  head: no fixture changed from matching the interpreter to differing.
