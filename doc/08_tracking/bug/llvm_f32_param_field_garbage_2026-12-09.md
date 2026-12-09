# LLVM native: f32 parameters, returns and struct fields arrive as garbage

Found while reviewing #15848 (`llvm_f64_to_int_returns_ieee_bits_2026-12-09.md`,
"Out of scope"). P2, wrong value. **Fixed** on `work/llvm-pow-f32-20261209`
(2026-12-09).

## Repro

```simple
struct P:
    a: i32
    f: f32

fn mixp(g: f32) -> text:
    "{g + 1}"

fn take32(g: f32) -> f32:
    g * 2

fn main():
    val g: f32 = 2.5
    print "{mixp(g)} {take32(g)} {P(a: -5, f: 1.5).f * 2}"
```

| lane | output |
|---|---|
| interpreter, Cranelift JIT, Cranelift native | `3.5 5.0 3.0` |
| LLVM native, base `6626b24708d` | `1.0 0.0 0.0` |
| LLVM native, fixed | `3.5 5.0 3.0` |

## Cause

The LLVM backend passes every user-function parameter and return as one
64-bit runtime word (`llvm_type` is the word for every type). A float in a
word is the f64-widened value's bits: the f64 arm of `coerce_value_to_type`
bitcasts, and `mixed_int_operand_to_float` and the closure-boundary helpers
use the same encoding. `f32` had no encoding at the direct call boundary:

1. **Encode** — `coerce_value_to_type` sent an `f32` FloatValue to the i64
   word through the "different widths" `fptosi` arm, so an `f32` argument or
   return value became a truncated integer.
2. **Decode** — the callee stored the incoming word into an `f32` slot and
   loaded `float` from it (the low 32 bits of the word); a caller's `f32` call
   result went through the generic `sitofp` arm.
3. **Fields** — `StructInit` and `FieldSet` stored with `llvm_type` (the
   8-byte word: an f64 literal's bits) while `FieldGet` loads the declared
   width (`float`), reading the low half — 0 for `1.5`.

## Fix

Decided from MIR types, not backend guesses:

- `coerce_value_to_type`: `f32` -> i64 word = `fpext` + bitcast (the encoding
  the f64 arm already uses).
- `f32_word_to_float` (bitcast to f64 + `fptrunc`) at the sites that know the
  MIR type is `f32`: the callee entry for an `f32` parameter (both its local
  slot and its vreg slot), the spill of a vreg whose MIR type is `f32` (a call
  result), and a lambda capture whose local is `f32`. The generic int -> f32
  `sitofp` arm is unchanged: `val g: f32 = 2` and `P(f: 2)` rely on it.
- `field_slot_type` shared by `StructInit`, `FieldSet` and `FieldGet`: `f32`
  and `f64` fields store and load at their declared width (Cranelift's
  `coerce_to_field_type`).

## Evidence

- Native matrix `test/fixtures/native/pow_f32_matrix`: `f32_param`,
  `f32_param_lit`, `f32_ret`, `f32_field`, `f32_field2`, `f32_elem`,
  `f32_method`, `f32_lambda`, `f32_capture` rows byte-identical on
  interpreter, JIT, Cranelift native and LLVM native; 6 of them differed on
  base LLVM.
- Unit tests `llvm_f32_param_and_return_carry_the_value` (JIT-executed
  caller/callee pair) and `llvm_f32_field_store_matches_its_load_width`.
- Specs `test/01_unit/bugs/llvm_f32_param_field_value_spec.spl` (reproducer)
  and `llvm_f32_call_boundary_spec.spl` (prevention); they reach the
  interpreter/JIT only, the LLVM carriers are the tests above.

## Out of scope, still open

- An `f32`-RETURNING lambda (`\x: x * 2` with `x: f32`) returns 0.0 on BOTH
  native backends, base and fixed: `lambda_outlined_return_type`
  (`codegen/mod.rs`) declares any body type the JIT closure ABI cannot carry
  (only I64/F64) as I64, so the `$boxed` entry boxes the f32 word with
  `rt_value_int`. Closure-ABI design, shared with Cranelift. The fixture uses
  `fn(f32) -> f64` lambdas.
- A 32-bit runtime word (rv32 freestanding) has no `f32` word encoding here;
  the new arms are 64-bit only.
- The interpreter prints `val g: f32 = 2; "{g}"` as `2`; JIT and both native
  lanes print `2.0`.

## Follow-up: explicit `int as f32` (2026-12-09, review of `fa4f336cb78`)

The f32-typed vreg spill decodes an i64 word as f64-widened bits. `compile_cast`
had no int -> f32 arm: `n as f32` returned the INTEGER word unchanged, which the
old spill turned into a float with `sitofp` by accident and the new spill read
as bits (`{7 as f32}` = 0.0, `i as f32` with `i: i32 = -9` = -NaN, `tof(7)` =
0.0, `[n as f32][0]` = 0.0). The integer -> f64 arm
(`explicit_integer_to_float_source`, `functions/casts.rs`) now also covers F32
and emits `sitofp`/`uitofp` straight to `float` (one rounding, the
interpreter's `value as f32`). Rows `i2f32_*` in
`test/fixtures/native/pow_f32_matrix` (i64, i32, i8, u8, u64, negative inputs,
literal, local, return, array element): wrong on `fa4f336cb78` LLVM, all four
lanes byte-identical after. Not covered: a u64 above 2^63 (the interpreter
converts the signed i64 view).

## Follow-up: `bool as f32` / `bool as f64` (2026-12-10, review of `2e0cf5947b3`)

`explicit_integer_to_float_source` returned None for BOOL, so `true as f32`
returned the word 1 and the f32 spill decoded it as bits (0.0; base printed
1.0 by the same `sitofp` accident). `true as f64` was 0.0 on base and a
denormal (`5e-324`) after. BOOL is now a 1-bit unsigned source for both float
targets (a wider bool word is compared `!= 0` first). Rows `b2f32` / `b2f64`
(literal, local, comparison, true and false) in `pow_f32_matrix`: wrong on
`2e0cf5947b3` LLVM, four lanes byte-identical after.
