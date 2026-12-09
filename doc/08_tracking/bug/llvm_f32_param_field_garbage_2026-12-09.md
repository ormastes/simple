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
