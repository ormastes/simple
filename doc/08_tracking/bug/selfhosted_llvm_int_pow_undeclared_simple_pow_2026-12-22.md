# Self-hosted LLVM native build of integer `**` fails: `@__simple_pow` is never declared

**Status:** CLOSED (P2) 2026-12-23: verified on a Stage 2 that has the fix, see [the evidence](../evidence/bugclose_c2_2026-12-23.md)
**Date:** 2026-12-22

## Symptom

`native-build --entry-closure --backend llvm` with a self-hosted Stage 2 compiler rejects any program that uses integer `**`:

```simple
fn ip(b: i64, e: i64) -> i64:
    b ** e
fn main():
    print "i64={ip(-7, 2)} {ip(3, 2)}"
```

```
module.ll:117:18: error: use of undefined value '@__simple_pow'
```

The build exits 1. The `u8` form fails the same way. The Rust seed prints `49 9` for this program on the interpreter, JIT and Cranelift native lanes.

## Measured on

Stage 2 sha256 `96b20877db57c5a96084907d8a8d8fc883313f2768f7d812bd3c139cbb646d34`, built from `3197bf1c1ab590d5eab8c6421a7bed2d05eb3b73`, linux x86_64, LLVM 23.

## Likely cause (from reading the source, not proven by a fix)

`src/compiler/70.backend/backend/_MirToLlvm/core_codegen.spl`, case `Pow`: the float arm registers its callee in `unknown_func_decls`, but the integer arm emits `call @__simple_pow` without doing so. The declaration exists only in the preamble built by `llvm_backend.spl`, which this module did not get. The integer arm also calls with the native word width and does not narrow the result, so check `u8`, `u16` and `i32` wrapping when fixing it.

## Not the same as

`BUG-INT-POW-NARROW-WIDTH-NO-WRAP-20261209` concerns the Rust seed's backends. `llvm_power_declaration_workaround_2026-10-14.md` describes the same missing declaration in an older producer; it has no database row.

## Root cause (2026-12-22)

The integer arm emitted a call to a symbol that nothing in the module declared. The preamble in `llvm_backend.spl` (`generate_runtime_declarations`) has the declaration, but the translator does not use that preamble.

Declaring it would not have been enough:

- `__simple_pow` is defined only in the hosted C runtime (`runtime_core_intrinsics.c`, `runtime.c`). The Rust runtime, `simple_core`, bare-metal, SimpleOS and wasm images do not define it.
- It answers 0 for a negative exponent. The seed and both interpreters stop with `negative exponent not supported for integers`, exit 1.
- The call used the native word type for the result, whatever the declared width.

## Fix

- The LLVM module now carries its own power body, `simple.ipow.<s|u>.<type>`, so no target needs a runtime symbol for it. It squares at the declared width with plain `mul`, so overflow wraps; `x ** 0` is 1, including `0 ** 0`.
- A negative exponent calls `rt_trap_negative_exponent` on hosted systems and executes a trap instruction elsewhere. An unsigned exponent is never negative.
- `val c = a ** b` on two locals of the same `u8`, `u16` or `u32` type now has that type in MIR, as `+ - *` already had.
- `simple_core` gained `rt_trap_negative_exponent`, which only the C and Rust runtimes had.

- A function that contains `**` with a signed exponent is no longer marked `readonly`, because it can now print and exit.
- The LLVM-library backend (`llvm_lib_translate_expr.spl`) widens narrow operands to `i64` before `__simple_pow` and truncates the answer. The MIR change above leaves `u8`, `u16` and `u32` operands narrow; without this the verifier refused the module.

Spec: `test/01_unit/compiler/backend/llvm_int_pow_local_body_spec.spl`, 0 of 6 pass before, 7 of 7 after (the seventh covers `readonly`). It lowers source to a whole LLVM module, then builds and runs that module with clang 23 on aarch64 Linux. Evidence is P1-seed: the Rust seed ran the compiler's `.spl` sources. No self-hosted `native-build` has run.

Spec for the LLVM-library backend: `test/01_unit/compiler/backend/llvm_lib_int_pow_width_spec.spl`, 1 of 4 pass before, 4 of 4 after. It calls the lowering helper, not `translate_binop_llvm`, because the seed cannot pass that function its operands.

An `i32` local without a type annotation is still computed as `i64`, for `**` as for `+ - *`. That is older than this bug and is not changed here.

Still open: `selfhosted_int_pow_negative_exponent_answers_zero_2026-12-22.md` and `llvm_function_operators_call_missing_runtime_2026-12-22.md`.
