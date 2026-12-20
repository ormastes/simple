# Seed LLVM passes an `extern fn` f64 parameter in an integer register — Stage 2 Cranelift emits every f64 constant as garbage

- **Date:** 2026-12-01
- **Status:** FIXED in the seed for the proven class (f64 params, i64 return);
  the rest of the class is OPEN and listed under "Not fixed".
- **Severity:** high — silent wrong values, no diagnostic.
- **Layer:** Rust seed, LLVM backend
  (`src/compiler_rust/compiler/src/codegen/llvm/functions/calls.rs`, the
  on-demand runtime extern declaration in `compile_call`). NOT the pure-Simple Cranelift lowering:
  `src/compiler/70.backend/backend/cranelift_codegen_adapter.spl` is correct
  as written and is miscompiled by the seed.
- **Lane:** Stage 2 (pure-Simple compiler built by the seed with
  `--backend=llvm`) used with `native-build --backend=cranelift`. Stage 2
  `--backend=llvm` and the seed's own Cranelift are unaffected.
- **Host measured:** aarch64-unknown-linux-gnu. The mechanism is not
  aarch64-specific (SysV x86-64 separates %rdx and %xmm0 the same way).

## Symptom

```simple
fn main():
    print(5.0)
```

Stage 2, `native-build --backend=cranelift`: prints `0.0` (this lane) or
`-NaN` (Lane H2, same day, same class of Stage 2). `--backend=llvm` prints
`5.0`. The two wrong answers are one defect: the value is whatever was left in
the first float argument register, so it varies with the build.

| probe | Stage 2 Cranelift | Stage 2 LLVM |
|---|---|---|
| `print(5.0)` | `0.0` | `5.0` |
| `val h = 2.5; print(h * 2.0)` | `0.0` | `5.0` |
| `val h = 2.5; print(h + 2.0)` | `0.0` | — |
| `half(5.0)` with `fn half(x: f64) -> f64: x * 0.5` | `0.0` | — |
| f64 param/return, `a > 4.0`, `(a * 2.0) as i64` | `0.0`, `0`, `0` | `5.0`, `1`, `10` |
| `var a: [f64] = [16.0, 2.5]; print(a[0]); (a[1] * 2.0) as i64` | `0.0`, `0` | `16.0`, `5` |

Arithmetic, compare, f64 param/return and array reads are all correct; every
row is wrong only because its f64 *literal* is.

## Root cause

The seed's LLVM backend represents every Simple value as one word. When
`compile_call` meets a runtime extern that is not yet declared in the module,
it declares it from the `RUNTIME_FUNCS` spec
(`codegen/llvm/functions/calls.rs`, the `spec_for_target` arm). That arm maps
`I8`/`I16`/`I32` slots to their own types and **everything else, `F64`
included, to `i64`**. So

```simple
extern fn rt_cranelift_fconst(ctx: i64, type_: i64, value: f64) -> i64
```

(`src/lib/nogc_sync_mut/sffi/codegen.spl:239`), whose spec is
`&[I64, I64, F64]` (`codegen/runtime_sffi.rs`), was declared
`i64 (i64, i64, i64)`. The runtime function is
`extern "C" fn rt_cranelift_fconst(ctx: i64, type_: i64, value: f64)`
(`codegen/cranelift_sffi.rs:1433`).

An 11-second reproducer on the seed alone (no Stage 2 needed):
`native-build --backend llvm --runtime-bundle core-c-bootstrap --entry-closure`
on a file that calls `rt_cranelift_fconst(ctx, 7, 0.0)` emits
`mov x0, xzr; mov w1, #7; mov x2, xzr; bl rt_cranelift_fconst` before the fix
and `movi d0, #0; mov x0, xzr; mov w1, #7; bl rt_cranelift_fconst` after.

Stage 2 disassembly (aarch64):

```
cl_translate_const_value:
    bl   float_literal_scalar
    mov  x2, x0                      ; f64 bits in an integer register
    ...
    b    lib__nogc_sync_mut__sffi__codegen__cranelift_fconst
lib__nogc_sync_mut__sffi__codegen__cranelift_fconst:
    b    rt_cranelift_fconst         ; no x2 -> d0 move
rt_cranelift_fconst:
    fmov d8, d0                      ; callee reads the float register
```

`cl_emit_scalar_const_plan` and `compile_cranelift_const` pass `0.0` as
`mov x2, xzr` the same way.

Proof that this is the whole defect: a copy of the reference Stage 2 with the
single instruction at `rt_cranelift_fconst+0x14` changed from `fmov d8, d0`
to `fmov d8, x2` prints the right answer for every probe above on Cranelift.

Same class as the `box_runtime_value` -> `rt_value_float` mismatch fixed by
`5fc2a871e35` (see
`int61_bit_truncation_jit_scalars_and_native_container_boxing_2026-08-09.md`),
at a different site.

## Fix

In that arm, a spec with only `I64`/`F64` parameters, at least one `F64`, and
an `I64` return now declares `double` in the `F64` slots. The existing call
path already coerces a word argument to a declared `double` with a bitcast
(`coerce_value_to_type`), which is the right conversion because an f64 travels
as its bit pattern in this backend.

A first attempt changed the first-pass forward declaration in
`backend_core.rs` instead. Its unit test passed (it fed a bodiless
`MirFunction`), but a Stage 2 built from it still passed the value in `x2`:
the declaration that wins in the real pipeline is the on-demand one. That
change was dropped.

Covered specs: `rt_cranelift_fconst`, `rt_value_float`,
`rt_option_float_pack`, `rt_metal_begin_render_pass`,
`rt_metal_set_viewport`, `rt_vulkan_set_viewport`.

Tests (`codegen/llvm/functions.rs`):
`extern_runtime_f64_param_is_declared_and_passed_as_double` (aarch64 and
x86_64) and `extern_without_runtime_spec_keeps_word_signature`.

## Not fixed

The remaining float-carrying runtime specs keep the word declaration when
they are reached through an `extern fn`:

- F64 **return** (`rt_math_pow`, `rt_math_sqrt`, ... , `rt_random_uniform`):
  the result is read from the integer return register. Stage 2 contains no
  call site for any of them, so the fix could not be verified here.
- Narrow integer return with F64 params (`rt_math_is_nan`, `rt_math_is_inf`,
  `rt_math_is_finite` return `I8`; `rt_vk_cmd_set_viewport` returns `I32`):
  the call result would enter the word-typed value map unwidened.

No spec carries an `F32` parameter today. If one is added, the word holds f64
bits, so its conversion is a bitcast followed by `fptrunc`, which
`coerce_value_to_type` does not do for a narrower float.
