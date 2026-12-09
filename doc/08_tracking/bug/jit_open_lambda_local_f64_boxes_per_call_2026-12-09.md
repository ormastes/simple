# JIT: an unannotated lambda local called with f64 heap-boxes 3 floats per call (2026-12-09)

**Status:** FIXED for lambdas created in the calling function (todo 1124, 2026-12-09); see "Todo 1124" below. **Lane:** seed Cranelift JIT (`src/compiler_rust`).

## Symptom

```simple
fn bench(c: bool) -> f64:
    val k = 0.1
    var f = \x: x - k          # unannotated: x is `any`
    if c:
        f = \x: x + k
    var acc = 0.0
    var i = 0
    while i < 10000000:
        acc = f(acc)
        i = i + 1
    acc
```

On base `6bd578ca333` (#15600 included), 1e7 calls take ~9.6 s and ~1.1 GB max RSS
on the JIT. RSS grows linearly with the iteration count. The `i64` version takes
~0.1 s and ~30 MB.

## Root cause: two layers

1. **Closure call boundary (FIXED, work/f64-lambda-call-alloc-20261209).** Every
   indirect call went through the lambda's `L$boxed` entry, which has an
   all-`RuntimeValue` ABI. As a result, an `f64` argument and an `f64` result were each
   `rt_value_float`-boxed (`HeapFloat`; measured +2 live per call, none freed
   during the run), even when MIR was fully typed. `var f: fn(f64) -> f64 = ..`
   took ~6 s and ~640 MB at 1e7. The fix is a pointer-guarded raw call:
   `codegen/instr/closures_structs.rs`, `raw_lambda_candidates`.
2. **Open lambda parameters (THIS RECORD, still open).** An unannotated
   lambda's parameter is `any` (`TypeId::ANY`). MIR therefore boxes `acc` at the
   call site (`BoxFloat`) and boxes the captured `k` inside the body. The body then
   calls `rt_any_sub` / `rt_any_add`, which allocates a fresh float result. That
   makes 3 `HeapFloat` per call. No call-ABI change removes them: they are the
   `any` semantics of the body.

## What closing it needs

The lambda has to be lowered with `x: f64`. The only evidence for that is the
call site `f(acc)`, which comes after the lambda in statement order. #15600
(`reject_scalar_into_function_local`) states that a local whose own type is
still open takes no concrete function, because that "needs function-wide
inference, which this single-pass lowering does not have."

The options are:
- function-wide inference: bind an open, non-escaping lambda local's parameters
  from its call sites, then re-lower the function;
- the user writes `var f: fn(f64) -> f64 = ...`, which is now fast (~0.1 s, flat
  RSS).

Choosing between them is a language decision, so it is an owner decision. Do not paper over it with an inline-float
encoding in `RuntimeValue::from_float`. That would make integer-valued doubles
free and leave 0.1-step values growing.

## Todo 1124 (2026-12-09): the boxes are released, not avoided

Neither "What closing it needs" option was taken. The boxes still exist, but
each one is freed with `rt_float_release_fresh` as soon as it is provably dead:

- **Lambda facts (MIR).** `lower_lambda_expr` records a `LambdaBoundaryFacts`
  per lambda (`MirFunction::lambda_boundary_facts`). A parameter is *consumed*
  when it is `f64`, which the boxed entry unboxes, or when it is `any` and is
  used only as an operand of `+ - * / % < > <= >=` against an arithmetic
  operand. The `rt_any_*` helpers never return or keep an operand; this was
  checked in Rust and in the C twins. A result is *fresh* when it is `f64`, or
  when every return leaf is fresh arithmetic.
- **Call door (codegen).** `compile_indirect_call` frees the argument box it
  created, or a single-use `BoxFloat` it was handed, but only when the callee
  `fn_ptr` equals the `L$boxed` entry of a lambda in this function whose
  parameter is consumed. Likewise, the `UnboxFloat` of a single-use result
  frees the result only when the callee is a fresh-result lambda. Any other
  callee keeps the box.
- **Body (MIR).** `emit_any_helper_releasing` frees the `BoxFloat` built for
  an `rt_any_*` call right after the call returns. It also frees an operand
  that is the fresh result of another `rt_any_*` arithmetic call in the same
  block, so `x * 0.5 + 1.0` frees its intermediate.

Results are on the seed release binary. Base sha256 is `88cc92e655f58524`;
the fixed binary is `9776f0ce5f6e8ea8`.

| repro | base | fixed |
|-------|------|-------|
| open f64 lambda, 1e6 | 0.95 s, 118 MB | 0.46 s, 30 MB |
| open f64 lambda, 1e7 | 11.35 s, 1131 MB | 3.05 s, 30 MB |
| two closures in an untyped array, 2e6 | 2.23 s, 205 MB | 0.68 s, 30 MB |
| `x * 0.5 + 1.0` through an array, 1e6 | 2.58 s, 187 MB | 0.57 s, 30 MB |

Tests are in `src/compiler_rust/compiler/tests/closure_boundary_box_release.rs`.
They cover growth bounds, JIT == interpreter parity, and escape cases that
must keep their values:

- an argument returned as the result;
- an argument stored in an array or a dict;
- an argument captured by a returned closure;
- an argument box held by the caller and answered back;
- an i64 argument passed at a typed slot (#15702);
- an argument through `arr.map`.

Forcing both facts to `true` makes 6 of these cases fail on the JIT, so the
tests do check the guard.

**Residual (open):** a closure the caller did not create gets no facts, for
example one passed in as a parameter. It still leaks its argument and result
boxes: `apply(f, x)` in a 1e6 loop is 115 MB on base and 110 MB on the fix.
