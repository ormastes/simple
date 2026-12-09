# JIT: an unannotated lambda local called with f64 heap-boxes 3 floats per call (2026-12-09)

**Status:** OPEN (typed half fixed, see below). **Lane:** seed Cranelift JIT (`src/compiler_rust`).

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
