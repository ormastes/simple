# JIT: an unannotated lambda local called with f64 heap-boxes 3 floats per call (2026-12-09)

**Status:** FIXED for lambdas created in the calling function and for closures/named fns passed in (todo 1124, 2026-12-09); see "Todo 1124" below. **Lane:** seed Cranelift JIT (`src/compiler_rust`).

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

## Closures passed in (2026-12-09, work/closure-passin-1124-20261209)

The residual above -- a closure the calling function did not create (a
parameter, a struct field, a factory's result) had no facts and leaked -- is
fixed by carrying the facts on the closure object instead of comparing entry
addresses:

- `compile_closure_create` stamps `LambdaBoundaryFacts::encode()` (16 bits:
  bit `i` = parameter `i` consumed, bits 11..14 = arity + 1, bit 15 = fresh
  result; 0 = nothing known) with `rt_closure_set_boundary_facts`, only for a
  closure over the lambda's `L$boxed` entry. Rust stores it in
  `RuntimeClosure.reserved`, C in `RtCoreClosure.reserved[2]`; a new closure
  is 0, so closures from anywhere else (LLVM, runtime, imports) free nothing.
- A named function used as a value (`GlobalLoad` of `F$boxed`) gets the
  thunk's own facts (`closure_boxed_entry::record_named_fn_value_facts`):
  the thunk decodes an f32/f64 parameter and boxes an f32/f64 result afresh,
  so those are sound from the thunk alone, whatever the body does.
- `compile_indirect_call` reads the word with `rt_closure_boundary_facts`
  only when the call owns a box or decodes a float/unbox-only result, checks
  the arity field against the call, and frees per position. The same-function
  entry-pointer compare is gone (the stamped word covers it).
- Gated by `MirFunction::closure_box_releases` (= `struct_releases`; off in
  the JIT sandbox).

Seed release binary, base `5393fb29bdd70ca0` (6626b24708d) vs fixed
`d25b3ca4dca37c77`, `SIMPLE_EXECUTION_MODE=jit`:

| repro (1e7 calls) | base | fixed |
|-------------------|------|-------|
| `run(\x: x * 0.5 + k, n)`, callee loops over a `fn(f64) -> f64` param | 6.69 s, 641 MB | 2.04 s, 30 MB |
| `run(half, n)`, named `fn half(x: f64) -> f64` | 6.76 s, 641 MB | 2.01 s, 30 MB |
| factory closure stored in a struct field, called by a third fn | 10.25 s, 643 MB | 5.14 s, 30 MB |
| same-function open lambda (previous fix) | 3.02 s, 29 MB | 2.96-3.10 s, 30 MB (noise) |
| `fn(i64) -> i64` param (control) | 0.10 s, 30 MB | 0.10 s, 30 MB |

Tests added to `closure_boundary_box_release.rs`: growth bounds for a typed
param, two params kept in an untyped array, a struct-field factory closure
and a named fn; values (JIT == interpreter) for identity/keeper pairs through
a param, an argument read from a caller-held array, a closure answering a
struct, a returned capturing closure, closures in struct fields, a named fn
and a lambda through one param, `fn(i64, f64) -> f64` / `fn(f64) -> i64`, a
closure forwarded through two callees, a 12-parameter closure (word
overflow: no facts) and `arr.map` plus a callee. Forcing every word to
"all consumed, fresh" fails 11 escape cases on the JIT (5 of the new ones,
6 of the earlier ones).

**Still leaking (no facts):** a closure from an imported fn value or a
module-level `val G = F`, an LLVM-built closure, a closure with more than 11
parameters, and a closure the runtime calls (`arr.map`). A one-line
`apply(f, x)` called in a loop is inlined into the loop's function, so it was
already flat on this base (29.6 MB at 1e6); the 115 MB figure above came from
a shape that was not inlined, and the passed-in loop (`run(f, n)`) is the
shape that still leaked here (108 MB at 1e6 on base).

**Found on the way:** the seed refuses `fn collect(f: fn(f64) -> [f64], ..)`
called with `val f: fn(f64) -> [f64] = \x: [x]` with a self-contradictory
E1003 ("declared `fn(f64) -> [f64]` but is passed a function
`fn(f64) -> [f64]`").

## Todo 1121 (2026-12-12, `kimi-win-rel100-sub1-lane12`): both halves closed

1. **JIT RSS re-check on `24c435b3092` (includes PR #16208):** the original
   `bench(c: bool)` repro (`var f = \x: x - k; if c: f = \x: x + k`, 1e7 calls)
   peaks at **22.0 MB RSS** on Windows (Git Bash PowerShell `PeakWorkingSet64`
   poll, `SIMPLE_EXECUTION_MODE=jit`), down from ~1,131 MB, and returns
   `999999.9998389754` identically on the JIT and the interpreter. The per-call
   `HeapFloat` leak is gone (flat RSS).
2. **Function-wide inference (`hir/lower/lambda_local_inference.rs`):** before
   `lower_block`, `Lowerer::infer_open_lambda_locals` collects every
   same-function constraint on an unannotated lambda local (keyed by
   `&ast::LetStmt` address and tracked through a lexical binding stack) --
   writes `f = rhs`, calls `f(args)` (argument types and the consuming
   assignment/binding/return result type), and the lambda body's own type once
   its parameters are known. When they all
   agree on one fully concrete signature that the JIT closure ABI can carry,
   `Node::Let` lowers the lambda with that signature as `expected_target_type`,
   so the local has ONE concrete function type from the start (`var f = \x: x;
   f = h.cb; f(3)` == 3 on interpreter and JIT, and `open_f64_loop` is inferred
   as `fn(f64) -> f64` with zero `HeapFloat` allocations). Any conflict,
   unknown write/argument, untyped escape, or mutable-local value read leaves
   the local open so the existing E1003 plus annotation hint still fires.
   Tests: `hir/lower/tests/open_lambda_local_inference_tests.rs`,
   `tests/non_callable_callee.rs`, and
   `test/01_unit/compiler/open_lambda_local_inference_spec.spl`.
