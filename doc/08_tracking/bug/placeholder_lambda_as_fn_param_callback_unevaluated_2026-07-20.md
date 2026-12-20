# Placeholder-lambda callback passed to a free-function parameter is never invoked (returns `<lambda>`)
## Open 2026-09-21 — AST argument shape passes; callback-value proof unavailable

Reviewed in the 2026-09-16 bug-ledger normalization pass; no resolution
evidence found in the body. This is bookkeeping, not verification.

Revalidated from exact `origin/main` revision
`e0dd873da1b7828389db4eb60e82972cc8245313` on 2026-09-21:

- The deployed `bin/simple.exe` is a Rust bootstrap seed (SHA-256
  `E2A42543D62F794A8DF8389DE70C4200FF95675B5C48B60F0103B1F47A77E78C`).
  It still reproduces the report: named and explicit lambda controls pass,
  while the free-function, multi-hop, `pmap`-shaped loop, and numbered
  placeholder cases nested inside SSpec expectations return `<lambda>`. This
  is diagnostic seed evidence only.
- A separate seed `run` probe that first bound each callback result to a `val`
  produced the expected values for direct invocation, built-in `map`,
  free-function, multi-hop, `pmap`, and numbered forms. The broad historical
  framing "never invoked" is therefore not established for current source;
  the retained red requires an outer consumer expression around the callback
  call, consistent with a placeholder scope/ownership defect.
- The working-copy pure-Simple frontend AST probe passes
  `test/01_unit/compiler/frontend/placeholder_lambda_callback_param_spec.spl`:
  four examples find matching ordinary-call and method-call nodes whose
  callback argument is `EXPR_LAMBDA` with the expected arity. The named
  function control is `EXPR_IDENT`; the explicit lambda control is also
  `EXPR_LAMBDA`. The probe scans the expression arena and does not prove that
  the matching node is the reachable executable root or that evaluation
  returns the required value.
- `src/compiler/10.frontend/core/parser_expr.spl::parse_call_arg` is the
  candidate parser boundary. It applies `transform_placeholder_lambda` to the
  raw argument before the enclosing call is built. Source inspection shows
  explicit and placeholder lambdas share `eval_lambda` and `eval_call`, but
  execution through those paths remains unverified.
- Runtime revalidation through `core_interpret` is blocked: the seed-hosted
  source probe terminates with Windows status `0xC000001D` (illegal
  instruction) before producing a result, and no admitted Stage 2/3/4 or
  deployed pure-Simple Windows binary with matching provenance exists in this
  worktree. Native proof with `SIMPLE_NO_STUB_FALLBACK=1` is therefore absent.
  `test/01_unit/compiler/frontend/fixtures/placeholder_lambda_callback_value_probe.spl`
  retains the value-based interpreter/native regression for that future run.

Keep this row **open** until an admitted pure-Simple interpreter and native
candidate both pass the callback-value regression. The AST evidence alone is
insufficient to close it or justify a parser/evaluator source change.

**Date:** 2026-07-20
**Found by:** whole-suite `test/unit/` triage campaign, cluster
`test/unit/lib/{gc_async_immut,gc_sync_immut}`
**Status:** open — historical interpreter/compiler defect; current admitted
interpreter/native behavior is unverified

## Summary

A short-grammar placeholder lambda (`_1 + 1`, `_1 * 3`, `_1 > 2`, ...) passed
as an argument into a **user-defined free function** that later calls that
parameter as `f(x)` is never invoked. The call silently returns the
(unevaluated) lambda object itself instead of the computed value, and
`print`/`expect(...).to_equal(...)` shows `<lambda>` instead of the result.

The equivalent explicit lambda forms — a named function, `fn(x): x + 1`, or
`\x: x + 1` — work correctly in the exact same position. Built-in
higher-order methods (`[1,2,3].map(_1 + 1)`) and direct invocation
(`val g = _1 + 1; g(5)`) also work correctly. The bug is specific to
threading a placeholder lambda through a *user-defined* function parameter
and invoking it there.

## Historical minimal repro

```simple
fn call_once(f):
    return f(10)

fn main():
    print(call_once(_1 + 1))          # prints "<lambda>" -- BUG (expected 11)
    print(call_once(fn(x): x + 1))    # prints "11" -- correct
```

A second repro through a loop (matches the real `pmap` combinator shape):

```simple
fn my_pmap(items, f):
    var result = []
    var i = 0
    while i < len(items):
        result.push(f(items[i]))
        i = i + 1
    return result

fn main():
    print(my_pmap([1,2,3], add1))            # [2, 3, 4] -- named fn, correct
    print(my_pmap([1,2,3], fn(x): x + 1))     # [2, 3, 4] -- explicit lambda, correct
    print(my_pmap([1,2,3], _1 + 1))           # <lambda>  -- BUG
```

## Affected specs (fixed in this pass via value-preserving rewrite to `fn(x): ...`)

- `test/unit/lib/gc_async_immut/facade_resolution_spec.spl` — `pmap([1,2,3], _1 + 1)`
- `test/unit/lib/gc_async_immut/native_combinators_spec.spl` — `pmap([1,2,3], _1 * 3)`
- `test/unit/lib/gc_sync_immut/facade_resolution_spec.spl` — `pfilter([1,2,3,4], _1 > 2)`
- `test/unit/lib/gc_sync_immut/native_combinators_spec.spl` — `pmap([2,4], _1 + 5)`

All four now pass (`PASS ... 0 failures`) after rewriting the placeholder
lambda to `fn(x): <expr>`. The underlying `pmap`/`pfilter` implementations in
`src/lib/nogc_async_immut/combinators/__init__.spl` were not touched — they
were always correct; only the placeholder-lambda argument was broken.

## Relation to prior (STALE) docs

Two older docs cover adjacent but distinct territory and were marked STALE
2026-05-29 as "fixed" — this is either a regression of the same underlying
placeholder-lambda-in-callback-position defect, or those STALE dispositions
were never actually verified against the specific "threaded through a
user-defined function param" shape:

- `short_grammar_gc_async_pfilter_interpreter_2026-05-27.md` (pfilter
  placeholder predicate)
- `short_grammar_placeholder_value_binding_interpreter_2026-05-27.md`
  (placeholder bound to a `val` then passed as a predicate)

This doc's minimal repro is closer to those older reports' shape than to the
"unknown static method" test-vs-run landmine family — it is NOT that landmine
(reproduces identically under `run`, not just `test`).

## Root-cause hypothesis

Placeholder lambdas (`_1 + 1`) likely lower to a distinct "curried/callable"
representation from `fn(x): ...` closures. When threaded through a plain
(untyped) function-typed parameter and invoked via `param(...)` inside the
callee, the interpreter appears to treat the call expression as *constructing*
another placeholder-lambda value rather than *applying* the captured callable
— consistent with placeholder-call desugaring keying off the lexical call
site rather than the runtime value's actual callable-ness. Not root-caused
further (would require reading the placeholder-lambda desugaring/lowering
code, out of scope for this triage pass — no Rust seed source fix per the
fix-guide's scope).

**Revalidated 2026-11-02: still plausible because open — historical interpreter/compiler defect; current admitted; no merged fix commit with a passing regression is cited in this doc.**

## Triage 2026-11-03 — deferred (design decision), not fixed

Re-probed on the seed: `val r = apply(_1 + 1, 41)` works (42), but
`print(apply(_1 + 1, 41) + 0)` prints `<lambda>`. Cause: the outer call
(`print`) owns the placeholder scope (`call_arg_depth > 0` skips nested call
args in `parser/src/expressions/postfix.rs::transform_placeholder_args_for_call`;
the pure-Simple twin uses `placeholder_enter_call_arg`), and only callees named
as higher-order get forced transforms. Making a user free function's `fn`-typed
parameter own the scope needs callee signature knowledge at parse time (not
available in a single-pass parser) or a post-resolve desugar; that changes
placeholder scoping semantics and needs an owner decision. Workaround: bind to
a `val` first, or use an explicit lambda. Pure-Simple AST spec still passes.

## Re-verification 2026-11-06 (Rust seed `simple-ref`, aarch64, release/1.0.0 a89f4c436db)
NOT reproducible on this seed. Probe `apply(_1 + 1, 4)` (free fn calling its
parameter) returns 5 bare, interpolated, and nested in `expect(...)`
(`to_equal(5)`), same as the explicit-lambda control; `_1 * 3 + 0` gives 12.
The four cluster specs pass: `test/01_unit/lib/gc_{async,sync}_immut/`
`facade_resolution_spec` (2/2 each) and `native_combinators_spec` (1/1 each).
Neither spec harness nor evaluator is at fault on this seed; the 2026-09-21
Windows seed result is not carried over. Record stays open only for the
native/pure-Simple callback-value regression named above.
## 2026-11-06 — seed JIT root cause fixed (fix-implemented-verification-pending)

Interpreter was already correct; the residual red was the seed **JIT**:
`apply(_1 + 1, 4)` with `fn apply(f: fn(i64) -> i64, x)` printed 40 and
`call_once(_1 + 1)` printed 88 (= tagged 11). Two causes:

1. HIR `lower_call` never gave a lambda argument its callee's declared
   callback param types, so placeholder params (`__p0`) defaulted to ANY while
   the typed callee passed raw i64 (`hir/lower/expr/calls.rs`).
2. `JitCompiler::first_unsupported_lambda` skipped every function that builds
   no closure itself, so the untyped `IndirectCall` in `call_once` was never
   refused (`codegen/jit.rs`); now every function is checked once the module
   has a closure, and such modules defer to the interpreter.

Regression: `src/compiler_rust/compiler/tests/placeholder_lambda_fn_param_jit.rs`
(red pre-fix on both tests, green post-fix) and
`test/01_unit/language/placeholder_lambda_fn_param_value_spec.spl` (7/7).
Pending: seed redeploy + pure-Simple native requalification.

## ARM64 Verification (2026-12-17)

- Verified on `linux_aarch64` (source SHA `99899f38ec8ae0fde6e339895491330524008ce2`):
  - `cargo test -p simple-compiler -j 4 --test placeholder_lambda_fn_param_jit`: 2/2 PASS (`typed_fn_param_placeholder_lambda_computes_explicit_value`, `untyped_callee_indirect_call_is_refused_not_miscompiled`)
  - `cargo test -p simple-compiler --lib -j 4 -- placeholder_lambda`: 2/2 PASS
  - `test/01_unit/language/placeholder_lambda_fn_param_value_spec.spl`: 7/7 PASS (`@tag:in-development`)
  - `test/01_unit/compiler/frontend/placeholder_lambda_callback_param_spec.spl`: 8/8 PASS
  - `test/01_unit/compiler/frontend/placeholder_lambda_interpolated_arg_spec.spl`: 13/13 PASS
  - `test/01_unit/compiler/frontend/placeholder_lambda_interpolated_owner_spec.spl`: 4/4 PASS
  - `test/01_unit/compiler/frontend/placeholder_lambda_fstring_shared_slot_spec.spl`: 2/2 PASS
  - `test/01_unit/compiler/frontend/placeholder_lambda_state_take_install_spec.spl`: 1/1 PASS
  - `test/01_unit/repro/verify_sweep/verify_sweep_reopened_spec.spl` case `placeholder_lambda_as_fn_param_callback_unevaluated`: PASS (`b5_placeholder_lambda` prints `R=5`, `R2=5` on both Rust seed JIT and Stage 2 `simple run`)
  - Stage 2 `native-build` (`9320c88e3cd669a122f60fbd997181413d225cc8eec8faaf191cf55b0a6729ce`) of `b5_placeholder_lambda.spl` (109 FUNC symbols): `R=5`, `R2=5`, `EXEC_B5=0`.
- Kept `verification_pending`: Stage 2 `native-build` refuses untyped `call_once(f)` / `pmap(items, f)` (`MIR lowering error: dynamic callable requires proven arity before indirect emission`), Stage 2 `simple run` prints `<closure>` for `print("nested={apply_typed(_1 + 1, 4) + 0}")`, and `placeholder_lambda_fn_param_value_spec.spl` keeps `@tag:in-development`.
