# `run` fails on `u = u + k`: desugar emits `.merge`, and the HIR interpreter has no `merge` arm

- **Date:** 2026-12-01
- **Status:** FIXED (`collection_desugar.spl` leaves `x = x + y` as binary `+`; `eval_binop_dunder` in `interpreter_binop.spl` + `interpreter_expr.spl` dispatches `__add__`/`__sub__`/`__mul__`/`__div__`/`__mod__` for `Value.Object`/`Value.Struct`; verified via `interpreter_backend_desugared_merge_spec.spl` 14/14 and `interpreter_binop_dunder_add_spec.spl` 3/3).
- **Area:** `collection_desugar` Pattern B, and the HIR interpreter backend
- **Seen in:** the hand-linked diagnostic P4 (`p4-lane-20261130/handlink/final2/rel/simple`,
  sha256 `0a54f2dc…`), built by P3a from frozen `be698e8279c`

## Reproducer

```
var u = 0
val k = 2
u = u + k
print "u={u}"
```

| Producer / path | Result |
|---|---|
| P4 `run` (pure-Simple interpreter, compiled by P3a) | `unresolved method call: merge (receiver kind i64) at :0:0` |
| P3a `native-build` (compiled-code path) | prints `u=2` (measured twice: by the P4 lane and by the P3b lane on `rehearse5/out/simple`, `afb7994d…`) |
| Rust seed interpreter, diagnostic (`run`; its own Rust front end) | prints `u=2` |

P3a has no `run` command, because it is the bootstrap CLI.

On P4, `t = t + 5`, `val c = a + b`, `u += i`, a `while` counter, and
`a <= b` / `x <= y` comparisons all pass.

## Mechanism (located in source)

1. **Desugar rewrites the addition.**
   `src/compiler/10.frontend/desugar/collection_desugar.spl`,
   `try_rewrite_assign_pair`, Pattern B (lines ~247-257), rewrites
   `x = x + y` into `x.merge(y)` whenever `y` is not a "definite scalar
   addend". `is_definite_scalar_addend` (line 159) accepts only literals,
   unary and binary expressions. A plain identifier `k` is not accepted, so
   `u = u + k` becomes `u.merge(k)`. The literal case `t = t + 5` is not
   rewritten.
2. **MIR handles it.** MIR lowering knows scalar and text `merge`.
   `src/compiler/50.mir/_MirLoweringExpr/switch_operators_calls.spl` (the `case "merge": true` arm, line 11765 on `release/1.0.0` `17b53296691` and 11646 on frozen `be698e8279c`)
   says "its scalar/text arms produce a NEW value". So native builds are
   correct.
3. **The HIR interpreter does not.** The HIR interpreter backend
   (`src/compiler/70.backend/backend/interpreter*.spl`) contains **no**
   `merge` handling at all (grep: 0 hits). The call falls through to
   `interpreter_control.spl:457` and fails with `unresolved method call`.

So P4 inherits a source gap. P3a compiled it faithfully.

## Second failure, not yet triaged

A 2-`it` spec run with P4 `test` gives `executed=1 passed=0 failed=1` and
`Interpret error in app.test_runner_new.test_db_lane_main: invalid operands
for <=`. Simple `<=` on variables passes under P4 `run`, so this is a
different operand shape. One guess is a value produced through the same
`merge` path, but that is inferred and not checked.

## Fix direction

Either:

- give the HIR interpreter the same scalar and text `merge` arms that MIR
  has (`+` on the two values); or
- make Pattern B require a proven collection type for `x` instead of
  rejecting only literal addends.

The first is the smaller change.
