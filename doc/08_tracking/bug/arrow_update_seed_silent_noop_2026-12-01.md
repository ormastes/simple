# Seed accepts `x->m(args)` on a value-returning method but never stores the result

- **Filed:** 2026-12-01
- **Severity:** P1 / high (silent wrong result, no diagnostic)
- **Status:** verification-pending (fix landed on release/1.0.0, 2026-12-03; awaiting native verification)
- **Found by:** Fable review of `doc/03_plan/compiler/tile_dsl/tile_dsl_parser_parity_inventory_2026-11-30.md`
- **Related design:** `doc/05_design/language/robust_types/robustness_effects_arrow_pin_design_2026-11-17.md`
  section 2 (contract: `x->m(a, b)` is exactly `x = x.m(a, b)`; section 2.1 already
  records the seed/self-host parity gap, but nothing records that the seed
  silently miscompiles instead of rejecting).

## Repro

```simple
class Acc:
    v: i64

impl Acc:
    fn mma(self, a: i64, b: i64) -> Acc:
        Acc(v: self.v + a * b)

fn main():
    var p = Acc(v: 0)
    p = p.mma(2, 3)
    print "assign={p.v}"      # 6
    var q = Acc(v: 0)
    q->mma(2, 3)
    print "arrow={q.v}"       # expected 6, seed prints 0
main()
```

Measured 2026-12-01 on `C:/dev/wt/appmisc-bin/simple.exe` (Rust seed, `run`):
`assign=6`, `arrow=0`, exit 0, no warning.

Additional observations on the same seed:
- Field target `h.acc->mma(2, 3)` is rejected with
  `semantic: functional update target must be an identifier` (loud, but the
  design allows field places).
- In a loop, `acc->mma(i, 2)` stays 0 (same no-op).
- A `struct` (not `class`) variant of the repro segfaulted the seed (rc 139)
  in the first attempt; not isolated, re-check when fixing.

## Expected vs actual

| form | expected | seed |
|---|---|---|
| `p = p.mma(2, 3)` | 6 | 6 |
| `q->mma(2, 3)` | 6 | 0 |

## Specs

- Repro (fails today, 1 of 2 examples, control passes):
  `test/01_unit/compiler/10.frontend/arrow_update_value_method_spec.spl`
- Prevention (field place, loop accumulation, single argument evaluation; 3 of 3
  fail today):
  `test/01_unit/compiler/10.frontend/arrow_update_field_and_loop_spec.spl`

Both specs carry `# @tag:in-development` so suite runs track them separately from
shipped green gates while the bug remains a defect in documented behaviour.

## Notes

Seed parser builds `Expr::FunctionalUpdate` (`src/compiler_rust/parser/src/expressions/postfix.rs`
around :577-593); the evaluation does not write the method result back to the
base place for non-collection receivers. Fix is out of scope for this filing.
Until fixed, write `x = x.m(args)` for value-returning methods.

## Fix (2026-12-03)

Root cause, Rust seed `src/compiler_rust/compiler/src/interpreter_helpers/patterns.rs`:
1. `handle_functional_update` stored the method result only for an allowlist of
   value kinds (`Array`, `Dict`, `Str`, `Tuple`, `Object`). A source `class`
   value is `Value::ClassInstance`, so the result was dropped. Now any non-Nil
   result of the same kind (`Object`/`ClassInstance` interchangeable) replaces
   the binding; a Nil result (in-place mutator, `arr->push(v)`) keeps it.
2. Only three statement executors special-cased `FunctionalUpdate`; loop bodies
   and other blocks went through `handle_method_call_with_self_update`, which
   evaluated a plain method call. That function now dispatches
   `FunctionalUpdate` itself.
3. Field places (`h.acc->m(a)`) now lower to `h.acc = h.acc.m(a)` through the
   ordinary assignment path instead of being rejected.

Struct variant: filed as `arrow_update_seed_struct_variant_2026-12-03` (same
root cause; the rc 139 did not reproduce on the fixed seed). Spec:
`test/01_unit/compiler/10.frontend/arrow_update_struct_method_spec.spl`.

Self-hosted parity: the pure-Simple frontend carries `arrow_update` on `Expr`
(`src/compiler/20.hir/hir_lowering/_Expressions/expression_core.spl:1235`) but
no lowering writes the result back yet; that gap is unchanged by this fix.

## Pure-Simple compiler parity (2026-12-04)

The pure-Simple parser already desugars `x->m(a)` to `x = x.m(a)`, so the
statement forms (identifier, field place, loop body) already stored the result.
Two gaps against the seed fix (#14125), now closed in HIR lowering:
- a unit-returning (in-place) method stored unit into the place; it now lowers
  to the call alone and keeps the mutated target;
- value position (`val y = x->m(a)`) lowered to `Error`; it now lowers to
  `{ x = x.m(a); x }`. The temp-bound form (`xs[i + 1]->m(a)`) also passed the
  literal flat node `0` as its block tail; the tail is now the place.
Spec: `test/01_unit/compiler/20.hir/arrow_update_lowering_spec.spl` (8 examples, incl. `val y = x->m()?`;
2 of the original 5 failed before the fix). Status stays verification-pending.
