# Seed accepts `x->m(args)` on a value-returning method but never stores the result

- **Filed:** 2026-12-01
- **Severity:** P1 / high (silent wrong result, no diagnostic)
- **Status:** OPEN (P1)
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
