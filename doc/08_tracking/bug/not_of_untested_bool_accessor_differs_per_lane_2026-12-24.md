# not b.last() on a [bool] reads the element in the interpreter and presence natively

**Status:** open
**Severity:** P2
**Found:** 2026-12-24

| Program, `b = [true, false]` | Rust seed, interpreter and JIT | HIR interpreter | Native (Stage 2) |
|---|---|---|---|
| `not b.pop()` | true | true | **false** |
| `val v = b.pop()`, then `not v` | true | true | true |
| `not n.last()`, `n = [7, 0]` | true | true | **false** |
| `not e.last()`, `e` empty | JIT **false**, interpreter true | stops, "last on empty array" | **true** |

Native code gives a wrong value and reports nothing. Measured 2026-12-31 on Linux aarch64: seed `fb5428f32c64`,
Stage 2 `4e4a27d11abe`. Program: `test/fixtures/repro/goal_p2/not_of_untested_accessor.spl`; "true true" on every
line is right.

`if b.last()`, `and` and `or` ask for presence in the HIR interpreter and natively; the seed reads the element.

## Direction

The rule is not presence. PR #22647 chose that for the HIR interpreter, which turned the first and third row from
right to wrong and let the last one pass; it is taken back.

- Decision 9: a `bool?` is not a condition, nor an operand of `not`, `and`, `or`. The compiler reports E-OPTION-BOOL-COND.
- Decision 21: an operand is a place of type T. A direct `pop`, `first` or `last` gives the element there and stops when there is none.

One of the two has to hold for these calls in every lane:

1. **Report it.** `reject_optional_bool_condition_v1` (`src/compiler/30.types/type_infer/inference_expr_ops.spl`) reports
   `if not d.get("k")` but nothing for `b.last()`, `b.first()` and `b.pop()`: their inferred type is not `bool?`.
   It needs to recognise these calls on a list of bool, in `if`, `while`, `not`, `and` and `or`. The seed needs the same in
   `reject_optional_bool_condition` (`src/compiler_rust/compiler/src/hir/lower/expr/control.rs`). This covers `[bool]` only;
   a `[i64]` element under `not` still needs point 2.
2. **Read the element natively.** MIR lowering of `not` opens the accessor as it does for `-` and `~`.
