# Interpreter: a binding of `pop()`, `first()` or `last()` stays an option

**Status:** VERIFICATION PENDING (P1)
**Date:** 2026-12-24

`val p = xs.last()`, `p == 6` on `[5, 6]`, self-hosted `run`: false, and nothing is reported. `p + 1` and `p > 5` stop with
"invalid operands", `p.len()` and `(xs.last() as i64)` too. Full arrays, every element type. Native code answers true, 7 and true.

Since 8acb645bd47 (2026-12-24) the three methods answer an option, as they must for `if val`, `??` and `is_some`. Decision 21, rule 3, opens
it in a place of type T; the interpreter had only the stop on an empty array. rc.78 and the running Phase 3 source do not have that commit.

HIR lowering now marks the bindings for which decision 21 applies: annotated with a plain type, or never tested. The interpreter opens a
marked binding, and a direct call in an operand, a cast to a number, an index and an assignment to a plain place. An empty array stops with
"last on empty array". It holds for arrays only: a class's own `pop` keeps its declared type.

`p == Some(x)` counts as a test, so such a binding stays an option, and an empty array compares as unequal there. Before, it stopped;
this holds for native code too, which reads the same rule.

Not part of this: a return value, and `val n: i64 = o` with an option `o` that is no such call (decision 34).

Reproducer: `test/01_unit/compiler/backend/interpreter_accessor_place_spec.spl`, 69 forms. On 476aa20ce43 one of its four tests passes.
