# Interpreter accepts tuple destructuring with a wrong arity (and pads for-loops with nil)

Date: 2026-12-09. Status: OPEN. Found reviewing the seed HIR arity check
(`bind_sequence_destructure`, E1003 on a statically known tuple arity mismatch).

## Divergence

| program | seed HIR / JIT (after the check) | seed interpreter | pure-Simple HIR |
|---|---|---|---|
| `val (a, b) = (1, 2, 3)` | E1003 | runs, drops `3` | error (literal initializer, `statements.spl` `lower_hir_tuple_destructure_val`) |
| `val (a, b, c) = (1, 2)` | E1003 | fails only when `c` is read (`variable c not found`) | error |
| `for (a, b) in [(1, 2, 3)]` | E1003 | runs, drops `3` | one `let name = elem[i]` per name, no check |
| `for (a, b, c) in [(1, 2)]` | E1003 | runs, `c = nil` | `c = nil` |

The for-loop padding is deliberate (`for_loop_tuple_elements`,
`src/compiler_rust/compiler/src/interpreter_helpers/patterns.rs`): missing
elements bind `Nil`, extras are truncated, mirroring
`src/compiler/20.hir/hir_lowering/statements.spl` (`StmtKind.For`).

## Why it is a bug

- A `nil` reaches safe code with no `unsafe` (owner rule: nil only in unsafe).
- The same program is a compile error on the JIT/native lane and runs on the
  interpreter. A module that falls back to the interpreter for an unrelated
  reason silently loses the check.

## Fix direction (not done here: cross-lane)

1. Interpreter `val`/`var`: reject a `Value::Tuple` whose length differs from
   the pattern (at least N with a rest), at bind time.
2. For-loops, interpreter and pure-Simple HIR together: a tuple element of the
   wrong length is an error; keep the lenient path only for non-tuple elements
   if the owner wants `for a, b in xs` over scalars to stay a run-time failure.

## Related seed typing gaps seen in the same review (pre-existing)

- A tuple slice keeps the receiver's full tuple type (`lower_slice`,
  `hir/lower/expr/collections.rs`): `val (a, b, c) = t[0:3]` answers 333 on the
  JIT (interpreter 123), and `val (a, b) = t[0:2]` is now an E1003 naming a
  3-tuple.
- `if`/`match` arms of different tuple arity are typed by the first arm (the
  value join leaves tuples alone), so destructuring the other arm's shape is an
  E1003 with the first arm's arity in the message.
- `val [a, ..., z] = seq` binds `z` from the literal pattern index, not from
  the end (`[1, 2, 3, 4]` gives `z = 3` on both engines).
