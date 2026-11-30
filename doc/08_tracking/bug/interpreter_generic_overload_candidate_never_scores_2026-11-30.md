# Interpreter overload probe: a generic candidate never scores, so a mixed set runs the wrong body
## Registered 2026-11-30 (found while fixing the generic-fn "selects none" regression of interpreter_wrong_owner_arg_overload_fallthrough_2026_11_27)

**Status:** OPEN
**Severity:** P3
**Lane observed:** Windows x86_64, seeds 20261128f, 20261128g, 20261130-genfix (pre-existing; not introduced by 5a2bdb4f376)
**Related:** interpreter_wrong_owner_arg_overload_fallthrough_2026_11_27,
provable_class_rejection_rejects_tier_shim_structs_2026-11-28

## Symptom

An overload set that mixes a generic candidate with a concrete class-typed one
dispatches a class argument the concrete candidate does not accept to the
concrete body.

Interpreter lane (`SIMPLE_EXECUTION_MODE=interpret`):

```
# klib.spl
pub class Other:
    k: i64
pub fn kind<T>(value: T) -> i64:
    1
pub fn kind(o: Other) -> i64:
    2

# main.spl
use klib.{Other, kind}
class Box:
    n: i64
fn main():
    print "box={kind(Box(n: 1))} other={kind(Other(k: 1))}"
```

prints `box=2 other=2` (expected `box=1 other=2`) on 28f, 28g and genfix.

Wrong-owner variant: `qb` declares `class Thing`, `show<T>(v: T) -> 22` and
`show(t: Thing) -> 11`; `qc` declares another `class Thing`. `use qc.{Thing}`,
`use qb.{show}`, `show(Thing(n: 1))` prints `show=11`: a `qc` Thing runs the
body typed for `qb`'s Thing. The generic candidate (22) is what should run.
Same on 28f, 28g and genfix.

HIR/JIT lane (`SIMPLE_EXECUTION_MODE=jit`): `kind(Box(n: 1))` is reported as
"ambiguous call to `kind`: 2 co-compiled definitions with differing
signatures ... and the argument types ... select none of them", and the
module drops to the interpreter, which then runs the wrong body as above.

## Root cause

`overload_score_in_scope` (`src/compiler_rust/compiler/src/interpreter_call/mod.rs`,
~line 226) scores each typed parameter with `value_matches_type`, which
compares the parameter's outer type NAME with the value's class. For a
parameter spelled with the candidate's own type parameter (`T`, or `Option<T>`
etc.) that compare is false for every value, so a generic candidate never
scores. Consequences:

- `import_bound_candidate` (~line 618) returns `overload_score(..).map(..)`,
  so an explicitly imported generic definition is dropped instead of bound.
- `select_overload` finds no score for the generic candidate; with no other
  match the call falls through to the Priority-5 flat map, which is
  last-registration-wins: the concrete body runs.
- `provable_class_rejection` no longer reports this as a rejection: since
  the genfix change it treats a type-parameter position as non-provable,
  which restores the pre-29a fall-through. The fall-through itself is the bug
  recorded here.

On the HIR lane a generic candidate likewise does not count as selecting the
argument type (observed as the "select none" error above). The selection
code there (`select_flatten_call_candidate`) has not been traced for this
report.

## Proposed fix

A parameter position whose type mentions one of the candidate's own type
parameters (`type_mentions_param` in `interpreter_call/mod.rs`) matches any
value with score 0. A concrete overload that matches still wins (score 2 >
0); otherwise the generic candidate is selected instead of falling through.
The HIR lowerer should get the same rule so both lanes agree.

This changes ranking in `import_bound_candidate` and `own_vs_import_bound`:
an imported generic now scores (0) where it used to be dropped, so
own-vs-import ties between an untyped own definition and an imported generic
become reachable (signatures differ, so that tie is a compile error). Review
those callers with the change.

## Related note (no change requested)

A static method called by its mangled `Class__m` bare name goes through the
same free-function probe with the method's own `generic_params` only. It does
not see the enclosing class's generics, so a parameter spelled with a
class-level type parameter is compared as a class name there as well.

## Acceptance

- Interpreter: `kind(Box(..))` returns 1, `kind(Other(..))` returns 2;
  `show(qc Thing)` runs the generic body (22).
- JIT/HIR: the same calls lower without the "select none" fallback.
- A wrong-owner class offered only to concrete class-typed overloads is still
  a type error ("selects none of the overloads").
