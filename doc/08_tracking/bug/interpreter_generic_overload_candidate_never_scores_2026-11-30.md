# Interpreter overload probe: a generic candidate never scores, so a mixed set runs the wrong body
## Registered 2026-11-30 (found while fixing the generic-fn "selects none" regression of interpreter_wrong_owner_arg_overload_fallthrough_2026_11_27)

**Status:** FIXED 2026-12-01 (branch work/seed-generic-score-20261201; see "Fix" below)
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

## Fix (2026-12-01)

Interpreter (`src/compiler_rust/compiler/src/interpreter_call/mod.rs`):

- `overload_score_in_scope`: a parameter whose type mentions one of the
  candidate's own type parameters (`type_mentions_param`) accepts any value
  with score 0, like an untyped one. A matching concrete overload still wins
  (2 > 0).
- `import_bound_candidate` used to score only the FIRST declaration the
  binding resolved to (`candidate_declared_by` is a `.find`). Once a generic
  candidate scores, that would bind the generic whenever it was declared
  first. It now ranks the bound module's whole overload set
  (`declared_overload_set` + `select_overload`). `own_vs_import_bound` compares
  the best of each side's set.
- `own_vs_import_bound` signature compare: a type-parameter position renders
  as `_`, so own `fn f(v)` and imported `fn f<T>(v: T)` are the same signature
  and the own definition keeps winning the tie. Without this, the newly
  reachable 0-vs-0 tie would have been a new ambiguity error.
- `provable_class_rejection` is unchanged. A wrong-owner class offered only
  to concrete class-typed overloads is still E1003 "selects none of the
  overloads".

Compiled lane. Correction to the root-cause note above: the "select none of
them" error comes from MIR, not from `select_flatten_call_candidate`. It is in
the `private_dup_overloads` resolution at
`src/compiler_rust/compiler/src/mir/lower/lowering_expr_call.rs`. A generic `T`
parameter lowers to a registered `HirType::Any` id, not the `TypeId::ANY`
constant, so the old rule (exact TypeId match, then unique arity) missed it.
The new rule tries exact, then the unique candidate whose non-matching slots
are all Any parameters, then unique arity. Only the parameter side is relaxed.
An Any-typed argument still matches no concrete slot, so the wrong-owner
concrete-only case still errors.

Still open: the static-method note above (class-level type parameters on a
`Class__m` bare-name probe) is unchanged.

## Evidence

- Repro, release build of `9cdfe6fbadb`, interpreter lane: `box=1 other=2`.
  Before the fix it printed `box=2 other=2`.
- Before the MIR change, `mir::lower_to_mir` on `kind(Box)` failed with
  `... (TypeId(14)) vs (TypeId(16)) ... select none of them`. TypeId(14) is
  `HirType::Any` (the generic `T`) and TypeId(16) is `Struct Other`.
- cargo, `--test-threads=1`:
  - `interpreter_generic_fn_class_arg`: 16/16. New tests: kind(Box)=1,
    kind(Other)=2, both declaration orders, wrong-owner `show(qc Thing)`=22
    via `qg`, right-owner=11, own concrete beats imported generic, own
    untyped ties imported generic and wins, arg-once.
  - `generic_overload_compiled_lane` (new, JIT, not through demotion): 3/3.
  - `call_arg_single_evaluation`: 8/8.
  - `same_name_fn_binding`: 3/3.
  - `interpreter_use_lazy_tests` (simple-driver): 24/24.
- Seed `C:/dev/keep/seeds/simple-local-20261201-genscore.exe`, bootstrap
  profile, 41 MB, sha256 prefix c76065c014af4e22:
  - The repro prints `box=1 other=2` on both the interpret and jit lanes. The
    jit lane no longer reports "select none".
  - `main_overload_neg.spl` (wrong-owner, concrete-only): rc=1 with "selects
    none of the overloads" on both lanes.
  - Specs:
    - `wrong_owner_arg_overload_spec`: 4/4 with `SIMPLE_BIN` set to the seed.
      Without it the spec shells out to the worktree's stale `bin/simple` and
      fails 2/4.
    - `call_arg_single_evaluation_spec`: 16/16.
    - `mir_extern_fn_symbols_site_spec`: 3/3.
- p7 MIR probe (`_cw_logs/p7_mir_off.spl` in container-wire-base), 3
  interleaved runs per seed on a host loaded by a parallel cargo build:
  - baseline 20261130-argfast: CPU 56.8, 60.6, 59.0 s (mean 58.8 s)
  - genscore: CPU 57.3, 61.1, 59.3 s (mean 59.2 s), +0.7%, within noise
  - RSS is 1294 MB on both.
  - Absolute times are above the ~34 s idle-host figure because of the load.
    The A/B comparison is what this run shows.
