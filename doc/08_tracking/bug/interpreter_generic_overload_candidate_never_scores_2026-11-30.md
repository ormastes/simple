# Interpreter overload probe: a generic candidate never scores, so a mixed set runs the wrong body
## Registered 2026-11-30 (found while fixing the generic-fn "selects none" regression of interpreter_wrong_owner_arg_overload_fallthrough_2026_11_27)

**Status:** FIXED 2026-12-01 (branch work/seed-generic-score-20261201; Any-relay probe `a` fixed on work/seed-any-relay-overload-20261201; see "Fix" below)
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

## Fix (2026-12-01, revised after the Opus review)

Interpreter (`src/compiler_rust/compiler/src/interpreter_call/mod.rs`):

- `overload_score_in_scope` / new `generic_position_score`: a parameter whose
  type mentions one of the candidate's own type parameters keeps its outer
  shape check. Only the parameter itself is not compared as a class name.
  - bare `T` (or `T<..>`): any value, score 0
  - `[T]`: needs an array-like value, score 4 (the array score is kept)
  - `Option<T>`, `Dict<K, V>`, etc.: the outer name must match, score 2
  - other shapes (`T?`, tuples, fn types): accepted, score 1, as before
  - A matching concrete overload still wins (2 > 0). `f<T>(xs: [T])` rejects
    `f(5)`.
- Tie rule (new `fewer_type_params`, in `select_overload` and
  `best_declared`): on an exact score tie, the candidate with fewer type
  parameters wins. So `g(v)` beats `g<T>(v: T)` in both declaration orders.
- `import_bound_candidate` used to score only the FIRST declaration the
  binding resolved to. It now ranks the bound module's whole overload set
  (`best_declared`), scanning the call's existing overload list with no
  per-call allocation. `own_vs_import_bound` compares the best candidate of
  each side.
- Behaviour change for NON-generic sets, pinned by a test: with
  `la.f(a: i64)` and `la.f(x)`, `use la.{f}` + `f("s")` now runs la's `f(x)`
  (2). It used to fall through to the process-wide set and run the
  not-imported `lb.f(s: text)` (3).
- `own_vs_import_bound` signature compare: a type-parameter position renders
  as `_`, so own `fn f(v)` and an imported `fn f<T>(v: T)` are the same
  signature and the own definition keeps winning the tie.
- `provable_class_rejection` is unchanged. A wrong-owner class offered only
  to concrete class-typed overloads is still E1003 "selects none of the
  overloads".

Compiled lane. Correction to the root-cause note above: the "select none of
them" error comes from MIR, not from `select_flatten_call_candidate`. It is in
the `private_dup_overloads` resolution at
`src/compiler_rust/compiler/src/mir/lower/lowering_expr_call.rs`. A generic `T`
parameter lowers to a registered `HirType::Any` id, not the `TypeId::ANY`
constant.

The new rule:
1. exact match;
2. otherwise the unique candidate whose non-matching slots are all Any
   parameters, taken ONLY when every other same-arity candidate provably
   rejects the call (some position pairs a concrete class argument with a
   different concrete class parameter);
3. otherwise unique arity, else the error, and the module demotes.

So `kind(Box)` compiles to the generic body, while `f([1, 2])` with
`f<T>([T])` beside `f<T>(T)` still errors and demotes instead of compiling
the bare-`T` body that the interpreter would not pick.

Still open:
- The static-method note above (class-level type parameters on a
  `Class__m` bare-name probe): FIXED on the interpreter lane, see "Static
  method follow-up" below.
- FIXED 2026-12-01, see "Any-relay fix" below: an Any-typed argument
  relayed through an untyped parameter (`fn relay(v): kind(v)` called with
  an `Other`) gave JIT=1 against interpreter=2. This was pre-existing and
  also showed on the pre-fix seeds. Probe: scratchpad `probes/a`.

### Any-relay fix (2026-12-01, branch work/seed-any-relay-overload-20261201)

Root cause: rule 1, the exact match, caught it, not `generic_fit`. Under
the run/JIT lane's lenient lowering, an untyped parameter `v` is
`TypeId::ANY`. The generic `T` slot is the same `TypeId(14)`, which is the `TypeId::ANY` constant (`type_system.rs:112`). This corrects the earlier note that `T` lowers to a separately registered `HirType::Any` id. So
`param_tys == arg_tys` matched `kind$dup0`, the generic, before
`generic_fit` ran. The MIR trace showed
`args=[TypeId(14)] cands=[([TypeId(14)], "kind$dup0"), ([TypeId(16)], "kind")] exact=Some("kind$dup0")`.
No runtime overload dispatch exists for free functions, so the fix is to
error and demote.

- An exact match whose argument list contains an Any-typed argument is
  taken only when every other same-arity candidate provably rejects the
  call. Otherwise the call falls through to "select none of them" and the
  module demotes to the interpreter, which dispatches on the runtime value.
- `provably_rejects` (also used by `generic_fit`) now compares runtime
  kinds that the interpreter's `value_type_matches_name` never crosses:
  - a class, by identity
  - a number, with int and float grouped so no widening is assumed away
  - text
  - bool

  Before, only class-vs-class counted. Arrays, generics, Any, traits and
  enums never reject. This keeps `f(v, 3)` with `f(x, n: i64)` beside
  `f(x, s: text)` compiling directly instead of demoting.
- An extern of the same name still takes the bare-name arm when nothing
  is selected. That arm existed before. None of the overload-set names seen
  in the corpus below (`expect`, `skip*`, `resolve`, `env_get`,
  `symbol_name`, `hir_owned_artifact_{store,load}_blob_v1`) has an
  `extern fn` under `src/` (checked with `git grep`).
- Widening `provably_rejects` also changes `generic_fit`: probe c
  (`f("s")` with `f(a: i64)` beside `f(x)`) now compiles to `f(x)` (2)
  instead of demoting. This is pinned by a cargo test.

Evidence: see "Any-relay verification" under Evidence.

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

### Re-verification after the review fixes (commit 921cd11031c)

The seed `C:/dev/keep/seeds/simple-local-20261201-genscore.exe` has been
rebuilt; the first build is kept as `-genscore-v1`.

- cargo, `--test-threads=1`:
  - `interpreter_generic_fn_class_arg`: 21/21
  - `generic_overload_compiled_lane`: 4/4
  - `call_arg_single_evaluation`: 8/8
  - `same_name_fn_binding`: 3/3
  - `interpreter_use_lazy_tests`: 24/24
- Specs, with `SIMPLE_BIN` set to the seed:
  - `wrong_owner_arg_overload_spec`: 4/4
  - `call_arg_single_evaluation_spec`: 16/16
  - `mir_extern_fn_symbols_site_spec`: 3/3
  - `main_overload_neg.spl` still exits 1 with "selects none of the
    overloads" in both modes.
- Review probes, interpreter / JIT ("demoted" = module dropped to the
  interpreter):

  | probe | genfix2 interp | genfix2 jit | genscore interp | genscore jit |
  |---|---|---|---|---|
  | b1 `f(5)`, `f([1,2])`, `g(5)` | 200, 200, 300 | same (demoted) | 200, 100, 300 | same (demoted) |
  | b2 (reversed order) | 100, 100, 300 | same (demoted) | 200, 100, 300 | same (demoted) |
  | c `f("s")`, `f(7)` | 3, 1 | same (demoted) | 2, 1 | same (demoted) |
  | a Any-relay `kind` | 2 | 1 | 2 | 1 (pre-existing, still open) |

  - b1 and b2 now agree with each other, so the result no longer depends on
    declaration order. `f(5)` no longer runs the `[T]` body.
  - In c, `f("s")` now runs the imported module's `f(x)` instead of
    another module's `f(s: text)`, which was not imported.
- Microbench, 200k import-bound calls (`probes/d`), CPU:
  - genfix2: 2531, 2516, 2531, 2625, 2594 ms (mean 2559)
  - genscore: 2562, 2594, 2625, 2688, 2641 ms (mean 2622, +2.5%)
  - genscore-v1: 2906, 2891 ms (+0.3 s)
- p7 MIR probe, CPU, interleaved:
  - argfast: 36.0, 34.8, 41.7 s
  - genscore: 35.3, 34.8, 41.1 s
  - parity, RSS 1295 MB on both

## Static method follow-up (2026-12-01, branch work/seed-static-class-generic-20261201)

Symptom (interpreter lane, seed `simple-local-20261201-genscore.exe`):

```
class Box<T>:
    v: T
    static fn make(v: T) -> i64:
        1
    static fn make(t: Thing) -> i64:
        2
Box__make(Other(k: 1))   # E1003: argument of class `Other` selects none of the overloads
```

- `struct Pair<T>` with `static fn of(v: T)` / `of(t: Thing)` fails the same
  way.
- `Box__opt(Some(1))` with `opt(v: Option<T>)` beside `opt(o: Other)` ran the
  `Other` body (6).
- The dot form `Box.make(..)` was not affected. Its first stage still scores
  with the method's own params only, but the later
  `exec_static_method_candidates` stage (`objects.rs`) already includes the
  class's params (`constructor_scope_type_params`).

Root cause: every static-method registration (`interpreter_eval.rs`,
`node_exec.rs`, `block_execution.rs`, `evaluation_helpers.rs`) stores a clone
of the method under `Class__m`. The clone's `generic_params` holds only the
method's own parameters. When the Priority-4 overload probe in
`evaluate_call` scores that name, `type_mentions_param(ty,
&func.generic_params)` does not see `T`:
- `value_matches_type` compares `T` as a class name, so the generic
  candidate never scores;
- `provable_class_rejection` counts the `T` position as a provable mismatch
  and reports E1003.

Fix (`src/compiler_rust/compiler/src/interpreter_call/mod.rs`):
- `mangled_static_owner_class(name, classes)` resolves the class through the
  `classes` table that is already at the call site and that the registration
  wrote. A struct is in that table too (`struct_def_to_class_def`). Every
  `__` position is tried, because an owner-mangled class name contains `__`
  itself. A prefix counts only when it names a generic class that declares a
  static `m`. It runs once per Priority-4 call, inside the
  `overloads.len() > 1` branch.
- `ScopeParams { own, class }` (two borrowed slices, no allocation) replaces
  `&func.generic_params` in `overload_score_in_scope`,
  `generic_position_score` and `provable_class_rejection`.
- The class's params apply PER CANDIDATE, and only when the candidate is one
  of that class's own methods (same name and declaration span,
  `static_method_class_params`). `FUNCTION_OVERLOADS` is keyed process-wide,
  so another module's non-generic `Box__make` is meant to keep its
  concrete check. This is design intent and is not probed: two modules
  that both declare `class Box` make `Box__make` unresolvable (E1002 "not
  found") on genscore and staticgen alike, a separate pre-existing gap.
- Tie rule: `fewer_type_params` counts the class's params for a candidate
  whose parameter types spell one of them. `static fn pick(v)` beats
  `static fn pick(v: T)` in both declaration orders.
- `import_bound_candidate`, `best_declared` and `select_named_static_overload`
  pass no class. An import binding names `Box`, not `Box__make`, and the dot
  path keeps its existing scorer.

A static method in an `impl Box<T>:` block and one in an imported generic
class (`use blib.{Box, Thing}`) are also covered. Both are observed results
(cargo tests, probe g7 and `probes/sgi`); the mechanism behind the
impl-block case was not traced.

Not covered (gaps, unchanged):
- FIXED 2026-12-01: enum static methods (`Enum__m`). Entry-module enum statics were not registered as mangled fns at all, and `mangled_static_owner` (was `_class`) now also resolves through the call site's `enums` table via `StaticOwner` (name + span match, multi-candidate path only, no per-call allocation). Evidence: cargo tests `mangled_static_method_of_a_generic_enum_sees_the_enum_type_parameter` (121) and `..._concrete_enum_still_rejects_a_wrong_class` fail before ("function `Opt__make` not found"), pass after; interpreter_generic_fn_class_arg 31/31. Imported-module enum statics: see the 2026-12-01 entry below.
- The JIT lane. A bare `Box__make` call does not resolve there ("unresolved
  external symbol 'Box__make'"), so the module demotes to the interpreter,
  which is the lane fixed here.
- Pre-existing, separate: the dot form on the JIT lane, `Box.make(Thing(..))`
  with `make(v: T)` beside `make(t: Thing)`, gives 1 where the interpreter
  gives 2. It is the same on genscore and was not changed here.

Evidence (static method follow-up). The seed is
`C:/dev/keep/seeds/simple-local-20261201-staticgen.exe`, bootstrap profile,
41 MB, sha256 prefix 5802c773262af9ed, with a `.seed-rev` sidecar.

- cargo, `--test-threads=1`:
  - `interpreter_generic_fn_class_arg`: 29/29. Eight of these tests are new:
    - class `T` with a concrete overload;
    - `[T]` and `Option<T>` shapes;
    - a single definition;
    - concrete-only wrong class is still E1003;
    - untyped vs class `T`, in both declaration orders;
    - a generic struct;
    - an impl-block static;
    - an imported generic class (`probes/sgi`: E1003 on genscore,
      `a=1 b=2 c=1 d=7` on staticgen).
  - `generic_overload_compiled_lane`: 4/4.
  - `call_arg_single_evaluation`: 13/13.
  - `same_name_fn_binding`: 3/3.
- Probes, genscore vs staticgen (interpreter lane):
  - g1, the class `T` set: E1003 before, 121 after (expected 121). JIT
    demotes and gives the same result.
  - g2, the `[T]` and `Option<T>` shapes: 76200 before, 66200 after.
    Before the fix, `Box__opt(Some(1))` ran the `Other` body.
  - g6, generic struct `Pair__of`: E1003 before, 12 after.
  - g7, impl-block static: E1003 before, 1 after.
  - g3 (single definition) gives 7 and g5/g5b (tie order) give 3 on both
    seeds.
  - g4 (concrete-only, wrong class) is E1003 on both seeds.
- #13185's probes on staticgen, interpreter and JIT, are unchanged from the
  genscore column of the table above:
  - b1 and b2: 200, 100, 300
  - c: 2, 1
  - a: 2 / 1, the pre-existing open item
  - `main_overload_neg.spl`: rc=1 with "selects none of the overloads" in
    both modes.
- `wrong_owner_arg_overload_spec`, with `SIMPLE_BIN` set to staticgen: 4/4.
- p7 MIR probe (`_cw_logs/p7_mir_off.spl`), CPU seconds, 3 interleaved runs:
  - genscore: 35.9, 33.6, 32.8 (mean 34.1)
  - staticgen: 33.9, 33.6, 33.1 (mean 33.5)
  - parity; RSS 1295 MB on both
  - genscore run 1 overlapped the spec run (wall 60.7 s against 35.9 s
    CPU). Runs 2 and 3 alone still show parity.

## Two modules declaring `class Box`: `Box__make` not found (2026-12-01)

Fixed on the interpreter lane. Seed `simple-local-20261201-genscore.exe`
reproduced `error[E1002]: function `Box__make` not found` when `pa` and `pb`
both declare `class Box` with `static fn make`, for a call from the importer of
either (the dot form `Box.make(..)` worked).

Root cause: registration (`evaluation_helpers.rs`) names a static method
`<identity>__make`, where `identity` is the bare class name only for a class no
other module owns, and the owner-mangled `__spl_flat_<stem>_<hash>__Box`
otherwise. With a collision no bare `Box__make` is registered at all, and the
call path had no step that mapped `Box__make` back through the caller's import.

Fix (`interpreter_call/mod.rs`): before the E1002 error, `scoped_static_function`
splits the name at each `__`; `imported_class_static` follows the calling
module's import binding for `Box` (re-export facades, bounded to 16 hops) to the
declaring owner and calls that owner's `<identity>__make`. Selection is by the
caller's own import, not by span. With no binding in scope and two or more
owner-mangled `..__Box__make` candidates the call is rejected as
"reference to `Box__make` is ambiguous: N modules declare class `Box`".
The failure-path only; no hot path is touched, so no perf measurement was taken.

Tests: `compiler/tests/interpreter_dup_class_static_mangled_call.rs` (3).
Not covered: the JIT lane (still demotes), enum statics.
### Any-relay verification (branch work/seed-any-relay-overload-20261201)

- Seed `C:/dev/keep/seeds/simple-local-20261201-anyrelay.exe`, bootstrap
  profile, built at `819a0b40303`, sha256 prefix ba192d5ed9efabd5.

  | probe | interpret | jit (genscore) | jit (anyrelay) |
  |---|---|---|---|
  | a | `anyarg_other=2` | `1` (wrong) | `2`, demoted (select none) |
  | b1 | `f_int=200 f_arr=100 g_int=300` | same, demoted | same, demoted |
  | b2 | `f_int=200 f_arr=100 g_int=300` | same, demoted | same, demoted |
  | c | `f_text=2 f_int=1 o=0` | same, demoted | same, now compiled (no select none) |
  | neg (`main_overload_neg.spl`) | rc=1 "selects none of the overloads" | — | rc=1, same error |

  Probe c no longer demotes: `f("s")` with `f(a: i64)` beside `f(x)` now
  selects `f(x)` via `generic_fit`, because the `i64` rival provably rejects
  `text`.
- cargo, `--test-threads=1`:
  - `generic_overload_compiled_lane`: 8/8. New tests: probe c `f("s")` = 2 compiled directly; Any-relay matches the
    interpreter or demotes; a statically typed `Other` compiles directly
    (2); `f(v, 3)` with an `i64`/`text` rival compiles directly (1). The
    test helper now lowers with `lower_with_context_lenient`, as the
    run/JIT lane does, so an untyped parameter is `TypeId::ANY`.
  - `interpreter_generic_fn_class_arg`: 21/21.
  - `call_arg_single_evaluation`: 13/13.
  - `same_name_fn_binding`: 3/3.
- Specs, with `SIMPLE_BIN` set to the seed:
  - `wrong_owner_arg_overload_spec`: 4/4.
  - `mir_extern_fn_symbols_site_spec`: 3/3.
- p7 MIR probe, interpreter lane, 3 interleaved runs:
  - genscore: CPU 33.3, 31.5, 29.8 s (mean 31.5 s)
  - anyrelay: CPU 31.6, 29.7, 30.3 s (mean 30.5 s)
  - parity; `mir_hash=483848787` is identical, and RSS is 1294 MB on both.
  - p7 cannot run in jit mode on either seed: whole-program HIR fails on the
    `compiler.*` import first. So it carries no demotion signal.
- JIT demotion check: the first 12 `test/01_unit/compiler/mir/*_spec.spl`
  files, run with `SIMPLE_EXECUTION_MODE=jit`.
  - genscore and anyrelay both show 0 "select none" and 0 `jit-fallback`
    lines, with 96 passed on each.
  - Those runs print 106 co-compiled-definition warnings for 10 overload
    sets, so the overload sets are present. This does not prove that MIR
    lowering reached the changed call sites. Demotion beyond the probes is
    therefore not measured: probe a now demotes, and probe c no longer does.

### Follow-up (2026-12-01, `work/seed-dup-class-static-followup-20261201`)

- `scoped_static_function` / `ambiguous_static_reference` are split: the
  ambiguity check no longer sits inside the `__` split loop (it used the whole
  name on every pass), and only the failure path reports it.
- The facade walk is the existing `owner_module_def` (now `pub(crate)`), so a
  `export use m.*` edge resolves and the caller's OWN declaration is found by
  the first lookup (`flatten_owner_mangled_name(current, class)`).
- Tests that failed before this change: `caller_declaring_its_own_box_resolves_to_it`,
  `class_name_containing_double_underscore_resolves`.
- Item 4 (first-loaded class keeps its bare name; a `Box__make` from the importer of the second `Box` runs the first's static): not reproduced; pinned by test. The case
  `import_of_second_loaded_class_beats_first_loaded_bare_name` passes on the pre-change code, so no speculative pre-Priority-4 guard was added (it would put a check on every identifier call). The `*`
  glob facade case (`glob_facade_import_resolves_to_declaring_class`) passed
  on the pre-change code in this lane, so those two tests guard the behaviour
  but do not discriminate; the bare-name hazard stays unproven by a probe.

- FIXED 2026-12-01: statics of IMPORTED types were never overload-tracked (class, struct, enum and `impl` alike; the earlier note that imported class statics already were was wrong). `register_definitions` in `evaluation_helpers.rs` put each mangled `Type__m` in `local_functions`/`global_functions`/`exports`, which keep only the LAST overload; `FUNCTION_OVERLOADS` was fed solely by the use-unpack path, which pushes that one exported def. So `Opt__make("s")` with a generic `make(v: T)` beside `make(v: i64)` had a single candidate and ran the concrete one. New `track_static_overload` (ptr_eq-deduped, so the later unpack push does not double-register) is called at the four static-registration sites; variant constructors are untouched. Evidence: `tests/interpreter_imported_enum_static_overload.rs` (entry parsed alone so imports load through the runtime registration path): `imported_enum_mangled_static_scores_generic_overload` and `imported_class_mangled_static_scores_generic_overload` fail before (`Ok(2)` vs `Ok(0)`), pass after; seed probe `Opt__make("s")` printed `concrete` before.
  Fixed 2026-12-02 (see Follow-up below): the dotted form `Opt.make(..)` on an imported enum goes through the `functions.get("Opt__make")` fallback in `interpreter_call/mod.rs` (~2938) with no scoring, so it runs the last-registered overload (`Opt.make(5)` -> generic in the probe).
  Fixed 2026-12-02 (see Follow-up below; Opus review 2026-12-01): enum statics key by the bare enum name (`evaluation_helpers.rs` ~427), while class and struct statics key by an owner-mangled identity. If two imported modules declare an enum with the same name, all of their overloads now pool under one `Opt__make`. Nothing filters that pool by owner: the `own` filter is empty for an importer, `import_bound_candidate` finds no binding, and the span match only picks type params. A foreign concrete overload can therefore outscore the generic one. This is not new (each module's last export already pooled, and `global_enums` is last-wins by bare name), but this fix widens it from one foreign overload to all of them. Fix: key enum statics by owner identity, as classes do.

### Static-method overloads on the compiled lane (2026-12-01, branch work/seed-jit-static-parity-20261201)

Root cause. The co-compiled overload registry in
`mir/lower/lowering_core.rs` skipped every function whose name contains `.`,
on the grounds that `Type.method` cannot collide. A static method has no
`self`, is called directly by name, and CAN be overloaded: `make(v: T)` beside
`make(t: Thing)` in `class Box<T>` were both emitted as `Box.make`, and the
call `Box.make(Thing(..))` ran the first definition (1; interpreter 2).
Separately, the interpreter-registered bare name `Box__make` is no function in
the MIR module, so the call was an unresolved external and the whole module
demoted.

Fix (`lowering_core.rs`, `hir/lower/expr/mod.rs`):
- only INSTANCE methods (a `self` parameter) are skipped; static methods enter
  `private_dup_overloads` and use the same exact / `generic_fit` / arity /
  "select none" selection as free functions.
- HIR (`hir/lower/expr/mod.rs`, `static_method_by_bare_name`): a bare
  `Class__m` that no scope resolves and that spells a declared static method
  lowers to `Global("Class.m")` with its return type, so it takes the same
  selection. Release has the interpreter selecting like `Box.make` for the
  bare name (#13352). Resolving it in MIR only compiled but typed the result
  as untyped (an interpolated call printed `0.0`/`nil`), hence HIR.

Tests (`tests/generic_overload_compiled_lane.rs`, 13/13; 4 fail before the
fix): `Box.make(Thing)` = 2; `Box.make(Other / 5 / "s")` = 1;
`Box__make(Thing)` = 2; `Box__make(Other / 5)` = 1; an interpolated `Box__make(..)` keeps its `i64`
type.

Verification (seed `simple-local-20261201-jitstatic.exe`, bootstrap profile;
cargo `--test-threads=1`: `generic_overload_compiled_lane` 13/13,
`interpreter_generic_fn_class_arg` 31/31, `call_arg_single_evaluation` 13/13,
`same_name_fn_binding` 3/3). Interpreter / JIT:

| probe | anyrelay interp | anyrelay jit | jitstatic interp | jitstatic jit |
|---|---|---|---|---|
| a | 2 | demoted, 2 | 2 | demoted, 2 |
| b1, b2 | 200 100 300 | demoted, same | same | demoted, same |
| c | 2 1 0 | same | same | same |
| `Box.make(Thing)` | 2 | 1 (wrong) | 2 | 2 |
| `Box.make(Thing/Other/5/"s")` | 2 1 1 1 | 1 1 1 1 | 2 1 1 1 | 2 1 1 1 |
| `Box__make(Thing/Other/5)` | 2 1 1 | demoted (unresolved symbol) | 2 1 1 | 2 1 1 compiled |

p7 MIR probe (interpreter lane, 3 interleaved runs, CPU): anyrelay 32.5, 31.7,
31.2 s; jitstatic 30.8, 31.7, 31.9 s; `mir_hash=483848787` and RSS 1303 MB
identical.

### Follow-up (2026-12-02, `work/seed-enum-static-owner-key-20261201`)

Both "Still open" items above are fixed.

- Dotted `Opt.make(..)`. The real route for an imported enum is not the
  `functions.get("Opt__make")` fallback in `interpreter_call/mod.rs`: an
  `EnumType` receiver goes through `evaluate_method_call`
  (`interpreter_method/mod.rs`), which ran the first static of that name in
  `enum_def.methods` with no scoring (`Opt.make(5)` printed 1 beside a
  `make(v: i64)` overload). Both routes now call `mangled_static_name` and
  dispatch the result through `evaluate_identifier_user_call`, the same path as
  `Opt__make(..)` (`FUNCTION_OVERLOADS`, `mangled_static_owner`).
- Enum statics keyed by bare name. `register_definitions` now computes
  `lazy_class_identity` for an enum and registers its statics as
  `<identity>__m`; the enum stays registered by bare name (variants carry the
  bare name), and a renamed enum is also put in the flat tables under its
  identity so scoring finds its type parameters. An `impl Opt:` of the same
  module uses that identity for its statics. Enum owners join the class owner
  census (`note_enum_owner`), so `class_name_is_shared` / `scoped_static_name`
  (the former `scoped_static_function` core) apply unchanged.
- Resolving through the caller. The first-loaded enum keeps the bare
  `Opt__m`, so a caller that sees the second `Opt` would still hit it. Bare
  names of a renamed enum are recorded (`note_shared_enum_static`, empty unless
  two modules declare one enum name) and `evaluate_identifier_user_call`
  redirects those to the caller's identity via `owner_module_def`. Generic
  parameters come from the enum the caller sees (`scoped_static_enum`), because
  the flat `enums` table is last-wins by bare name.
- The entry module's own `use m.{Opt}` recorded no owner binding in the
  unflattened (runtime-import) lane, so the walk from `<entry>` found nothing.
  It now records one for enum items only.
- Tests (`tests/interpreter_enum_static_owner_key.rs`, all 4 fail before):
  `dotted_call_on_imported_enum_scores_overloads`,
  `same_named_enums_do_not_pool_statics_first_loaded_is_imported`,
  `same_named_enums_do_not_pool_statics_second_loaded_is_imported`,
  `concrete_enum_resolves_to_its_own_statics_when_loaded_second`.
- Not covered: a same-named enum and an in-file `impl` of an enum declared by
  ANOTHER module still key by the bare name (as for classes). The flattened
  lane (`node_exec.rs` / `interpreter_eval.rs` enum registration) still keys
  enum statics by the bare name; this change covers the runtime-import lane. (Module-level flattened registration in `interpreter_eval.rs` fixed 2026-12-03, see the follow-up below; block-scoped enum registration in `node_exec.rs` / `block_execution.rs` still keys by the bare name. Block scope: fixed 2026-12-03, see "Block-scoped enum statics" below.)
- Seed evidence (`<seed> run`, multi-module probes in
  `C:/dev/lanes/enum-owner-key-probes/src/pkg`, interpreter mode). genscore seed
  (before) vs `simple-local-20261201-enumkey.exe` (after, bootstrap profile,
  built at the fix commit):
  - `main1` (generic `Opt` only): `dot5=1 dots=1 mg5=2 mgs=2` -> `dot5=2 dots=1 mg5=2 mgs=1`.
  - `main3` (imports the concrete `Opt`, generic one loaded second):
    `dot5=10 dots=10 mg5=2 mgs=2` -> `dot5=20 dots=10 mg5=20 mgs=10`.
  - `main2` (imports the generic `Opt`, concrete one loaded second) is NOT
    fixed under `run`: `mg5=20 mgs=20` -> `dot5=2 dots=10 mg5=2 mgs=10`
    (`dots`/`mgs` should be 1). The seed's `run` registers imported enums through
    the flattened-AST lane (`interpreter_eval.rs`, the source of the
    `enum-bare-name-ambiguous` warning), not `register_definitions`; the
    cargo tests exercise the runtime-import lane, where the same shape passes.
    Enum statics there (`interpreter_eval.rs` ~957, `interpreter/node_exec.rs`
    ~1063, `interpreter_call/block_execution.rs`) still key by the bare name.
    Fixed 2026-12-03 for `interpreter_eval.rs` (module-level flattened lane keyed by owner; see the follow-up below); `node_exec.rs` and `block_execution.rs` fixed 2026-12-03 (see "Block-scoped enum statics" below).
- p7 MIR probe (interpreter lane, cwd = this worktree, 3 interleaved runs):
  genscore CPU 38.2/37.6/36.1 s (mean 37.3), enumkey 36.0/35.7/37.2 s (mean
  36.3), RSS 1305 MB on both. Parity.

### Review corrections (2026-12-02)

- Enum owners now have their own census (`ENUM_NAME_OWNERS`), cleared with
  `CLASS_NAME_OWNERS` and `SHARED_ENUM_STATICS` in `clear_module_cache`. An
  enum and a class of one name never rename each other (pinned by
  `enum_and_class_census_are_independent` and
  `enum_and_class_of_one_name_do_not_rename_each_other`).
- Correction to the cost wording above: the per-call probe is NOT a single
  emptiness check once `SHARED_ENUM_STATICS` is non-empty (two modules declare
  an enum of one name). Then every identifier call hashes its name against the
  set, and an overloaded static call additionally runs
  `shared_enum_statics_present()` plus a `scoped_static_enum` lookup. Programs
  with no same-named enums pay only the emptiness check.
- Fixed 2026-12-03 (see the follow-up below): an `impl Opt:` that appears BEFORE the enum in the same file
  finds no `enum_identities` entry and registers its statics under the bare
  name.
- Fixed (Opus re-review): statics from an `impl Opt:` block of a renamed enum
  registered under the identity but never entered `SHARED_ENUM_STATICS`, so
  `scoped_static_enum` and the bare-name redirect were skipped and the
  generic-overload scoring bug returned for a second-loaded generic enum whose
  overloads come only from `impl`. The impl static loop now notes them too.
  Pinned by `impl_only_generic_statics_of_second_loaded_enum_are_scored`
  (fails without the fix: `Opt.make("s")` ran the concrete overload).

### Follow-up (2026-12-03, `work/enum-statics-flattened-lane-20261203`)

The three remaining enum-static gaps are closed. No `Value::Enum` rename was
needed: as on the runtime-import lane, the enum itself keeps its bare name and
only its statics are keyed by owner.

- Flattened `run` lane (gap 1). `evaluate_module_impl`'s first pass now records
  every enum's owner in `ENUM_NAME_OWNERS`. The owner comes from the loader's
  owner attribute, or `<entry>` when the enum has none. The second pass then
  registers enum statics, and the statics of an `impl` of an enum its own
  module declares, under `enum_static_key(name, owner)`:
  - The first recorded declarer keeps the bare `Opt__m`.
  - Every later declarer uses `__spl_flat_<stem>_<hash>__Opt__m`, and its bare
    name is entered in `SHARED_ENUM_STATICS`.
  The existing caller-scope redirect (`is_shared_enum_static` ->
  `scoped_static_name` -> `owner_module_def`) and `scoped_static_enum` then
  resolve both `Opt__make(..)` and `Opt.make(..)` exactly as they do on the
  runtime-import lane.
- `impl Opt:` before `enum Opt` (gap 2).
  - Runtime-import lane: `register_definitions` records every enum of the
    module before any item registers, and registers enums first. An earlier
    `impl` therefore uses the enum's key and enriches the enum's definition;
    before this change, a generic impl-first enum lost its type parameters for
    scoring.
  - Flattened lane: the census is complete before the second pass, so the
    position of the `impl` no longer matters.
- Class and enum sharing one name (gap 3; NOT fully closed by #13866, see "Review defects of #13866" below). The censuses stay independent and
  neither type is renamed. Only the static keys separate:
  - Enum loaded after the class: `enum_static_key` also yields the owner key
    when another module's class holds the name.
  - Class loaded after the enum (runtime-import lane): `class_static_key` keys
    the class's statics by its owner identity and notes the bare name as
    shared.
  - The entry's `use m.{Opt}` of a class now records an owner binding (it
    already did for enums) when an enum of that name is already registered.
  - `resolve_class_in_scope` answers "no class" when the caller's `Opt` is an
    enum. `handle_constructor_methods` then runs the enum static for
    `Opt.make(..)`, because the flat env binds `Opt` to the class constructor
    in both lanes.
- Not covered:
  - `Opt.Yes` variant access when the flat `Opt` is another module's class.
  - Statics of an `impl` of an enum declared by ANOTHER module (they still key
    by the bare name).
  - Statics added by an `impl` of a class whose static key moved.
  - Block-scoped enums (`node_exec.rs`, `block_execution.rs`; fixed 2026-12-03, see below); no probe
    reaches them.
- Tests: `tests/interpreter_enum_static_flattened_lane.rs` (15; the first 12 existed before the fix, 3 third-module cases were added after it). Each test runs
  its case on both lanes and asserts `(flattened, runtime-import)`.
  - Before the fix, 8 of 12 failed:
    - `generic_enum_loaded_first_is_imported`: `(Ok(2), Ok(0))`.
    - The four impl-first cases: `(Ok(0), Ok(2))`, `(Ok(2), Ok(1))`, `(Ok(1), Ok(2))` and `(Ok(0), Ok(1))`.
    - Three class/enum cases: `(Ok(1), Ok(1))`.
  - The other 4 passed before and guard behaviour without discriminating.
  - After the fix, 15/15 pass.
  - Also green (`--test-threads=1`): `interpreter_enum_static_owner_key` 6/6,
    `interpreter_imported_enum_static_overload` 3/3,
    `interpreter_dup_class_static_mangled_call` 7/7,
    `interpreter_generic_fn_class_arg` 31/31, `call_arg_single_evaluation` 13/13,
    `generic_overload_compiled_lane` 13/13, `same_name_class_owner_identity` 16/16,
    `same_name_fn_binding` 3/3, `class_identity_kind_propagation` 32/32,
    `enum_variant_arity` 11/11, `flatten_facade_reexport_owner_binding` 4/4,
    `flatten_single_symbol_reexport` 4/4,
    `interpreter_imported_global_same_name_shadow` 3/3,
    `interpreter_private_fn_cross_module_collision` 6/6,
    `interpreter_same_name_type_regressions` 2/2.
  - Pre-existing failures, unrelated to this change:
    - `interpreter_flattened_module_globals`: 4 failures, identical on the
      untouched release source.
    - `interpreter_group_import_module_name_collision::path_derived_main_namespace_remains_suppressed`:
      a private-fn visibility error. Its fixture declares no enum or class, and
      it was not re-run on the base source.
- Seed `C:/dev/keep/seeds/simple-local-20261203-enumflat.exe` (bootstrap
  profile, built at `92a6dd146be`, sha256 prefix 50b074086dd8ca49). Probes are
  in `C:/dev/lanes/enum-flat-probes/src/pkg`; columns are enumkey (before) and
  enumflat (after):
  - `main2`: `dot5=2 dots=10 mg5=2 mgs=10` before, `dot5=2 dots=1 mg5=2 mgs=1` after.
  - `main4`: `a=10 b=10 c=2` before, `a=1 b=1 c=2` after.
  - `main5` (generic `Opt` imported, impl-first concrete loaded second):
    `20 10 20 10` before, `2 1 2 1` after.
  - `main7` (enum imported, class loaded second): `mg5=20 dot5=30` before,
    `mg5=20 dot5=20` after.
  - `main1`, `main3`, `main6` and `main8` are unchanged and correct.
  - The JIT still demotes every probe (unresolved `Opt__make`), as before.
- No HIR/MIR file is touched, so the native-build smoke was not rerun.
- p7 MIR probe (interpreter lane, cwd = this worktree, 3 interleaved runs, CPU):
  - enumkey: 32.9, 34.2, 31.5 s (mean 32.9).
  - enumflat: 31.6, 34.5, 32.0 s (mean 32.7).
  - `mir_hash=483848787` on all runs; RSS about 1345 MB on both. Parity.
- Callers other than the entry, both lanes, all green. These 3 tests were
  added after the fix, so they guard behaviour rather than discriminate:
  - the second-loaded enum calling its own statics, including a static that
    calls a sibling;
  - a third module importing the second-loaded enum;
  - a third module importing a class loaded after a same-named enum.
- `clear_entry_owner_classes` now also drops `<entry>` from
  `ENUM_NAME_OWNERS`, so an in-process re-run of an entry records its enums
  afresh.
- Lib tests filtered to `census enum_static module_cache evaluation_helpers`:
  35/35 pass, including `enum_and_class_census_are_independent`.
- `simple-compiler` warning count is unchanged (9).
- p7 re-check on the final seed (2 interleaved pairs, CPU):
  - enumkey: 33.8, 33.5 s.
  - enumflat: 33.7, 32.1 s.
  - `mir_hash=483848787`.

### Block-scoped enum statics, and review defects of #13866 (2026-12-03, `work/enum-statics-block-scope-20261203`)

#### Block-scoped enum statics

- The gap was real. Probe: a module
  `enum Opt` with `static fn make() -> 10`, and `f1`/`f2` that each declare a
  local `enum Opt` (`make` -> 1 / 2). The output after calling `f1` and `f2`:
  - `lazyjit` seed: `after top=1 topm=1`. The module `Opt.make()` and
    `Opt__make()` ran the last function-local `make`.
  - `enumblock` seed: `after top=10 topm=10`.
- Root cause: `node_exec.rs`'s `Node::Enum` arm inserted each static into the
  module-wide `functions` table under the bare `Opt__m`, and never removed it.
  `block_execution.rs` (BDD `it` bodies, block closures) registered no statics
  at all, so `Opt.make()` there resolved to the module `Opt`'s static.
- Fix (final design, after the third review): `bind_block_enum_statics`
  (`node_exec.rs`), shared by all three arms, binds the statics into ONE
  hidden local of the declaring scope, `BLOCK_ENUMS`: an Arc-shared
  `Value::Dict` from enum name to its static group. A statement-level enum
  never enters `functions`; an enum a macro emits still does (see the second
  review below).
  - A static runs like a module static: `exec_function_with_captured_env`
    over a fresh frame seeded with the table only (`block_enum_frame`, one
    shared entry), not a closure call over a copy of the declaring scope.
    Inside it, `Opt` and the siblings resolve from that table.
  - The table never touches the module function table. A declaring function
    that recurses rebinds one entry per activation; nothing grows, and no
    `module_cache` clear is involved.
  - Statics do not see the declaring function's locals. Base parity: base
    ran them from the module table.
  - An enum declared in a nested block ends with that block: the block's
    scope-shadow capture (`interpreter/block_exec.rs`,
    `capture_block_enum_shadows`) saves and restores the one table key.
  - `Opt.m(..)` on an `EnumType` receiver consults the table first
    (`interpreter_method/mod.rs`); `Opt__m(..)` before the shared-enum
    redirect (`evaluate_identifier_user_call`, every `__` split tried);
    `Opt__m` as a value is a function closing over the table frame only
    (`interpreter/expr/literals.rs`). Each lookup is gated on
    `is_local(BLOCK_ENUMS)`, so a module enum dispatch pays one set probe.
  - Superseded versions: lexical `Opt__m` locals with a two-pass snapshot,
    a whole-group rebind per call, a per-declaration captured scope with a
    deep-copied `Value::Tuple` group, then an Arc-shared group. All but the
    last cost O(group) per call; that one and its predecessor still paid a
    closure call over the declaring scope (see the third review).
- Tests: `tests/interpreter_enum_static_block_scope.rs`, 6 tests.
  - Before the fix, 3 of the first 4 failed:
    - `function_local_enum_statics_do_not_clobber_module_enum` (2).
    - `nested_function_sees_enclosing_local_enum_statics` (2).
    - `it_block_enum_statics_shadow_module_enum`: 1010110 instead of 101110.
  - `two_functions_with_same_named_local_enums_keep_their_own_statics` already
    passed before the fix; it is a guard.
  - Two more added after the fix (sibling calls and recursion inside a
    function-local and an `it`-local enum) also fail on the base release
    source.
- Not covered:
  - An instance method of a block-local enum (`Opt.Yes.tag()`) is not found
    (E1013). This is also true on the base. When a module-level `Opt` exists,
    the instance method resolves to the module enum's method.
  - Variant lookups still use the bare-name `BLOCK_SCOPED_ENUMS` /
    `GLOBAL_ENUMS` tables, which are never scoped.
  - Overloaded statics of a block-local enum: the last one by name wins, as
    before. No overload scoring.
- Pure Simple: not affected in this form.
  - The core parser's `parse_statement` (`10.frontend/core/parser_stmts.spl`)
    has no `enum` statement arm; `TOK_KW_ENUM` is consumed only by module-level
    declaration parsers. A function body therefore cannot declare an enum.
  - The `ENUM_NAME_OWNERS` / `SHARED_ENUM_STATICS` machinery that #13866 added
    is seed-only, so the review defects below have no pure-Simple counterpart.
  - Still open: the core interpreter keys enum statics by the bare
    `Type__member` (`eval_access.spl` `func_table_lookup`). Structs use the
    owner-keyed `struct_member_decl`; enums do not. That is the broader
    same-named-enum gap, not changed here. This was checked by reading the
    code; no pure-Simple full-CLI binary is available on this host to run it.

#### Review defects of #13866 (gap 3 was not fully closed)

- P1, entry enum beside an imported class.
  - Symptom: `Opt.make(5)` ran the class static (30) while `Opt__make(5)`
    ran the enum's (1).
  - Cause: `record_flattened_owner_enum` skips untagged (entry) enums, so
    `owner_module_enum` missed `<entry>`. The enum census does record
    `<entry>`.
  - Fix: a new `record_entry_owner_enum` records them under `<entry>` in
    `FLATTEN_OWNER_ENUMS`, matching the census.
  - That exposed a second miss on the runtime-import lane. Its fix:
    `mangled_static_name` now scopes when the bare name is in
    `SHARED_ENUM_STATICS`.
  - Test: `entry_declared_enum_beside_imported_class_runs_its_own_static`,
    `(Ok(2), Ok(2))` before the fix.
- P1, `Opt.Yes` on an imported enum beside a class failed with "class `Opt` not
  found in this scope".
  - Cause: `resolve_class_in_scope` correctly answers `None` when the caller's
    `Opt` is an enum. The `Value::Constructor` field-access arm
    (`interpreter/expr/calls.rs`) then went straight to E1014, and only its
    class-found branch tried the enum variant.
  - Fix: both branches now use one helper, `enum_variant_of_name`.
  - Test: `imported_enum_variant_beside_class_loaded_first`, which errors on
    both lanes before the fix.
  - Guards added after the fix: a payload variant (`Opt.Some(3)`), and an entry
    enum with an `impl` static and an instance method.
- P2, owner state across entries.
  - Cause: `clear_module_cache_selective` kept `ENUM_NAME_OWNERS` and
    `SHARED_ENUM_STATICS`, and `FLATTEN_OWNER_ENUMS` was never cleared.
  - Fix: `retain_enum_owners`, applied with the class-owner predicate (stdlib
    kept on a selective clear, `<entry>` dropped on an entry clear). It also
    drops shared static names whose type no longer has two declarers.
    `clear_module_cache` clears `FLATTEN_OWNER_ENUMS`.
  - Lib tests `selective_clear_drops_non_stdlib_enum_owner_state` and
    `entry_clear_drops_shared_statics_the_entry_made_shared` both fail before
    the fix.
  - Still open: a non-entry module that a previous entry loaded is retained in
    the owner census until a selective or full clear, exactly as class owners
    are.

#### Verification (after rebase onto `origin/release/1.0.0`)

- Green with `--test-threads=1`:
  - `interpreter_enum_static_block_scope` 6/6.
  - `interpreter_enum_static_flattened_lane` 19/19.
  - `interpreter_enum_static_owner_key` 6/6.
  - Filtered lib tests (`census enum_static module_cache owner_enum
    untagged_enum` plus the 2 new tests): 35/35.
- Green before the final rebase:
  - `interpreter_imported_enum_static_overload` 3/3.
  - `interpreter_dup_class_static_mangled_call` 7/7.
  - `interpreter_generic_fn_class_arg` 31/31.
  - `same_name_class_owner_identity` 16/16.
  - `class_identity_kind_propagation` 32/32.
  - `enum_variant_arity` 11/11.
  - `flatten_facade_reexport_owner_binding` 4/4.
  - `interpreter_same_name_type_regressions` 2/2.
  - `bdd_block_local_shadows_module_global` 2/2.
  - `call_arg_single_evaluation` 13/13.
  - `interpreter_private_fn_cross_module_collision` 6/6.
  - `same_name_fn_binding` 3/3.
- `interpreter_flattened_module_globals` has the same 4 pre-existing failures
  recorded above.
- `simple-compiler` warning count is unchanged (9).
- Seed: `C:/dev/keep/seeds/simple-local-20261203-enumblock.exe`, bootstrap
  profile, built at `d492c5c40e2`, sha256 prefix 9613a7ec9bded23b.
- No HIR/MIR file is touched.
- p7 MIR probe (interpreter lane, cwd = this worktree, 3 interleaved runs, CPU):
  - lazyjit: 57.95, 57.83, 59.53 s (mean 58.4).
  - enumblock: 57.91, 59.75, 60.00 s (mean 59.2, +1.3 %).
  - `mir_hash=483848787` on all runs; RSS about 1353 MB on both.
  - Parity within noise. The absolute time is about 1.8x the usual 31-33 s
    because the host was heavily loaded (concurrent cargo builds); base and
    new were interleaved under the same load.

#### Fable review fixes (2026-12-04, same branch)

The Fable review blocked the first version. These are its findings and what
changed.

- P1, sibling chain. Inside a function-local `Opt`, `cnt(n) = Opt.cnt(n-1) +
  Opt.c()` failed with "function `Opt__c` not found". The `a -> b -> c` chain
  failed the same way. With a module-level `Opt` that also declares `c`, the
  chain ran the module's `c`.
  - Cause: the two-pass snapshot left siblings unbound from the second hop on.
  - Fix: the scope carries the whole static group (see the mechanism above).
  - Probe with a module `Opt` (`chain`, expected 3111), comparing lazyjit (base), enumblock (first fix) and enumblock2:
    - lazyjit: `3111 top=1`.
    - enumblock: `18010110 top=9000`.
    - enumblock2: `3111 top=9000`.
    - The base gets the chain right only by clobbering the module `Opt` (`top=1`).
  - The same probe without a module `Opt`:
    - lazyjit: "variable `Opt` not found".
    - enumblock: "function `Opt__c` not found".
    - enumblock2: `3111`.
- The "falls through to the module table" note is gone. Two-hop calls now
  resolve to the block group.
- Tests added to `interpreter_enum_static_block_scope.rs`:
  - Recursion with a sibling call, plus a 3-link chain, for a function-local
    enum and an `it`-local enum, each with and without a module namesake.
  - On the base release source, 3 of the 4 fail: `it_block_recursion_and_chain`
    with 0, `it_block_recursion_and_chain_beside_module_namesake` with 5007000,
    and `function_local_recursion_calls_sibling_at_every_level` with an error.
  - `function_local_recursion_and_chain_beside_module_namesake` passes on the
    base, because the base clobbers the module `Opt`.
  - On the first fix, the probes above show both function-local shapes failing.
- P3, macro-emitted enums. Verified as a regression of the first fix: a
  macro's `emit` block runs its nodes in an expansion-local env, so the
  statics died with it (`Opt__make()` -> E1002; base `make=7`).
  - Fix: `publish_emitted_enum_statics` (`macro/expansion.rs`) puts them in the
    module table, as the base did, for both `emit` blocks and bare macro
    statements.
  - Test: `macro_emitted_enum_statics_stay_module_visible`.
- P3, no-class variant fallback. That branch now answers only from
  `owner_module_enum`, never a bare-name `GLOBAL_ENUMS` hit. (The claim made
  here first, that no test reaches a miss on this path, was wrong; see the
  second review.)
- P3, the `Enum.m` dispatch builds `Enum__m` once. `mangled_static_name_from`
  takes the prebuilt name.
- P3, a stdlib enum's statics after a selective clear.
  - Flattened lane: still reachable. Pinned by
    `tests/interpreter_enum_static_selective_clear.rs`.
  - Runtime-import lane: NOT reachable. On the second entry run, the cached
    `bval` resolves `Opt__make` from `<entry>` and gets the other enum's
    static (`(Ok(0), Ok(1))`). The base release source gives the identical
    result, so this branch did not cause it. It stays open, and no failing
    test was added.
- Seed after the review fixes: `C:/dev/keep/seeds/simple-local-20261204-enumblock2.exe`
  (bootstrap profile, built at `54909ad11b5`, sha256 prefix `977694ce4cdb13b1`).
- Perf, `p7_mir_off.spl` via `measure.ps1`, 3 interleaved runs, CPU ms
  (lazyjit base / enumblock2): 37109 / 36516, 34656 / 34969, 35547 / 34312.
  Means 35771 / 35266. `mir_hash=483848787` on every run, peak RSS ~1364 MB
  on both. No regression on p7, which calls no block-local enum static, so it
  does not measure the block-static call path; the second review found that
  path regressed (below). The host was loaded (wall time varies 37-53 s).

#### Second review fixes (2026-12-04, same branch)

The Fable re-review blocked again. Findings and what changed:

- P1, block-static call cost. The first fix rebound the whole group on every
  call (group of 2: 1.9x lazyjit, group of 18: 4.0x on 600k calls).
  - Step 1 (`5fcfe9a0e46` before rebase): one captured scope per declaration
    holds the group; a call records one anchor entry. Measured 1.8x / 2.3x:
    the group was still a `Value::Tuple`, deep-copied with every callee frame.
    That commit's message calls the call O(1); it was not.
  - Step 2: the group is an Arc-shared `Value::Dict` keyed by static name,
    and the scope drops its inherited dirty set.
  - Step 3: the scope drops the declaring block's per-member block-local
    tracking (N entries copied into every frame).
  - Perf after step 3 (seed `enumblock4`), `measure.ps1`, 3 interleaved
    runs, CPU ms, lazyjit / enumblock4.
    Probes are the reviewer's: 300k calls of `Opt.add` that calls a sibling,
    with 2 and 18 statics.
    - group of 2: 7156 / 9875, 6969 / 9734, 7281 / 10375. Means 7135 / 9995
      (1.40x).
    - group of 18: 8562 / 10375, 9062 / 10297, 8984 / 10688. Means 8869 /
      10453 (1.18x).
    - p7 (`p7_mir_off.spl`, no block static): 35844 / 36297, 40453 / 40109,
      41078 / 39469. Means 39125 / 38625. `mir_hash=483848787` on all six.
  - The target (within noise) was not met by these steps: a block static was
    still a closure call over a copy of the declaring scope (a module-enum
    static loop 5.8 s against 8.4 s through a nested `fn` closure, both
    seeds). Fixed in the third review, below.
- P2, `use pkg.k.{kval}` (class `Opt`) plus `use pkg.b.{Opt}` (enum):
  `Opt.Bogus` now fails with "unknown variant or method 'Bogus' on enum Opt"
  (base: "method `Bogus` not found on type `Opt`"). Test
  `unknown_variant_of_imported_enum_beside_class_names_the_enum`
  (`interpreter_enum_static_flattened_lane.rs`), failing before the fix.
- P2, doc honesty: "no regression" is now qualified to p7; the
  "never enter functions" claim is corrected for macro-emitted enums.
  - Macro gap filed (not fixed): `mk!()` inside a function still publishes
    `Opt__make` to the module table (same as base). Bug shard
    `macro_emit_enum_in_function_clobbers_module_statics_2026-12-04`.
  - Improvement over base: a nested `fn` inside an `emit` block that calls the
    emitted enum's static gets `r=7 top=7000` (base: `top=7`, clobbered).
- P3, `enum My__E`: the dispatch carries the enum name and member separately;
  a mangled name tries every `__` split. Test
  `enum_name_containing_double_underscore`, failing before the fix.
- P3 tests: the namesake chain test also asserts the module `Opt` (top 9000);
  new tests for closure capture plus an escaped static, an escaped recursive
  static run in another scope with its own `Opt`, and mutual recursion across
  two functions' local enums (these three fail on the base seed).
- P3, an inner-block enum ended with its function instead of its block
  (112222). Fixed by `capture_block_enum_shadows`; test
  `inner_block_enum_ends_with_its_block`, failing before the fix.
- Guards added after the advisor review (pass on this head, not run on the
  pre-fix head): a block static that calls another scope's same-named static
  passed as a value and then its own sibling (511), and an inner-block enum
  inside an `it` body (121).
- JIT lane: block-local enums are ignored there (`b` probe: JIT 70707000,
  interpreter 112211, both seeds). Filed, not fixed:
  `jit_lane_ignores_block_local_enum_statics_2026-12-04`.
- Tests: `interpreter_enum_static_block_scope` 18/18,
  `interpreter_enum_static_flattened_lane` 20/20, 16 other related suites
  green, lib filter 58/58. `interpreter_flattened_module_globals` keeps its 4
  pre-existing failures.
- Seed: `C:/dev/keep/seeds/simple-local-20261204-enumblock4.exe`
  (bootstrap profile, built at `0a7e05cdc94`, sha256 prefix
  `682fe7ca31ec98f5`).

#### Third review fixes (2026-12-04, same branch)

The owner rule: a perf regression is fixed, not documented. Block statics now
run through the module-static path (final design in the Fix section above).

- Tests: `block_enum_static_cost_tests` (`node_exec.rs`):
  - `callee_frame_is_independent_of_group_and_scope_size`: the callee frame is
    one shared entry (`Arc::ptr_eq`) for 2 or 18 statics and a declaring
    scope with 0 or 50 other locals.
  - `recursing_declaration_does_not_grow_the_table`: 100 nested activations
    re-running one declaration leave one table entry of 4 statics.
  - All 18 block-scope tests and 20 flattened-lane tests pass unchanged
    (recursion, chains, mutual recursion, namesake top=9000, escaped static,
    closure capture, inner block 112211, `My__E`, `it` block).
- Perf, seed `enumblock5` (`2e9cce2d61d`, sha256 prefix `9c1714f837f74314`),
  `measure.ps1`, 3 interleaved runs, CPU ms, lazyjit / enumblock5:
  - group of 2: 6766 / 6500, 7438 / 6734, 6938 / 6406. Means 7047 / 6547
    (0.93x).
  - group of 18: 8562 / 6562, 9188 / 6734, 8281 / 6484. Means 8677 / 6593
    (0.76x; lazyjit pays for the clobbered module table it dispatches
    through).
  - p7: 39125 / 39594, 36266 / 37969, 34875 / 37047. Means 36755 / 38203
    (+3.9%, every pair slower). Cause: every module enum dispatch probed the
    hidden key with `env.get`, which walks every shared layer on a miss.
- Fix for the p7 cost (`94defad89f9`): each lookup is gated on
  `is_local(BLOCK_ENUMS)` first, as the `enumblock4` seed did (p7 equal
  there).
- Final seed `C:/dev/keep/seeds/simple-local-20261204-enumblock6.exe`
  (bootstrap profile, built at `4d4f303efb7`, sha256 prefix
  `f308a9db201874e5`). A first run on it was stopped by the host under memory
  pressure; the rerun (2 cargo jobs, 1 test thread, one seed at a time)
  completed. 3 interleaved runs, CPU ms, lazyjit / enumblock6:
  - group of 2: 6766 / 6312, 6984 / 6469, 7312 / 6734. Means 7021 / 6505
    (0.93x).
  - group of 18: 8547 / 6531, 8734 / 6500, 8984 / 6766. Means 8755 / 6599
    (0.75x).
  - p7: 37094 / 36125, 36344 / 38297, 37109 / 37578. Means 36849 / 37333
    (+1.3%, pair deltas -969, +1953, +469: mixed signs, within noise).
    `mir_hash=483848787` on all six.
  - On this seed: 17 suites plus the lib filter green,
    `interpreter_flattened_module_globals` keeps its 4 pre-existing
    failures, and every reviewer probe matches (interpreter mode).
- Interleaved suites and probes on `enumblock5`: 16 related suites plus lib
  filter green; `interpreter_flattened_module_globals` keeps its 4
  pre-existing failures; all reviewer probes match (interpreter mode).

#### Round-3 review fixes (2026-12-05, same branch)

- P1, a lambda with parameters dropped the block enum (`\x: x + Opt.c()` ran
  the module `Opt`: 9000; also `map`, `filter` and an inner-block lambda).
  Selective lambda capture (`interpreter/expr/control.rs`) copies only free
  variables, and the hidden table is not one. It now keeps `BLOCK_ENUMS`
  whenever the scope has it (one `is_local` per lambda creation).
  Test `lambda_with_parameter_keeps_block_enum` (111511; 1000809300 on the
  `enumblock6` seed).
- P2, a nested `fn` declared BEFORE the enum statement captured the scope
  without the table (9000; base 1). A block's enums are now bound when the
  block starts (`capture_block_enum_shadows`, the scope-shadow pre-scan), so
  every closure created in the block sees them. Consequence: a call to
  `Opt.m()` earlier in the same block than the `enum` statement also reaches
  the block enum, as for a hoisted declaration. Test
  `nested_fn_declared_before_the_enum_sees_it` (11; 90001 on `enumblock6`).
- P3, a static resolves OTHER block enums through its call site's table, not
  its declaration's (a static's own group is always its declaration's).
  Making it lexical needs a table that refers to itself; not done. Pinned by
  `static_resolves_other_block_enums_by_call_site` (1221; lexical would be
  1131).
- P3, `exec_block` and `exec_block_fn_with_target` skipped restoring block
  shadows when a statement failed. Both now capture, run, and restore on
  every exit (`exec_block_statements`, `exec_block_fn_statements`). Unit test
  `failing_block_restores_the_outer_table` (`node_exec.rs`) fails on the old
  `block_exec.rs` ("the inner enum outlived its failing block").
- rustfmt applied to the changed hunks; the new test file is fully formatted.
- Verified before the final rebase (code `687b569f567` minus the rebase onto
  newer `origin/release/1.0.0`): `interpreter_enum_static_block_scope`
  21/21, `interpreter_enum_static_flattened_lane` 20/20, lib
  `block_enum_static_cost` 3/3.
- Seed `C:/dev/keep/seeds/simple-local-20261204-enumblock7.exe` (bootstrap
  profile, built at `e7d67f26033`, sha256 prefix `17a45997f6a4ac63`). A first
  run was stopped by the host under memory pressure during the seed build;
  the rerun (2 cargo jobs, 1 test thread, one seed at a time, aborting if
  cargo fails) completed.
  - Suites: block scope 21/21, flattened lane 20/20, lib filter 60/60, 17
    of the 18 suites green. `interpreter_flattened_module_globals` keeps its
    4 pre-existing failures. `class_identity_kind_propagation` has 1 new
    failure, `array_element_struct_param_copy_not_freed` (MIR free count 1,
    want 0): it checks MIR free placement, this branch changes no MIR code,
    and it appeared with upstream `dc86104b29a` (MIR: free a fresh `[S]`
    local/discarded call result), brought in by the rebase.
  - Round-3 probes (interpreter mode): q1 `f0=1 f1=1 f2=1 apply=1 loop s=22
    ifblock h1=1 map=[2, 3] filter=[1]`; p1 `nestedfn=11 top=9000`; q5
    `1231` (call-site, as pinned). All round-2 probes unchanged.
  - Perf, 3 interleaved runs, CPU ms, lazyjit / enumblock7:
    - group of 2: 7078 / 7141, 7219 / 6672, 7172 / 7094. Means 7156 / 6969
      (0.97x).
    - group of 18: 9016 / 6750, 8984 / 6672, 9062 / 7062. Means 9021 / 6828
      (0.76x).
    - p7: 39281 / 39266, 42375 / 40359, 40438 / 40641. Means 40698 / 40089
      (-1.5%; pair deltas -15, -2016, +203: within noise).
      `mir_hash=483848787` on all six.

#### Round-4 review fixes (2026-12-05, same branch)

- `it` bodies: `exec_block_closure_into` had no pre-scan, so a nested `fn`
  declared before a block enum could not see it (the enumblock7 seed gives
  `captured=90001`). It now binds the block's enums before running the body,
  as `exec_block` does. Test `it_block_nested_fn_declared_before_the_enum_sees_it`
  (want 11).
- Bind once: `bind_block_enum_statics` returns early when the table already
  holds this declaration (same span), so the pre-scan and the statement no
  longer each clone the table. Unit test
  `rebinding_the_same_declaration_keeps_the_table` (`Arc::ptr_eq`).
- `capture_block_enum_shadows` skips enums that have no statics.
- The doc comment of `recursing_declaration_does_not_grow_the_table` is back
  on that test.
- Early `Opt.X` variant use before the declaration stays half-hoisted; filed
  as `block_enum_use_before_declaration_half_hoisted_2026-12-05` (P3, proposes
  making use-before-declaration an error) rather than hoisting variants.
- Seed `C:/dev/keep/seeds/simple-local-20261205-enumblock8.exe` (bootstrap
  profile, built at `8654b160c71`, sha256 prefix `59468157d1597bb1`). The first
  run was stopped by the host for low memory after the seed build; the rerun
  completed.
  - Suites: block scope 22/22, flattened lane 20/20, lib filter 61/61.
  - r4 probe `it_hoist`: `captured=11`.
  - Perf, 1 round, CPU ms, lazyjit / enumblock8: group of 2 10625 / 9000
    (0.85x); p7 60125 / 59391 (-1.2%; wall 81603 / 84088, host loaded).

#### Round-5 review fixes (2026-12-05, same branch)

- A value-position `match` arm ran its statements on a cloned env with no
  scope-shadow capture, so its block enum reached the enclosing scope through
  the dirty write-back (`interpreter/expr/control.rs`). The arm now captures
  and restores its block-scope shadows, as the statement form does. Probe on
  enumblock8: `arm=22` (want 21). Tests
  `match_arm_enum_does_not_replace_the_enclosing_same_named_enum`,
  `match_arm_enum_ends_with_the_arm`. The other expression-bodied blocks were
  checked: the if-expression `DoBlock` branch and `unsafe` blocks run through
  `exec_block_fn` (scoped), lambda bodies run in their own frame, and an `it`
  body's writes are dropped (`clear_dirty`) before the after-hook write-back.
- An inner block enum without statics now removes an outer same-named group
  from the table for the block, so its `Opt.make()` no longer runs the outer
  static (enumblock8 `hide=1`, now an unknown-method error). Tests
  `inner_enum_without_statics_hides_the_outer_statics`,
  `outer_enum_statics_come_back_after_an_inner_enum_without_statics`.
- `recursing_declaration_does_not_grow_the_table` alternates two declarations
  of `Opt`, so every activation rebuilds the table (asserted).
- `macro/expansion.rs` calls `is_enum_static`.
- Bug row `block_enum_use_before_declaration_half_hoisted_2026-12-05`: `file`
  now points at `block_exec.rs`, `reproducible_by` is NONE with the
  reproducer in its description; resealed.
- Seed `C:/dev/keep/seeds/simple-local-20261205-enumblock9.exe` (built at
  `b35d62fbe2a`, sha256 prefix `2e9f98e85738a55c`). Block scope 26/26,
  flattened lane 20/20, lib filter 62/62, `it_hoist` `captured=11`.
  Perf, 1 round, CPU ms, lazyjit / enumblock9: group of 2 11000 / 9891
  (0.90x); p7 56438 / 52109 (-7.7%, host load varied), `mir_hash=483848787`
  on both.
