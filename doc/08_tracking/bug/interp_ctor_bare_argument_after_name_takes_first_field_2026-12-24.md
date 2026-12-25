# Interpreter: a bare constructor argument after a named one takes the first declared field, not the next field no name claims

**Status:** CLOSED (P2; 2026-12-25 — fixed in `try_construct_struct` at `src/compiler/70.backend/backend/interpreter_places.spl`, verified by `ctor_named_then_bare_repro_spec.spl` and `ctor_named_then_bare_prevention_spec.spl`)

The rule of the seed and of native code (constructor_argument_fields_v1, lower_struct_construct): a name wins, an unnamed argument takes the next declared field that no name claims. The self-hosted interpreter gives the unnamed argument the first declared field instead. `S(b: 1, v)` with fields `b, v` then has no `v`: reading `s.v` stops with "no such field: v" (and `s.b * 100` with "invalid operands for *" when v is an optional, because b now holds it). `A(b: 1, v)` with fields `a, b` is right only because the free field is the first. The same for `D(c: 4, b: 2, v)`, a generic struct, a class without init, a constructor inside a list and a nested one. Native and seed give 105 140 107 140. Same on d1d2a9ff9c0 and 60c2aa68b67 (review 191). The file named is a guess at the place.

## Program

```
fn opt(i: i64) -> i64?:
    if i % 2 == 1: return None
    Some(i + 5)
struct S:
    b: i64
    v: i64?
pub fn answer(k: i64) -> i64:
    val v = opt(k)
    val s = S(b: 1, v)
    (s.v ?? 40) + s.b * 100
```

## Evidence

irprobe.sh, n = 4, tip 60c2aa68b67 and base d1d2a9ff9c0: ~/.cache/c21f/values4-keep/rev191/out-p-tip.txt, out-p-base.txt (named_then_bare, three_named_then_bare, generic_bare, class_plain_bare, ctor_in_list, nested_ctor, tested_after_ctor) and out-p2-*.txt (named_then_bare_opt_last wrong, named_then_bare_opt_first right).
