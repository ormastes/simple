# Constructor: an optional given to a plain field compiles; natively it stops at run time with ".unwrap() called on None"

**Status:** CLOSED (P2, fixed 2026-12-26 by rel100-lane-c24; verified by `test/01_unit/compiler/mir/ctor_optional_argument_into_plain_field_spec.spl`)

`S(..base, v)` with `v: i64?`: by the argument rule the bare `v` takes the next free field, here the plain `b: i64`. Neither lane reports that an `i64?` is given to an `i64` field. Natively answer(0) gives 509 (b took the 5 that v held) and answer(1), where v is absent, stops with "simple runtime: .unwrap() called on None". The interpreter stops with "invalid operands for *" when `s.b` is used. The seed computes with the raw word of the optional (440898615657709 for k = 0). Wanted: a type error at the construction, as for a call argument (compare call_arg_optional_into_non_optional_spec). The same holds for a positional constructor argument in general, the spread only makes it easy to write by mistake. Same on d1d2a9ff9c0 and 60c2aa68b67. The file named is a guess at the place.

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
    val base = S(b: 3, v: Some(9))
    val s = S(..base, v)
    (s.v ?? 40) + s.b * 100
```

## Evidence

irprobe.sh, n = 4, tip and base of review 191: ~/.cache/c21f/values4-keep/rev191/p/spread_then_bare.spl, rows in out-p-tip.txt and out-p-base.txt: interpreter "error: invalid operands for *", native "509 [exit -1] simple runtime: .unwrap() called on None".

Seed, same program with a main: 440898615657709 309 440898616307309 309.
