# Interpreter: `(xs.get(1) as i64)` stops, though the element is present

**Status:** open
**Severity:** P2, a valid program is refused
**Found:** 2026-12-24 in review 146, self-hosted (HIR) interpreter

```simple
fn main():
    val xs: [i64] = [5, 7]
    val d: Dict<text, i64> = {"a": 3}
    print "{(xs.get(1) as i64)}"      # expected 7
    print "{(d.get("a") as f64)}"     # expected 3.0
```

The first cast stops with "cannot cast option to an integer", the second with
"cannot cast option to a float". `last`, `first` and `pop` give the element in the
interpreter. Native code converts the element for all of them since the repair of
`native_cast_of_optional_read_gives_discriminant_2026-12-24`, which follows decision
21, rule 2: the operand of a cast is a checked place. One result on every lane means
that the interpreter has to open the option here, and to stop only when it is absent.

Seen in the same review, also interpreter only:

- `x as bool` keeps the number: 0, 3 and 7 print as `0 7 3`, native gives a bool.
  A function declared `-> bool` that returns such a value stops with "its result is
  of another kind".
- The cast of an absent `pop` to `bool` prints `nil`; native stops.
- The largest `u64` cast to `f64` gives -1.0.
