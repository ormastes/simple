# Native: class instances inside a tuple or an array are compared by content, the interpreter compares by identity

**Status:** OPEN (P1)

class C: n: i64; c1 = C(n: 1); c2 = C(n: 1). Direct: (c1, 1) == (c2, 1) and [c1] == [c2] are true in native code and false on the self-hosted interpreter (identity). A bare c1 == c2 and a struct with a class field are by identity on both lanes; with different content (C(n: 2)) all are false. Generic spelling fn eq<T>(a: T, b: T) -> bool: a == b: since 165193794e5 eq((c1, 1), (c2, 1)) and eq([c1], [c2]) are true natively as the direct form is (they were false before, by address, and so was eq((c1, 1), (c1, 1))). Silent. Expected: one rule for a class instance wherever it stands; the interpreter's identity is the rule elsewhere.

## Evidence

2026-12-24: review 132 (review132.md), probes ~/.cache/c21f/values4-keep/rev132/a.spl cases 8 and 9, c.spl cases 2 and 9. Parent a785e6fc3a0 native: direct 1 1, generic 0 0. Tip 165193794e5 native: direct 1 1, generic 1 1. Interpreter on both: 1 0 for same / other instance. The coordinator landed 165193794e5 as it is: generic == agrees with direct ==, the fault is the direct comparison. Not run: Cranelift, self-hosted binary, optimised levels.

## Wider than the title (2026-12-24)

On release 1f67dfd6112 native code also gives true for a bare `c1 == c2` of two instances with equal content, false for
`c1 != c2`, true for `C? == C?` and for `[c1].contains(c2)`, and 0 for `[c1, c2].index_of(c2)`. The interpreter is by
identity in all ten cases of `~/.cache/c21f/values4-keep/clseq/a.spl`. Only a struct with a class field compares
that field by address. Related: todo 1221 (no struct-only marker in the C runtime).
