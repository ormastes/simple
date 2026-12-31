# not b.last() on a [bool] is true in the interpreter and false natively

**Status:** verification_pending
**Severity:** P2
**Found:** 2026-12-24

With the last element false: `not b.last()` is true in the interpreter (it reads the element) and false natively (it asks for presence). `if b.last()` asks for presence in both lanes. A rule is needed: element or presence.

The same on base ef8753b3616 and on 0688554290c.

## Fix (2026-12-31)

The rule is presence. Native code, and `if`, `and`, `or` in the interpreter, already asked for
presence, so `not c` had to be the opposite of `if c`. The interpreter's `not` no longer opens the
accessor. To test the element, write `b.last() == false` or open it with `??`.

Still to do: the same fixture (`test/fixtures/repro/goal_p2/not_of_untested_accessor.spl`) on a
Stage 2 that has this change, once with `run` and once with `native-build`.
