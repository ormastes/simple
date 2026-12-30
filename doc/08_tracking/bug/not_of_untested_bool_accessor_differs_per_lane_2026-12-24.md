# not b.last() on a [bool] is true in the interpreter and false natively

**Status:** open
**Severity:** P2
**Found:** 2026-12-24

With the last element false: `not b.last()` is true in the interpreter (it reads the element) and false natively (it asks for presence). `if b.last()` asks for presence in both lanes. A rule is needed: element or presence.

The same on base ef8753b3616 and on 0688554290c.
