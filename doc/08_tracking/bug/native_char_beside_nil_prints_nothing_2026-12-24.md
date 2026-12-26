# Native: a char arm beside nil prints nothing

**Status:** open
**Severity:** P2
**Found:** 2026-12-24

`val r = if c: ch else: nil` with a char: `"{r}"` is empty for a present value. Release printed a number.

Measured in the review of the optional joins on b39058ff6cf. Not traced.
