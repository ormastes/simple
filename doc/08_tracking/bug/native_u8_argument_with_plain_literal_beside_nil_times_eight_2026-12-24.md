# Native: pick(b: 9, a: v, n: "a") with v: u8 beside nil gives 24 for 3

**Status:** open
**Severity:** P2
**Found:** 2026-12-24

A generic call with one `T` from a `u8` and one from a literal without a suffix, as an arm beside nil: 24 for 3. With `9u8` it is right.

Measured in the review of the optional joins on b39058ff6cf; wrong on release too.
