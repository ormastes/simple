# Native: m = if c: a.? else: false with m: bool reads an absent a as true

**Status:** open
**Severity:** P1
**Found:** 2026-12-24

The assignment form of the join to a bool variable, and the join used directly as a condition with `and`, read an absent option as true. The declared form `val m: bool = ..` is right.

Measured in the review of the optional joins on b39058ff6cf against 7183100e1a6. Recheck on the merged branch before work starts.
