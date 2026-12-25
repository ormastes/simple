# Native: an arm whose type HIR does not know, beside nil, reads 3 as nil

**Status:** open
**Severity:** P1
**Found:** 2026-12-24

`val r = if c: v else: nil` is typed as an option only when HIR knows the type of `v`. A loop variable, `xs[0]`, `d["a"]`, `xs.len()`, `o!`, `o ?? 0`, a part of a tuple and a shift stay unknown, and a present 3 reads as nil.

Measured in the review of the optional joins on b39058ff6cf; the same on release 21f717c4bd5.
