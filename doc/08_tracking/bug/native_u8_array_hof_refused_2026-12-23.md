# Native: `zip`, `find`, `reduce`, `enumerate` and `sum` are refused on `[u8]`

**Status:** OPEN (P3)
**Date:** 2026-12-23

An rc.78 `native-build` of a program that calls one of them on a `[u8]` stops with a message:

| Call | Message |
| --- | --- |
| `find`, `reduce`, `enumerate` | `unsupported in stage2: array.find() over a packed [u8]/[u64] array` |
| `zip`, `sum` | `unresolved method call: zip` |

Nothing is silently wrong. The seed interpreter gives the values. Outside this row: `xs.iter()` exists on no lane, and
`val [a, b, c] = xs` is not in the grammar.
