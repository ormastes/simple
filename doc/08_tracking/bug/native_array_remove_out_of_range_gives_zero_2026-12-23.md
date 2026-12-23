# Native: `remove` with an index out of range gives 0 instead of an error

**Status:** OPEN (P1)
**Date:** 2026-12-23

| `val x: i64 = a.remove(9)` on a short array | Result |
| --- | --- |
| interpreter | nil; the next use fails with `invalid operands for +` |
| native before `native_array_remove_returns_tagged_word_2026-12-23` | 3, the nil word |
| native after it | 0 |

An index of -1 gives the same. For text, `len()` of the result is -1. The array does not change. `xs[i]` with the same index is a
run-time error on every lane; `remove` should be one too.
