# Native: a `list` that is read without a type gives wrong values

**Status:** in work (P1, silent wrong value)
**Date:** 2026-12-31

Found in the reviews of PR 22463. Measured on release `7b3dc05db2b`, linux aarch64, LLVM and the C runtime of the tree.
A plain function does the same as a method of a class. A trait method with a bare `list` is refused there, so only PR 22463 would let it reach a trait object.

## 1. A list out of a `list` is shared

`s = [[1, 2]]`, each form writes 50 and then reads `s[0][0]`. With `[[i64]]` in place of `list` all of them but `.get` leave 1.

| Form | release |
| --- | --- |
| `var r = v[0]`, `var r = v.get(0)`, `for x in v: var r = x` | 50 |
| `var w = v` and `w[0][0] = 50` | 50 |
| `b.push(v[0])`, `r = v[0]`, `fn head(v: list) -> Any: v[0]` | 50 |
| `var r: [i64] = v[0]` | 1 (right) |

Cause: the copy of a value is chosen by its static type, and an element of a `list` is `Any`.

## 2. A `list` in an `[i64]` place is not checked

`["hi"]` as the argument or the result `[i64]` printed `187651088243457`, `[1.5]` printed `281473781334081`, and the sum of a `[u8]` `[1, 2]` that went through a `list` was 1.

Cause: only the read of one element of a `list` is checked. Behind an `[i64]` place the readers take every word as an integer.

