# Native: a declared `list` with `u64` numbers gives addresses

**Status:** open
**Severity:** P1, silent wrong value
**Found:** 2026-12-24 on release 8b0380f9ed8 (after #20364), native LLVM

| Program | Prints | Expected |
|---|---|---|
| `var g: list = [1u64, 2u64]`, `g.push("x")`, then `"{g[0]} {g[2]}"` | `1 24275548820834` | `1 x` |
| `var g: list = []`, `g = [7u64]`, `g.push("x")`, then `"{g[0]} {g[1]}"` | `7 25561494065264` | `7 x` |
| `var g: list = [18446744073709551615u64, 3u64]`, then `"{g[0]}"` after `g[1] = 6` | `<value:0xffffffffffffffff>` | `18446744073709551615` |

The same programs with `[1, 2]` and `[7]` are right. The element type `u64` of the
literal stays with the list after an element of another kind is stored.

`(g + xs).len()` with a packed `xs: [u64]` gives 0: the C `rt_array_concat` refuses a
tagged list beside a packed one. The runtime change of lane L16 covers that part.
