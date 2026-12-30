# Native: a declared `list` with `u64` numbers gives addresses

**Status:** FIXED (2026-12-27)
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

## Repaired: the declared list

#20364 made one line worse: `g = ["q"]`, `g = [1u64, 2u64]`, `g.push("x")` gave `x` for `g[2]`
before it and an address after it; `g[0]` was wrong before and right after.

A `u64` literal in a declared `list` is now read as a list of any kind from the start, a
float literal is as soon as another kind is stored, and a typed array that becomes a `list`
variable or field is copied to tagged words. Spec: `test/01_unit/compiler/mir/list_declared_native_spec.spl`,
fixture `test/fixtures/compiler/array_element_reads/list_declared_u64.spl`.

## Still open

- The third line of the table prints `-1`, no longer `<value:0x...>`: a tagged integer does not say
  that it was unsigned, so a value above the largest `i64` prints as a signed number.
- `(g + xs).len()` with a packed `xs: [u64]`, see above.
- `T(d: a)` for a field declared `[u64]` shares the storage of the variable `a: [u64]`: a push
  to the field also changes `a.len()`.
