# Native code stops at a negative index that names an element

**Status:** OPEN (P1)

`xs[-1]` is the last element (`doc/07_guide/quick_reference/syntax_quick_reference.md`, "Negative Indexing").
Decision 36, corrected 2026-12-24: an index from `-len` to `-1` reads or stores element `len + i`, on every lane and
for every element type. Below `-len` and from `len` on is the run-time stop.

Native code stops at every negative index, except when it reads a `[u8]`.

## Measured, three elements, linux_aarch64

Native: the compiler source of 3491b636ae0 with the change of review 145, LLVM. Seed: sha256 9d3d41a3469e0258.
Self-hosted interpreter: rc.78. The index is a parameter; `-1` was also written as a constant, with the same result.

| what | index | native | seed interpreter | seed JIT | self-hosted interpreter |
|---|---|---|---|---|---|
| read `[i64]` `[bool]` `[text]` `[Rec]` `[u64]` `[u32]` `[7; 3]` slice | -1, -3 | **stop** | element | element | element |
| the same | -4 | stop | stop | stop | stop |
| read `[f64]` | -1, -3 | **stop** | element | element | element |
| read `[f64]` | -4 | stop | stop | **0.0** | stop |
| read `[u8]` | -1, -3 | element | element | element | element |
| read `[u8]` | -4 | **0** | stop | stop | stop |
| store, all of these types | -1, -3 | **stop** | stored | stored | stored |
| store, all of these types | -4 | stop | stop | stop | stop |
| `s[i]` on a text | -1, -3 | **stop** | char | char | char |
| `s[i]` on a text | -4 | stop | stop | stop | stop |

Bold is wrong. `[u8]` at -4 is `native_u8_array_oob_read_returns_zero_2026-12-23`. The 0.0 of the seed JIT is a defect of
the seed and is not part of this row's repair. Not measured: Cranelift, other hosts, compound assignment (`xs[-1] += 1`),
nested places (`m[-1][-1]`).

```simple
fn at(xs: [i64], i: i64) -> i64: xs[i]
fn main() -> i64:
    print "{at([1, 2, 3], -1)}"    # native: array index out of bounds; wanted: 3
    0
```

## Cause

`emit_bounds_check_for_index` (`src/compiler/50.mir/_MirLoweringExpr/expr_dispatch.spl`) gives the raw index to
`bounds_check`, and that stops below 0. The access after it uses the same raw index.

## Repair

A constant negative index becomes `len + i` at compile time, without cost in the loop. For a variable index the sum belongs
into the branch that leaves the fast path today, so a read in range gets no slower. The element access has to use the
corrected index. `remove(i)` and `insert(i, v)` keep their own rule: a negative index stops there
(`native_array_remove_out_of_range_gives_zero_2026-12-23`).
