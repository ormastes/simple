# Seed interpreter shares arrays stored into containers

**Filed:** 2026-12-13 (lane sub4-s2-rss, Fable review)
**Status:** open
**Area:** Rust seed interpreter (`src/compiler_rust/compiler/src/interpreter`)

Storing an array into any of the following keeps one shared array object in the
seed:
- a struct field
- an array element
- a dict value
- `Some(..)`
- a rebinding assignment (`last = a`)
- an element store (`w[j] = r`)

Later writes through the original binding then appear in the stored copy.
Stage 2 keeps value semantics in all of these cases. Probes are `p1.spl`,
`p2.spl` and `p3.spl` from the Fable review scratch.

| probe | seed | Stage 2 |
|---|---|---|
| `c3` struct field `p` | `[77, 20, 30]` | `[10, 2, 3]` |
| `c5` `acc.push(row)` in a loop | `[[100,4],[100,4],[100,4]]` | `[[0,0],[1,2],[2,4]]` |
| `d4` `Some(a)` | `[10, 80, 3]` | `[10, 2, 3]` |
| `d6` `snaps.push(a)` | every snap `[0, 102, 103]` | per-step snapshots |
| `d7` dict value | `[10, 20, 30]` | `[10, 2, 3]` |
| `e4` `last = a` | `[20, 4, 6]` | `[20, 4, 3]` |
| `e4` `w[j] = r; r[1] = 99` | `[[5,99],[6,99]]` | `[[5,0],[6,0]]` |
| `c9` `g[bump()] = 1`, where `bump` rebinds `g` | `[7, 7, 7]` | new `[1, 7, 7]`, old `[1, 6, 9]` |

The `c9` row comes from the seed writing into the array `g` held before the
rebind. `interpreter_array_index_store_alias_direct_spec` pins only the part
that every engine agrees on: the rebind survives.
