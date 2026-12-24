# Native: storing a typed array in a `list` field loses memory twice

**Status:** open
**Severity:** P2, memory and time
**Found:** 2026-12-24, review 143 of 4ed7cd8437c, native LLVM

```
struct H:
    l: list
fn mk(n: i64) -> [i64]      # n fresh numbers
h.l = mk(1000)              # 20,000 times
```

| Version | Time | Peak memory | Lost per round |
|---|---|---|---|
| a36bddec0b3 | 0.59 s | 163 MB | about 8 KB |
| 4ed7cd8437c | 1.69 s | 321 MB | about 16 KB |

1. The replaced list is not released. That was so before.
2. Since 4ed7cd8437c a typed array is copied to tagged words when it becomes a `list` field
   (`list_of_typed_array_v1`, `src/compiler/50.mir/mir_lowering_stmts.spl`). When the source is a
   fresh result, nothing else holds it, and it is not released either.

## Repaired: the source of the copy

When the source is a call of a function that is proven to return a fresh array
(`rsf_prim_array_call_link_v1`), its handle becomes the list; packed storage is freed after the
copy. The proof exists only with the release pass on, as in a native build; the numbers above were
measured with it off. With it on, peak memory of the loop, repaired and at a36bddec0b3:

| Source | Repaired | a36bddec0b3 |
|---|---|---|
| `[i64]`, `[text]`, `[u64]` | 159 to 163 MB | 163 MB |
| `[f64]` | 472 MB | 163 MB |
| `[u8]` | 159 MB | 23 MB |

## Still open

The replaced list. A field declared `[i64]` loses it as well (163 MB in the same loop), so this
belongs to every store into an array field. The `[f64]` and `[u8]` lines are bigger because the
replaced list holds tagged words. A release needs proof that no `val`, parameter or struct copy
still holds the replaced array.
