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

Repair: retag a fresh source in place, or free it after the copy, and release the replaced list.
Done when the loop is neither slower nor bigger than at a36bddec0b3.
