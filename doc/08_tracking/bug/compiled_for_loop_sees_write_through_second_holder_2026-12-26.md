# Seed: a for loop sees a write that goes through another holder

**Status:** OPEN (P1)
**Date:** 2026-12-26

```simple
fn loop_write(h: H, other: H) -> i64:     # called as loop_write(h, h)
    var n = 0
    for q in h.ps:
        other.ps[0].x = 7
        n = n * 10 + q.x
    n
```

| form | interpreter | JIT | native |
|---|---|---|---|
| write to the element through `other` | 1 | 7 | 7 |
| write inside a method of a third object that holds `h`, two turns | 11 | 51 | 51 |
| `for x in h.xs` over numbers, `other.xs[1] = 9` | 12 | 19 | 19 |

The loop leaves out the copy when no statement in its body names `h`. A second name of the same instance is not seen. The same gap for
`val q = h.p` is being repaired by a rule on types: a write counts when it goes through something that can be shared and reaches a struct
of the kind that was read. The loop needs the same question.
