# Seed: the copy of a struct bound to a changed variable is never freed

**Status:** OPEN (P2)
**Date:** 2026-12-26

```simple
fn plain(h: H) -> i64:
    var q = h.p
    q.x = 7
    q.x
```

The copy is right: `h.p` must not change. But nothing frees it at the end of `plain`. In a native program built by the seed, 100,000
calls leave 100,010 blocks on the heap (blocks counted by a preloaded allocator). With `return q.x` it is the same.

Next: free the copy at the end when `q` was only read or written field by field and never handed out. In doubt it stays.
