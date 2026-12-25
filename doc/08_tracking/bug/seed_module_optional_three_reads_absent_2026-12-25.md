# Seed: a module `val K: i64? = 3` reads as absent

**Status:** open
**Severity:** P2
**Found:** 2026-12-25

`(K ?? 0) + 1` gives 1 in the seed interpreter, 4 in the other lanes. 3 is also the word of nil.

```simple
val K: i64? = 3
print "{(K ?? 0) + 1}"
```

```text
seed: 1
HIR interpreter, native: 4
```

Measured 2026-12-25 with a seed of 2026-12-24.
