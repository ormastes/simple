# Native: a store into an array field never releases the replaced array

**Status:** fixed
**Severity:** P1, memory grows without bound
**Found:** 2026-12-24 while repairing `native_list_field_store_leaks_copy_and_replaced_list_2026-12-24`

```
struct H:
    l: [i64]
fn mk(n: i64) -> [i64]      # n fresh numbers
for k in 0..20000: h.l = mk(1000)
```

Peak memory with the release pass on (`free_returned_structs`, as in a native build), at a36bddec0b3:
163 MB for `[i64]`, `[u64]`, `[f64]` and `[text]`, 23 MB for `[u8]`, about one array per round.
A field declared `list` loses the replaced list too, with 8-byte words also for `[u8]`.

The replaced array may be released only when nothing else can reach it. A proof must exclude:

- a `val` alias (`val s = h.l`)
- a parameter that received it
- a struct copy (`val h2 = h`)
- a captured variable
- a loop that still iterates it (`for x in h.l: h.l = mk(3)`)
- the same array stored back (`h.l = h.l`)

The proofs are shared with the lent-array branch (a97c54e6908); the repair goes on top of it.
