# The list of a record copied through a struct clone helper is never freed

Status: closed (2027-01-02)

- Severity: P2 (memory grows with the square of the rounds; no wrong value)
- Since a0dd79e0528 (#22534): its parent needs 1,640 kB for the program below, that commit 355,456 kB,
  release 036137dda50 351,232 kB.

## What happens

```
var acc = Acc(items: [], n: 0)
while j < 8000:
    var nx = acc
    nx.items.push(j)
    acc = nx
    j = j + 1
```

a0dd79e0528 moved the copy out of the function into `__simple_m6_clone_*`. The drop insertion
(`mir_m6_drop_insertion_v1`) frees the scalar lists of an overwritten record only when each value it held came
from a literal with fresh lists or from a function named in `m6_fresh_struct_prim_fields`. No clone helper was
named there, so the record block was freed and its list was not.

## Repair

- The helper that copies containers (`_c1`) is named in `m6_fresh_struct_prim_fields` when it is made. The `_c0`
  helper shares its lists and is not named.
- The helper hands back its argument for an absent value or a boxed option. The free of a record with its lists
  (`m6_append_record_with_array_fields_free`) now skips that word, as `m6_append_guarded_rt_free` did already.
  Without this part the lent-source program with a list field crashes.

## Not repaired: older than a0dd79e0528

Its parent keeps these too (4,000 rounds): a record inside a record (410 MB), a `[text]` field (215 MB), a field that
is a list of records (3.6 GB), a record with two lists and a text (280 MB), a loop with `continue` (61 MB) and nested
loops (90 MB).
