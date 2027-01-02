# The list of a record is freed before the last read of it

Status: closed (2027-01-02)

- Severity: P0 (use after free with a changed value, or an abort with exit 97)
- On release before this repair (718f95ef45c); found by the review of the repair for
  `struct_clone_helper_list_field_never_freed_2027-01-02`, which reached more programs with it.

## What happens

```
for j in 0..n:
    var nx = mk(j)
    if c: nx = mk(j + 1)
    t = t + nx.items.len()
```

The native program adds 0 each round; the interpreter adds 3. With `t = t + nx.items[2]` it aborts with
"rejected invalid array handle". The same happens when the record is overwritten between the read of the list and
its use: inside an index (`nx.items[match j: case 3: nx = mk(40); 2 ...]`), inside an argument
(`lsum(nx.items, match ...)`), and in straight-line code without a loop. `MALLOC_CHECK_=3` exits 0 on the first
form, because the runtime refuses the freed handle: only the value shows it.

## Cause

`mir_m6_drop_insertion_v1` frees the scalar lists of an overwritten record together with the record. It placed that
free after the last use of the record local. A `GetField` was the last use it saw; the uses of the list handle
which the `GetField` gave were checked for escape (`m6_record_array_field_private`) but not for order. The free
at an overwrite did not look at handles at all.

## Repair

Each use of a list handle read out of the record, also through copies and casts, is now a use of the record
(`m6_record_list_reads_v1`):

- the final drop goes after the last of them, in every block;
- when a path leads from an overwrite to such a use without reading the field again, the lists of that record
  are kept (the record block itself is still freed);
- the same holds for a record that was moved into the variable and is still read through its old name.

The other drop sites of the pass (single records, joins, options, results, tuples, lists, dicts) either free no list
of the record or already count the uses of what is read out of it. The refill paths
(`struct_refill_v2.spl`) gave the values of the interpreter in the same shapes.
