# Native: a dictionary returned by a call is never freed

- Status: open. Severity: P1. Date: 2026-12-31.
- Tested: linux x86_64, LLVM, core C runtime. Compilers: rc.89, rc.87 and `e44cbc7d45a`, which is
  not on release/1.0.0: it is `work/r5-any-tuple-20261231` (#22541), release `f06bdf33068` plus three
  commits that had not landed, one of them a MIR fix (7919a818129). Release `3bc027ac5fe` was measured
  afterwards: rows 1 to 6 differ from e44cbc7d45a by at most 0.25 MiB, and the value test prints the same.
  Rows 7 to 9 were not repeated. The LLVM text below is from release `59d13baf795`.

`val u = f(..)`, `u = f(..)` and `d = f(d, x)` keep every dictionary that `f` returned until the
program ends. A helper that takes a table and gives it back costs one whole table per call, so a loop
grows with the square of its length. In the compiler two release passes did this once per operand and
took 9 GB for `lib.common.crypto.sha512`; df505748410 repaired those two. Related, closed:
`native_local_dict_never_freed_2026-12-24` (a dictionary made and dropped in one function).

## Measured

Peak resident MiB of a program at 1000 / 2000 / 4000 rounds; an empty program has 11.

| program | e44cbc7d45a (#22541, not release) | rc.89 | rc.87 |
|---|---|---|---|
| `d = step(d, i)`, one entry more per round | 42 / 165 / 654 | not run | 11 |
| `d = same(d)`, table as long as the loop | 80 / 314 / 1252 | not run | 11 |
| `d = same(d)`, 2000 entries | 158 / 314 / 627 | 11 | 11 |
| `val u = step(t, i)`, 2000 entries | 158 / 314 / 627 | 11 | 11 |
| `u = step(t, i)`, 2000 entries | 158 / 314 / 627 | 11 | 11 |
| `u = make(i)`, 500 new entries | 41 / 80 / 158 | 41 / 80 / 158 | 41 / 80 / 158 |
| `var out = d` inside the called function, not returned | 11 | 11 | 11 |
| `var u = t` in a loop | 11 | 11 | 11 |
| the same change through `mut d` or a `me` method | 11 | not run | 11 |

The program of the first row, for 1000 rounds:

```simple
fn step(d: Dict<i64, i64>, k: i64) -> Dict<i64, i64>:
    var out = d
    out[k] = k
    out

fn main():
    var t: Dict<i64, i64> = {}
    for i in 0..1000: t = step(t, i)
    print("{t.len()}")
```

Built with `simple compile <file> --format=native` and `SIMPLE_NATIVE_RUNTIME_BUNDLE=core-c-bootstrap`; the
peak is the largest resident set of the finished program (`getrusage`). `same` returns `d` unchanged.

rc.87 and rc.89 are flat in rows 1 to 5 because they did not copy: a dictionary that was returned or
bound to a second name was the same dictionary. The value test prints `1 2 2` with e44cbc7d45a (#22541) and a wrong
`3 3 3` with both release candidates. The copies came with a881deea658 (29 December) and 8ae9b8bb23e
(30 December) and are right. What is missing is the owner of the result, and row 6 shows
that it was missing before them.

## Where it is lost

At the assignment in the caller. LLVM text of the loop body, release/1.0.0 `59d13baf795`:

```
d = step(d, i)   %l8 = call ptr @step(..)                                     store ptr %l39, ptr %l27
a = step(a, i)   %l7 = call ptr @step(..)   call void @rt_array_free(%l38)    store ptr %l39, ptr %l26
```

The list frees its old buffer before the store; the dictionary's old handle is overwritten. Nothing is lost
when the parameter is passed. The copy is made inside `step`: at `var out = d`, or at `return d`
(`m6_materialize_returned_array_v1`). There is one copy per call and the caller owns it.

Why no existing release covers it (from the source):

- `maybe_free_overwritten_array_v1` handles lists of numbers and value structs only.
- `compute_fresh_array_returns_v1` lists functions that return a new list. Dictionaries have no such list,
  so `val u = f(..)` has no owner either.
- `mir_m6_drop_insertion_v1` drops a dictionary only when it was made in the same function and its local has
  one definition.

Lists are not complete either: `a = same(a)` takes 11 / 32 / 124 when `same` also has a `return []`. An
empty list as a result makes the function "not fresh", and the old buffer is kept.

## Until it is repaired

Change a table in a loop through a `mut` parameter or a method of its owner, or collect rows in lists
and build the table once.

`_mir_clo_inc` in `50.mir/_MirLowering/function_lowering.spl` still has this shape, once per operand. It
only runs for a function that makes a closure.
