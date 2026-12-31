# Tuples with an optional member: keys that miss, and wrong forms in `any` and `<`

Status: open 2026-12-31, P1: a dictionary misses a key that is in it, without an error.

Measured natively on Windows x86_64 with the compiler sources run by the seed, on release
d5b061d1c2e and on 8a918699bb9 (#22609). Both give the same wrong results, so #22609 neither
makes nor repairs them. "Interpreter" is the seed interpreter. The cause was not looked for.

| # | Program | Native | Interpreter |
|---|---|---|---|
| 1 | a sum as key member | `false 0 2 1` | `true 1 1 5` |
| 2 | stored with a pushed tuple, read with a declared one | `7 0 1` | `7 7 1` |
| 3 | stored with a declared tuple, read with a pushed one | `7 0 1` | `7 7 1` |
| 4 | an empty `i64?` as key of `Dict<any, text>` | panic: dictionary key is absent | `n n t 2` |
| 5 | the tuple in an `[any]` list, printed | `[357937206142, 5]` | `[(3, a), 5]` |
| 6 | `<` on two tuples | `false true` | stops with exit 1 |

## Programs

1. A sum as key member. The second store makes a second entry.

       fn main():
           var d: Dict<(i64?, text), i64> = {}
           d[(3, "a")] = 1
           val n = 2
           print("{d.contains_key((n + 1, "a"))}")
           print("{d[(n + 1, "a")]}")
           d[(n + 1, "a")] = 5
           print("{d.len()} {d[(3, "a")]}")

   A literal, a list element, a field, a dictionary value, `len()`, a variable, a call, a
   tuple member and a loop variable in place of `n + 1` are right.

2. and 3. A pushed and a declared tuple. For 3, store with `d[k]` and read `d[k]`, `d[ys[0]]`.

       fn main():
           var ys: [(i64?, text)] = []
           ys.push((4, "p"))
           val k: (i64?, text) = (4, "p")
           var d: Dict<(i64?, text), i64> = {}
           d[ys[0]] = 7
           print("{d[ys[0]]} {d[k]} {d.len()}")

   `ys[0] == k` is right on both commits.

4. An empty option as key. Which of the reads stops was not looked at. With an `i64?` that
   holds 3, stored or read, the same dictionary is right.

       fn main():
           var d: Dict<any, text> = {}
           val o: i64? = nil
           d[o] = "n"
           d[3] = "t"
           print("{d[o]} {d[nil]} {d[3]} {d.len()}")

5. A tuple in a list of `any`. The number changes from run to run. `val a: any = t` prints
   `(3, a)`, which is right. #22604 stores every tuple in a place declared `any` as a runtime
   tuple (its record `any_tuple_readers_use_native_layout_2026-12-30`), list elements
   included, so it may repair this one. This program was not run there.

       fn main():
           val t: (i64?, text) = (3, "a")
           val xs: [any] = [t, 5]
           print("{xs}")

6. `<` on tuples. No lane orders them: the interpreter refuses, native code answers wrongly.
   Refusing it natively as well would be enough.

       fn main():
           val a: (i64?, text) = (3, "a")
           val b: (i64?, text) = (4, "a")
           print("{a < b} {b < a}")

## Searches in a list: wrong on release, right with #22609

`val xs: [(i64?, text)] = [(4, "a"), (None, "b")]`, then `contains` with a declared `(4, "a")`
and `(4, "b")`: release gives `false false`, the interpreter and 8a918699bb9 `true false`.
With a pushed `(4, "p")` and a declared one, release gives -1 for `index_of`, and false for
`contains` and for `ys == [k]`; 8a918699bb9 gives 0, true and true. Lists of tuples without an
optional member, of lists and of records are right on release (9 programs).
