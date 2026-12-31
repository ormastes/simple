# Native: a `list` that is read without a type gives wrong values

**Status:** OPEN (P1; the two silent wrong values below are repaired, the open forms at the end are not)
**Date:** 2026-12-31

Found in the reviews of PR 22463. Measured on release `7b3dc05db2b`, linux aarch64, LLVM and the C runtime of the tree.
A plain function does the same as a method of a class.

## 1. A list out of a `list` is shared (repaired)

`s = [[1, 2]]`; each form writes 50 into its own variable, then `s[0][0]` is read. 1 is right.

| Form, `v: list` | release | repaired |
| --- | --- | --- |
| `var r = v[0]`, `var r = v.get(0)`, `for x in v: var r = x` | 50 | 1 |
| `var w = v` and `w[0][0] = 50` | 50 | 1 |
| `b.push(v[0])`, `r = v[0]`, the result of `fn head(v: list) -> Any: v[0]` | 50 | 1 |
| `var r: [i64] = v[0]` | 1 | 1 |

Cause: the copy of a value is chosen by its static type, and an element of a `list` is `Any`.
Repair: `own_list_behind_any_v1` asks at run time (`rt_value_is_array`) and copies, two levels deep as for a typed list.

## 2. A `list` in an `[i64]` place is not checked (repaired)

| Elements | release | repaired |
| --- | --- | --- |
| `["hi"]` | 187651088243457 | stops: "list element is not an integer" |
| `[1.5]` | 281473781334081 | stops, same message |
| `[1, 2]`, then `["hi"]` in one branch or a later round of a loop | an address | stops, "list element is not an integer" |
| a `[u8]` or `[u64]` `[1, 2]` through a `list`, summed | 1 | stops: "a list with the storage of another number type" |

Cause: only the read of one element of a `list` was checked. Behind an `[i64]` place every word is taken as an integer.
Repair: `check_list_at_integer_list_v1` at arguments, results, bindings, assignments, fields and trait arguments.
It runs only where `[i64]` was declared. A `list` that starts as `[1, 2]` is recorded as `[i64]` inside the compiler and may take texts later.
For the same reason a variable that was declared `list` counts by its declaration, not by the kind recorded last.

## Cost

- Copies: 500,000 calls that copy a list of 100 elements end at 421 MB, the same as the typed form `v: [[i64]]` has on release. Before, nothing was copied (10 MB).
- Check: one pass for each entry, about 18 ns for an element (20,000 calls with 1,000 elements: 0.37 s).

Spec: `test/01_unit/compiler/mir/list_behind_any_own_copy_native_spec.spl`.

## Open

- A dict out of a `list` is not copied (read in the source, not run).
- An element store is not checked: `rows.push(v)` or `rows[0] = v` with `rows: [[i64]]` and a `list` of texts.
- Places of other types, such as `[text]` and `[f64]`, are not checked.
- The copies are never freed, as for the typed form (see Cost).
- `var r = v.get(0) ?? []` shares the list with a typed `v: [[i64]]` too (50 on release). Not a fault of `list`.
- Freestanding targets keep the old behaviour: their runtime has no `rt_value_is_array`.
- Not run: a Stage 2 build with the repaired compiler, riscv64, Cranelift.
