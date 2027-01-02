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

A return needs no second copy when the variable owns its list. That holds only when the variable gets no other list
anywhere in the body: `var r = v[0]`, then `r = t.get(0) ?? []`, then `r` gave the list of `t` to the caller
(found in the review of PR 22694; a loop can also run a later assignment before an earlier return).

A function that returns a number, assigns only numbers and does nothing but read (`len`, an index, arithmetic, loops,
conditions) makes no copy. Any call, literal of a list, or store in the function brings the copy back.

A `val` is copied too when its place can change later: after `val v = self.rows[0]` or `val v = xs[0]`,
a store `self.rows[0][0] = 50` or `xs[0][0] = 50` changed `v` (50 instead of 3). It still shares the list when nothing changes it:
1,000,000 reads in a loop take 151 MB and 0.47 s, as before.
Spec: `test/01_unit/compiler/mir/list_read_into_val_native_spec.spl`.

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

The place decides, not the use. `count(xs: [i64])` with `[1, 2, "x"]` gave 3 on release and stops now, as a text does
that enters a float place and is not used there. A `[u8]` in an `[i64]` place stops too: release read
`[9, 200, 3]` as `9 25 0`; only its length, and by luck some elements, were right.
A variable that was declared `list` counts by its declaration, not by the kind recorded last.

## 3. A `list` in a place `[T]` of another type (a warning, or an error)

`[1, 2]` through a `list` in a place `[f64]` prints numbers near 0, and in a place `[text]` nothing.
A list with elements of the right kind is read right there, and library code does that. So:

- The code shows another kind (a literal or pushes in the same function): `E-LIST-TO-TYPED-LIST`, an error, also for `[i64]`.
- Nothing shows the kind: `W-LIST-TO-TYPED-LIST` names the type to declare. Not for plain `[i64]` (`[i64]?` still warns), where each element is checked at run time.
  `SIMPLE_MIR_VERIFY_LEVELS=W-LIST-TO-TYPED-LIST=error` makes it an error; it is to become one everywhere.

Slots: argument, declared variable, field in a constructor, result, `return`, assignment to a declared variable,
the payload of a `match`, and a trait method. `web_framework/auth_middleware.spl` and `web_framework/rbac.spl` declare their claims now.
Spec: `test/01_unit/compiler/mir/list_into_typed_list_spec.spl`.

## Cost

- Copies: 500,000 calls that copy a list of 100 elements end at 421 MB, the same as the typed form `v: [[i64]]` has on release. Before, nothing was copied (10 MB). A function that only reads stays at 10 MB.
- Check: one pass for each entry, about 0.4 ns for an element: 30,000 calls with 30,000 elements take 0.36 s (release 0.004 s, 15 to 18 s with one call for each element). A list with a wide integer needs the slow pass, about 18 ns for an element.

A check that does not grow with the list needs one of these, none of them small:

| Way | Cost |
| --- | --- |
| A mark "only integers" in the list header | each writer has to keep it: the C runtime, its Simple and Rust twins, and the stores that LLVM code makes itself |
| A check at each read of an element | the decode of an element sits in 11 source files today; a test in every loop over an `[i64]`, also where no `list` is near |
| One check for a `list` variable that does not change between the calls | needs to know every use of the variable; does nothing for a field or a result |

Spec: `test/01_unit/compiler/mir/list_behind_any_own_copy_native_spec.spl`, `test/01_unit/compiler/mir/list_behind_any_dict_and_elem_store_native_spec.spl`.

## 4. Follow-ups repaired (2027-01-02)

- Nested `Any` index stores (`r[0][0] = 50` and 3-level `r[0][0][0] = 50` after `var r = v[0]`, plus `d["a"] = 50` on a dict behind `Any`) now lower through `lower_unknown_index_get_v1` and `rt_index_set` instead of raw GEP/load or `rt_array_set` (`assignments_v1.spl`), fixing the live regression on `C.deep` in `list_behind_any_own_copy_native_spec.spl`.
- A dict out of a `list` (`var d = v[0]`, `var d = v.get(0)`, `var w = v`, and nested lists/dicts inside it) is now copied via `rt_dict_copy` in `own_list_behind_any_v1` / `own_inner_lists_v1` / `own_inner_dict_values_v1`.
- Element stores (`rows.push(v)`, `rows[0] = v`) and field stores (`c.x = v`) now run `check_list_for_slot_v1` and `check_list_at_integer_list_v1`.
- A list of texts out of `any` entering an `[i64]` place (`val xs: [i64] = v` and tuple member `val p: ([i64], i64) = v`) is now checked at run time (`local_list_may_hold_other_kinds_v1`, `tuple_member_of_any_v1`).
- `var r = v.get(0) ?? []` on typed `v: [[i64]]` and `var r = [1, 2]; r = t.get(0) ?? []; r` now copy via symbol-aware `expr_may_alias_place_v1`.

## Open

- Places of other types, such as `[text]` and `[f64]`, give a warning only where nothing shows the kind.
- No warning yet: `Ok(..)`, `Some(..)`, a part of a tuple or an enum, a field `[T]?`, an element of a list or dict literal,
  an arm of `if`, the right side of `??`, and a list read out of a list.
- Before the warning can be an error: `src/os/crypto/pbkdf2.spl` 83 and 96, `src/os/tls13/hkdf.spl` 136 and 137, and
  `src/os/crypto/rsa_pss.spl` 210 pass a `list` with the right elements. `src/os` belongs to `ormastes/simple-os`.
- The copies are never freed, as for the typed form (see Cost). A repair of when lists are freed is prepared elsewhere.
- A `val` read from a parameter changes when the caller passes the owner beside it: `fn f(xs: list, h: H)` with
  `val v = xs[0]`, then `h.set(60)`, called as `f(h.rows, h)`. A wrong value, not a memory fault (14 programs under ASan).
  - `rows: list` with inner lists, `set` does `self.rows[0][0] = n`: `v` is `[60]` instead of `[5]`. The interpreter gives 60 too.
  - `rows: [R]` with a struct `R`, `set` does `self.rows[0].x = n`: `v.x` is 60 in native code, 5 in the interpreter.
  - Right: `[[i64]]` and `[[text]]`, and every form where `set` replaces the whole element.
- Freestanding targets keep the old behaviour: their runtime has no `rt_value_is_array`.
- Not run: a Stage 2 build with the repaired compiler, riscv64, Cranelift.
