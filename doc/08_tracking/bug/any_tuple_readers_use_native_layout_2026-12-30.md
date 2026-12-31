# A tuple held as `any` is boxed on the way in and read as a native block on the way out

- **Date:** 2026-12-30
- **Severity:** High. Compiled programs crash or print garbage. Every reader in
  `src/lib/common/json` depends on it.
- **Area:** `src/compiler/50.mir/_MirLoweringExpr/tuple_dict_key_v1.spl` and the
  places that store into or read from `any`
- **Introduced by:** ed314b9d209 (PR #22281)
- **Replaces:** `2026-11-13_any_positional_tuple_read_routed_to_rt_index_get.md`

## Symptom

```
fn f(value: any) -> text: value.0          # SIGSEGV
fn g(value: any) -> text:
    val pair: (text, text) = value         # empty text
    pair.1
f(("a", "b"))
```

rc.87 printed the right values for text and i64 members.

## Root cause

A native tuple is a block of words without a header. A runtime tuple is an
object the runtime knows. PR #22281 made call arguments, returns and `==` turn
the first into the second. Positional reads and typed bindings still loaded
words from the block. Other places (`val a: any`, assignment, list and dict
elements, implicit returns, lambdas) still stored the block.

## Fix

An `any` always holds a runtime tuple.

- In: every store into a place declared `any` goes through
  `box_value_for_any_v1`. A list of tuples is copied to a list of `any`.
- Out: a positional read calls `rt_index_get`. A place declared as a tuple goes
  through `tuple_of_any_v1`, which builds the native block. Both ask the runtime
  first, so a word that is no tuple gives nil and is never dereferenced.
- A bare `T` keeps the form it was given (see the next section but one).
- A `nil` member keeps its nil word. It was boxed as the number 3.

## Joins and containers

Two more places gave a tuple the form of its neighbour instead of its place:

- An arm of an `if` / `match` kept its own form. `val p: any = if c: v else:
  ("no", 0)` read one of the two wrongly; rc.87 was right, because there both
  were native. Each arm is now converted to the type of the place
  (`join_arm_of_type_v1`), and so is the default of `any? ?? (a, b)`. A tuple
  literal beside a scalar or a text in a place without a type is an `any`.
- A `Dict<_, any>` took the kind of the value stored last. After
  `d["c"] = "text"` a tuple in `d` read as an empty text, and a float beside an
  int gave a wrong number. It keeps no such kind now.

Still open: an `any?` passed to an `any` parameter arrives as the Option object.

## Callbacks and generic functions

- `filter`, `count`, `any`, `all` and `fold` over an `[any]` lowered a lambda as
  a word callback that read a native tuple. Such a lambda is now lowered at the
  call and reads the tagged word. A named function that takes an `any`, or a
  tuple, gets the element in that form.
- `T` bound to `any` (`id(v)`, `check(v, \t: ..)`): the lambda parameter and the
  call result are now an `any` too.
- A tuple in a `T` whose body hands it to an `any` (`fn wrap<T>(v: T)` calling
  `name(v: any)`) takes a clone of the body for that tuple, by the same plan as a
  body that compares a `T`. This is one more reason for a clone beside "one
  erased body".
- `fn first<T>(xs: [any]) -> T` returns a runtime tuple, `fn id<T>(x: T) -> T`
  the native one it was given. A `T` result that is opened as a tuple asks
  `rt_tuple_len`, which answers -1 for a native block.
- A text plus an `any` is typed as a text, so `fold("", ..)` over an `[any]`
  is no longer refused.
- `var q: [any] = [7]`, then `q[0] = v`: `v` was read as an integer, because the
  list had the type of its literal.

## Regression test

`sh test/01_unit/compiler/50.mir/native/check_any_tuple.shs <simple>` builds and
runs thirteen programs: every join, every `any` place, a tuple beside a text, an int,
a float, a nil and a tuple in each container, callbacks, generic functions, places
declared as a tuple, lambdas and dict pairs, and results. `any_tuple_callback_spec.spl`,
`any_tuple_generic_spec.spl`, `any_tuple_typed_places_spec.spl`,
`any_tuple_lambdas_pairs_spec.spl` and `any_tuple_result_payload_spec.spl` run the last six through this tree's compiler.

`any_tuple_read_spec.spl` and `any_tuple_store_spec.spl` in
`test/01_unit/compiler/50.mir/` compile and run four
programs, each with `SIMPLE_BOOTSTRAP` unset and `=1`.
`sh test/01_unit/compiler/50.mir/native/peak_memory.shs <simple>`, program
`peak_any_tuple_typed_read`: wrong sum and 348 MB before, 1.6 MB after.

## Cost

The first version of this fix read a typed pair into a native block that was
never freed. Three changes keep the cost down:

- `val p: (A, B) = v` where `p` is only read by position is a view on the
  runtime tuple (`any_tuple_views`): no native block.
- The LLVM backend declares `rt_alloc` as an allocator, so LLVM drops a native
  tuple block that nothing reads.
- A tuple literal of plain text / i64 / f64 / bool members is boxed from its
  members, so its native block is not read.

Release is a compiler built from 1c3b393158c. "This change" is a compiler built
from 6b787912de0 plus this change and the refcount change of
`boxed_number_refcount_pass_counts_non_numbers_2026-12-30.md`, so it also holds
the release commits between the two. User + system seconds and peak MB, median of
3 or more alternated runs on a busy shared host, `native-build --release`,
default mode (one worker process per file).

| Program | Release | This change | rc.87 |
| --- | --- | --- | --- |
| typed tuples only, 10 M | 13.2 / 1149 | 5.5 / 577 | 7.7 / 1154 |
| `any` words, no tuple, 2 M | 4.7 / 320 | 4.3 / 320 | 4.0 / 320 |
| `value.1`, 10 M | wrong result, 4.7 / 1069 | 0.79 / 1.6 | 0.07 / 1.6 |
| typed pair, 10 M | wrong result, 4.3 / 1070 | 0.49 / 1.6 | 0.09 / 1.6 |
| new tuple boxed per call, 10 M | crash | 5.9 / 1070 | 2.8 / 577 |
| JSON objects, 20,000 rounds (30 runs) | 2.08 / 229 | 2.48 / 260 | 1.40 / 226 |
| JSON document | 4.0 / 333 | 4.0 / 358 | 2.2 / 333 |
| `Dict<text, any>`, int, 5 M | 0.51 / 1.6 | 0.51 / 1.6 | 1.22 / 1.6 |
| `Dict<text, any>`, float, 5 M (25 runs) | 1.30 / 1.6 | 1.45 / 1.6 | 1.53 / 80 |
| `Dict<text, any>`, text, 5 M (6 runs) | 2.53 / 223 | 2.32 / 223 | 3.76 / 223 |

The JSON object loop is the row closest to the 1.2x limit: 1.09x on the fastest
runs (1.71 and 1.87 s), 1.20x on the medians, and 1.13x the memory. A float read
from a dict with `any` values now looks at the word instead of trusting the kind
of the last store: 1.17x on the fastest runs, 1.12x on the medians.

### Places declared as a tuple

A 448-cell matrix written by another session found two cells that rc.87 has right
and that crashed here: `GT = v` for `var GT: (A, B)`, and `{"a": v}` for a
`Dict<text, (A, B)>`. The word went into the place as the runtime tuple. Also
wrong: `[v]` returned, assigned to a module variable or inside a dict literal, and
`GO = v` for `var GO: (A, B)?`. The literal now gets the type of its place and
`module_slot_value_v1` converts the word.

### Lambda parameters, results and dict pairs

From the same session's programs: `apply(\v: v.0, ("k", 5))` for `f: fn(any) -> text`
crashed, because the lifted lambda did not mark its parameter as an `any` word, and
`Ok(("k", n))` in a `Result<any, E>` stored the native tuple.

The pairs of a `Dict<text, any>` (`for (k, v) in d`, `d.items()`, a comprehension) lost
the type of `v`: a text or a float in it was wrong on the release too, and a tuple became
wrong with this change until the pairs kept their declared type.

### Refcount calls on words that are no number

An independent review measured a JSON object program with numbers at 1.38x to
1.40x. Reproduced: 40,000 rounds of `json_object` with three `json_number`,
`json_object_set` and three `json_to_number`, both sides lowered from source by
the seed and linked with clang -O2: 1.39x to 1.41x (medians, 21 to 25 alternated
runs). A sampling profile put most of the difference in `rt_num_box_rc_retain`
and `_release`. A tuple in an `any` is now a tagged object, so each copy took the
heap lock and a table lookup to learn that it is no counted number: 5.5 M tagged
retains, 0.72 M of them for a number. Both calls now return before the lock for
a pointer outside the float slab that never entered the table.

| JSON objects with numbers, 40,000 rounds | median user + system |
| --- | --- |
| release 61ff35bc0f4 | 0.750 s |
| this change, old runtime | 1.046 s (1.39x) |
| this change | 0.763 s (1.02x) |
| release code, new runtime | 0.656 s |

A second set of 25 runs gave 1.04x (0.728 and 0.754 s). With the new runtime on
both sides the tuple change alone costs 1.16x. Peak memory is 138 MB, 125 MB on
the release.

## The transient scope gate

`check-mir-transient-scope-boundary.shs` was already red on `release/1.0.0`,
with `reverse-abort-helper-invalid` and `unpaired-error-returns=10`. It is an
advisory gate. This change adds no finding. The two should be repaired so that
the gate can block.

## Open

- `val r = if c: [v] else: [("x", 1)]` with `v` an `any`: no declared type, so the
  list holds both forms and a typed reader gets the first one wrong.
- `SIMPLE_BOOTSTRAP=1`: a tuple in a `T` whose body hands it to an `any` reads as
  nil. That lane makes no clone of a generic function. The release has it too.
- `var g: any = 0` in a module, then a tuple stored into `g`: wrong value or a
  stop. The slot starts as a raw word. The release has it too.
- `fn look<T>(d: Dict<text, T>, k: text) -> T` with tuple values and no `any`:
  the result reads wrong. The release has it too.
- `SIMPLE_BOOTSTRAP=1`: a function without a declared return type that returns a
  tuple gives nil to an `any` caller.
- `("a", 3)` passed to a `(text, i64?)` reads as absent. Older than this bug.
- A dict of tuples (`{text: (A, B)}`) that crosses into `any` is not converted.
- A positional read is a runtime call. rc.87 loaded the word directly.
- Boxing a tuple allocates a runtime tuple that nothing frees, as in rc.87: 10 M
  tuple literals passed to an `any` parameter keep 1.07 GB. The release crashed
  on that program. rc.87 kept 0.58 GB.
