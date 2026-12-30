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
- A bare `T` keeps the native block.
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

## Regression test

`sh test/01_unit/compiler/50.mir/native/check_any_tuple.shs <simple>` builds and
runs seven programs: every join, every `any` place, and a tuple beside a text,
an int, a float, a nil and a tuple in each container.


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
from 59f854e162e plus this change and the refcount change of
`boxed_number_refcount_pass_counts_non_numbers_2026-12-30.md`, so it also holds
the release commits between the two. User + system seconds and peak MB, median of
3 or 4 alternated runs, `native-build --release`, default mode (one worker
process per file). The rc.87 column is from an earlier series on a busier host.

| Program | Release | This change | rc.87 |
| --- | --- | --- | --- |
| typed tuples only, 10 M | 8.27 / 1149 | 3.40 / 577 | 4.6 / 1154 |
| `any` words, no tuple, 2 M | 3.98 / 320 | 4.01 / 320 | 3.5 / 320 |
| `value.1`, 10 M | wrong result, 4.06 / 1070 | 0.84 / 1.6 | 0.07 / 1.6 |
| typed pair, 10 M | wrong result, 4.21 / 1070 | 0.50 / 1.6 | 0.08 / 1.6 |
| new tuple boxed per call, 10 M | crash | 5.13 / 1070 | 2.2 / 577 |
| JSON objects, 20,000 rounds | 1.87 / 229 | 2.17 / 260 | 1.36 / 226 |
| JSON document | 2.81 / 333 | 2.87 / 358 | 1.98 / 332 |

## The transient scope gate

`check-mir-transient-scope-boundary.shs` was already red on `release/1.0.0`,
with `reverse-abort-helper-invalid` and `unpaired-error-returns=10`. It is an
advisory gate. This change adds no finding. The two should be repaired so that
the gate can block.

## Open

- `SIMPLE_BOOTSTRAP=1`: a function without a declared return type that returns a
  tuple gives nil to an `any` caller.
- `("a", 3)` passed to a `(text, i64?)` reads as absent. Older than this bug.
- A dict of tuples (`{text: (A, B)}`) that crosses into `any` is not converted.
- A positional read is a runtime call. rc.87 loaded the word directly.
- Boxing a tuple allocates a runtime tuple that nothing frees, as in rc.87: 10 M
  tuple literals passed to an `any` parameter keep 1.07 GB. The release crashed
  on that program. rc.87 kept 0.58 GB.
