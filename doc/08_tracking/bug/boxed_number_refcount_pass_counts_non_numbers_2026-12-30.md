# The boxed-number refcount pass counts values that are no boxed number

- **Date:** 2026-12-30
- **Severity:** Medium. Extra calls in every loop over `any` words, and a leak.
- **Area:** `src/compiler/50.mir/array_move/boxed_number_rc_v1.spl`
- **Introduced by:** f2a6c62b7d1 (PR #21932)

## Symptom

- A word that comes from an `any` place got `rt_num_box_rc_retain` and `_release`
  even when its declared type is text, array, dict, tuple, i64 or bool.
- A boxed number passed to a text call or to `rt_native_eq` was treated as kept
  by the callee, so it was never freed. 3 M replaced floats, each compared once
  through a generic `==`, kept 388 MB.

## Root cause

The pass knows runtime calls by name. A name missing from its two lists counts
as a call that may return a boxed number and may keep its arguments. The text
calls and `rt_native_eq` were missing. The pass also looked
only at the machine type of a local (one word), not at its declared type.

## Fix

- The text, tuple and compare calls are in both lists where they belong.
- `locals_typed_v1` gives the pass the locals whose declared type is a handle or
  a raw scalar. These are not counted.
- A load from a local slot counts only if a stored value may be a boxed number.
- A copy of a value that lives until the return has no count of its own.

## Measured

Default build mode (one worker process per file), `--release`, shared host. Measured
with an earlier build of this change; the final numbers are in
`any_tuple_readers_use_native_layout_2026-12-30.md`.

| Program | Before | After |
| --- | --- | --- |
| 3 M replaced floats, compared | 2.9 s, 388 MB | 1.05 s, 1.6 MB |
| JSON objects, 20,000 rounds | 2.2 s, 268 MB | 1.96 s, 268 MB |

"Before" is the release 1c3b393158c for the first row and that release with the
tuple change for the second.

## Tests

- `boxed_number_rc_shared_epilogue_spec.spl`, "counts neither a number compared
  with rt_native_eq nor raw scalar and text words".
- `sh test/01_unit/compiler/50.mir/native/peak_memory.shs <simple>`, program
  `peak_boxed_number_compare`.
