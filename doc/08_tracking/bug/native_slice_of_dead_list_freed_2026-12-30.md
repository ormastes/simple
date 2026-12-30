# A slice of a text list reads freed memory in native builds

**Status:** Partially Fixed (1D text-list slice/copy/concat lifetime fix and `native_slice_of_dead_list_freed_repro_spec.spl` landed 2026-12-30; nested list slice `rows[0][1:3]` in `m6_borrowed_projection_ok` remains open)

## Symptom

In a native build, a slice, copy or concatenation of a text list holds empty or
foreign text when it was the last use of that list. The interpreter is right,
so interpreted specs pass.

```simple
val parts = source().split(";")      # "zero;one;two"
for p in parts[1:parts.len()]:       # last use of parts
    out = out + "|" + p              # native: "|||noise||"
```

One later use of `parts` hides it. An index loop is right.

## Cause

`src/compiler/50.mir/array_move/mir_m6_ownership_v1.spl` lists `rt_slice`,
`rt_array_concat` and `rt_array_copy` as plain borrows (`M6_ARRAY_BORROW_FNS`).
Their result is a new list with the same string pointers. That is enough for a
list that is freed shallowly. The result of `rt_string_split`, and a list
literal of fresh strings, are freed with their strings
(`M6_DROP_ARRAY_SPLIT`, `M6_DROP_ARRAY_DEEP`). Compiled code:

```
bl _rt_slice
bl _rt_array_free_deep     ; the source list
bl _rt_array_len
bl _rt_array_get           ; the slice
```

## Versions

- v1.0.1 (macOS arm64): seen in running programs.
- `release/1.0.0` at `85ef0acfe4`: same rule, by reading the source.
- v1.0.0 and v1.0.2: not run.

## Effect found so far

Simple Office for macOS: tables in Word files opened empty, and saving a
workbook dropped merged cells and other features without the warning. The text
of every slide was lost when a presentation was opened and saved.

## Fix

A list that is freed with its strings is freed after the last read of the slice,
copy or concatenation, instead of after the call that makes it. If the result
leaves the function, the source list is not freed. One million rounds of three
functions that split and slice or concatenate: wrong sums and 426 MB before,
right sums and 426 MB now (1326 MB when the source is never freed). Test:
`test/01_unit/compiler/mir/native_slice_of_dead_list_freed_repro_spec.spl`.

Still open: a slice of a list inside a freed list (`rows[0][1:3]`) is judged
like a slice of a text, so its strings may be freed too early (by reading
`m6_borrowed_projection_ok`; not run).
