# `rt_array_join_any` renders a boxed float as the bytes of its box

Date: 2026-12-01. Lane: C runtime (`src/runtime/runtime_native.c`).
Status: open. Found while characterising boxed `[f64]` behaviour for the
packed `[f64]` lane (`doc/03_plan/compiler/native_codegen/unboxed_f64_array_storage.md`).

## Symptom

`rt_array_join_any` over a tagged array whose elements are heap-boxed floats
returns the box header read as text:

```
rt_array_join_any([1.0, 2.0, 3.0, 4.0, 5.0], "|")  ->  "TLF|TLF|TLF|TLF|TLF"
rt_string_join   ([1.0, 2.0, 3.0, 4.0, 5.0], ", ") ->  "1.0, 2.0, 3.0, 4.0, 5.0"
```

`TLF` is the kind word of `RtCoreFloat` (`RT_VALUE_HEAP_FLOAT`, `0x464C5431`,
"FLT1") in memory order, up to its first zero byte.

## Cause

The tagged arm of `rt_array_join_any` hands each slot to `core_join_text_view`,
which accepts a registered heap object that is not a string as raw text data.
Only the BYTES / U64_PACKED arm renders elements with `rt_to_string` first.
`rt_string_join` renders every non-text element with `rt_to_string` and is
correct.

## Scope

Integer elements are not affected (they are not heap objects). A packed
`[f64]` array is not affected either: it takes the packed arm and prints
`1.0|2.0|3.0|4.0|5.0`. That difference from the boxed array is pinned in
`src/runtime/test/rt_f64_array_semantics_selfcheck.c`
(`check_decided_differences`).

## Fix direction

Render a non-text slot of a tagged array with `rt_to_string`, as
`rt_string_join` does, and check the Rust twin for the same shape.
