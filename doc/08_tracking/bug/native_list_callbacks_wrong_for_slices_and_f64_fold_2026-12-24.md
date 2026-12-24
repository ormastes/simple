# Native: `map` / `filter` on a slice, and `fold` on `[f64]`, are wrong for some element types

**Status:** verification pending (needs a rebuilt Phase 3 binary)
**Severity:** P1, silent wrong value and one crash
**Found:** 2026-12-24 in review 136, native LLVM, the same on release 8b0380f9ed8

| Case | Result |
|---|---|
| `map` / `filter` on a slice of a `[bool]` | wrong value |
| `map` on a slice of an `[f32]` | an address |
| `map` / `filter` on a slice of a `[text]` | wrong value |
| `map` / `filter` on a slice of records | segmentation fault |
| `fold` over an `[f64]`, with or without a slice | an address |
| a named function as the callback, `s.map(dbl)` | refused: "unresolved method call: map" |

Slices of `[i64]`, `[i32]`, `[u8]` and optionals are right. Slices of `[u64]` and
`[f64]` are repaired by `native_packed_u64_array_ops_wrong_2026-12-24`.

More cases found during the repair, the same causes:

- `filter`, `any` and `all` on a whole `[bool]` or `[f32]`, not only on a slice, and
  `all` on an `[f64]`: the predicate got the tagged word decoded as an integer.
- `fold` with a float start over an `[i64]`, over bools, and with a text, record or
  list as the accumulator.

## Repair

`hof_elem_type_v1` gives each callback the element type of the list or slice. `map`
used the type of the slice local, which is a plain word. `fold`, `filter`, `any` and
`all` lower a lambda literal in place when the word call would lose the type of the
element or of the accumulator.

`fold` takes a named function now, through the typed call of `reduce`.

Refused with a clear error, no longer a wrong number:

- a `fold` whose callback gives another type than the start value, such as
  `[1.5, 2.5].fold(0, \a, x: a + x)` (the Rust seed's interpreter gives 4.0);
- a `return` in the callback of `filter`, `any` or `all` over floats;
- a `return` in the callback of `fold` with a text, float or list accumulator, or over
  floats, bools, lists, tuples or dictionaries.

A `return` in a `fold` callback works for an integer, bool or record accumulator over
integers, texts, enums, records and optional scalars.

Still refused as before: `map` with a named function.

Test: `test/01_unit/compiler/mir/list_callback_types_native_spec.spl`.
