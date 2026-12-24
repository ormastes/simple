# Native: `map` / `filter` on a slice, and `fold` on `[f64]`, are wrong for some element types

**Status:** open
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
