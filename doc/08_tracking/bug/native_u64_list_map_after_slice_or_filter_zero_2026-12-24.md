# Native: `map` over a slice or a filter result of a `[u64]` gives 0

**Status:** verification pending (needs a rebuilt Phase 3 binary)
**Severity:** P1, silent wrong values
**Found:** 2026-12-24

`big[0..3].map(f)` gave 0 for each element, `big.filter(f).map(g)` as well, and
`big[0..3].filter(\x: x > 50u64)` compared signed.

## Cause

The local of a slice result has the MIR type `I64`; the element type is only in
its notes. `lower_array_map` looked at the MIR type and decoded each element as a
tagged `I64`. The same fault gave wrong numbers for a `[f64]` slice and a pointer
in place of the text for a `[text]` slice.

An untyped callback parameter got its type from HIR only for a named list, so on
a slice, a filter or map result, a dict value and in `fold` the word was signed.

## Repair

`lower_array_map` uses the noted element type. `filter`, `any`, `all` and `fold`
tell the lifted callback that its parameter is an element of a `[u64]`. A captured
`u64` keeps its type.

## Test

`test/01_unit/compiler/mir/packed_u64_array_ops_native_spec.spl`, case "maps and
filters a slice or a filter result".
