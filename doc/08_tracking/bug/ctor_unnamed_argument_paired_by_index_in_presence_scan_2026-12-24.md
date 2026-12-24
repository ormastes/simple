# Native: `S(b: 1, v)` stops when `v = xs.get(0)` is absent and goes to an optional field

**Status:** VERIFICATION PENDING (P1), repaired in source; a Phase 3 compiler has to confirm it. On release since #20467.

```simple
struct S:
    a: i64?
    b: i64

val v = xs.get(0)      # xs is empty
val s = S(b: 1, v)      # v goes into the optional `a`
```

The interpreter gives an absent `a`. The native program stopped with `panic: get out of range`. The same holds for
`S(..base, v)`.

`v` stays an optional when it goes to a place that accepts an absence. The scan that decides this
(`absence_place_values`, `src/compiler/20.hir/presence_tested_symbols_v1.spl`) gave an unnamed argument the field at its overall
index, here the plain `b`. The literal lowering gives it the next field that no name claims.

Repair: `constructor_argument_fields_v1` (`src/compiler/20.hir/hir_definitions.spl`) states the rule once. This scan and the scan
for record classes (`prescan_expr_for_struct_types`) both use it.

Test: "keeps an absent value for the optional field it goes to" in
`test/01_unit/compiler/mir/ctor_spread_class_native_spec.spl`.

Not covered: with `xs.first()`, `last()` or `pop()` on a named array the program still stops, for another reason, see
`native_first_of_named_array_stops_before_optional_place_2026-12-24`.
