# A `()` match arm heap-allocates a unit tuple (native codegen)

Date: 2026-12-09. Found by the parse-phase RSS fix A lane
(`parse_phase_rss_growth_2026-12-07.md`).

## Symptom

In native code, a statement-position `match` whose default arm is `()`:

```simple
match root:
    case ModuleSurfaceRoot.FreshTexts(values): rt_array_free(values)
    case _: ()
```

lowers the `()` arm to `rt_tuple_new(0)`. Disassembly of
`module_surface_root_carrier_free_boxes` in a stage2 built by seed
`c688899df5f4d1b1` (aarch64):

```
+228: mov  x0, xzr
+232: bl   rt_tuple_new
```

`rt_tuple_new` (Rust runtime, `value/collections.rs`) allocates a header-sized
tuple and passes it to `track_transient_heap`. While a scope is paused and a
build session is live, that object is session-owned and lives until session
end. In a loop that frees one enum shell per iteration, the unit tuple replaced
each freed shell with a new pinned object, so the fix saved nothing.

## Expected

A unit value in statement position allocates nothing (unit is a constant, not
a heap tuple), whatever the other arms yield.

## Workaround in use

Make every arm yield the same scalar type (`true` / `false`) and discard the
result: `module_surface_registry.spl` (`module_surface_root_carrier_free_boxes`).
Pinned by `test/01_unit/compiler/hir/module_surface_promote_carrier_free_spec.spl`
(no `case _: ()` in that body).

## Fix direction

Lower `()` to the unit constant in MIR/codegen instead of a zero-length tuple
allocation; then remove the workaround above.
