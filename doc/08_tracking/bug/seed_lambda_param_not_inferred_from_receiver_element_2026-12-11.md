# Seed: lambda param in `.any(\d: ...)` not inferred from receiver element type

- **Date:** 2026-12-11
- **Status:** open (Rust seed native lowering only)
- **Found by:** earlier workaround comment in `library_unit_dynlib_v1.spl` /
  `library_unit_static_v1.spl`, reworked in PR #15946

## Repro

```
decls.any(\d: d.sources.len() > 0)
```

where `decls` is a list of structs. Native lowering fails with
`struct 'ANY' field 'sources'`: the parameter `d` is not typed from the
receiver's element type, so the field access cannot resolve. The same untyped
access through `manifest_by_name[name].sources.len()` (dict index then field) is
affected.

## Workaround

Typed helpers with an explicit loop / typed local, no lambda:
`_dynlib_any_listed_v1`, `_dynlib_manifest_source_count_v1` (and `_static_*`
twins) in `library_unit_dynlib_v1.spl` / `library_unit_static_v1.spl`
(`val m: LibraryUnitManifestV1 = by_name[name]; m.sources.len()`).

## Tests

None yet; add a native-lowering repro when this is fixed.

## Root cause and fix (2026-12-11, Lane 2)

- **Root cause:** `lower_builtin_method_call`
  (`src/compiler_rust/compiler/src/hir/lower/expr/mod.rs`) only contextualized
  single-parameter unannotated lambdas for `("map" | "filter", Some(element_ty), [arg])`.
  `.any(\d: ...)` and `.all(\d: ...)` fell through to `lower_call_args`, which
  lowered the lambda with no expected parameter type, so `d` defaulted to
  `TypeId::ANY` and `d.sources` failed with `struct 'ANY' field 'sources'`.
- **Fix:** include `"any" | "all"` in that arm so unannotated named and
  placeholder lambda parameters receive the receiver's `Array` element type
  (unless the element type is `ANY`, which stays dynamic). Explicit parameter
  annotations still take precedence in `lower_lambda_with_param_types`.
- **Dict index note:** `Dict<text, Struct>[key]` already resolves to the value
  struct via `get_index_element_type` (`HirType::Dict { value, .. }`);
  `by_name[name].sources.len()` is pinned by a regression test below.
- **Tests:** `hir/lower/tests/seed_regression_tests.rs` adds
  `array_any_all_untyped_lambda_param_infers_receiver_struct_element` (covering
  `.any`, `.all`, and placeholder `_.sources`) and
  `dict_index_then_struct_field_resolves_value_type`.
