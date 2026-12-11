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
