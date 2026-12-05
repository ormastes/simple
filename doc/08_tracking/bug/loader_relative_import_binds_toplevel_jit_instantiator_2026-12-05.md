# Loader relative `use .jit_instantiator.*` lowers with the tier-root twin in native MIR (2026-12-05)

Status: workaround landed (doubled absolute import spelling), root cause NOT located.

## Symptom
P4rel lane P3b (release/1.0.0 55315d8552f, built by a P3a builder from 5cdbf19f94d):

```
[mir-module-failure] module=compiler.loader.module_loader ... unresolved method call: retain_owner
  key=compiler.loader.jit_instantiator.JitExecMapper::retain_owner
  owner=compiler.loader.jit_instantiator.JitExecMapper
```
`compiler.loader.module_loader_services` failed the same way on `unmap_symbol`. The
same P3a builder compiled the module in P3b-0353, so the failure depends on order.

## Shape
- `99.loader/jit_instantiator.spl` (tier-root) and `99.loader/loader/jit_instantiator.spl`
  (tier-inner twin) both define `JitInstantiator`, with
  `exec_mapper: JitExecMapper` and `exec_mapper: SharedExecMapper` respectively.
- The inner twin keeps the doubled name `compiler.loader.loader.jit_instantiator`.
  The non-twin importers `module_loader`, `module_loader_services` and
  `module_loader_lib_support` collapse to `compiler.loader.<name>`.

## Ruled out
- **Module naming:** `module_relative_name_from_path(<importer>, ".jit_instantiator")`
  returns the doubled inner name for both plain checkout paths and SCV snapshot paths.
- **HIR relative import resolution:** it has been physical-first since 8b9175f793f. The new
  example in `test/01_unit/compiler/hir/relative_tier_sibling_owner_spec.spl` has a
  collapsed importer, a wildcard import, both twins registered, and a same-named type.
  It binds `JitInstantiator` to the inner twin (green on release/1.0.0).
- **Named relative imports from the same importer:** `.object_mapper.{ResolvedSymbol, ...}`
  names items that only the inner twin has, and the P3b log shows no error for them.

## Open
Find where a wildcard-imported type name is re-resolved without its importer's
physical identity. Candidates are cross-module type re-resolution of an imported
function's return type (`moduleloader_ensure_jit -> JitInstantiator`) and
MIR shard interface surfaces. When found, fix it there and add a native
reproduction.

## Workaround (landed)
The three importers use `use compiler.loader.loader.jit_instantiator.*`. This is the
spelling `module_path_naming.spl` documents for tier-inner twins. It is pinned by
`test/01_unit/compiler/99.loader/loader_twin_import_spelling_spec.spl`. No native
build has exercised it yet: the lane's two failed modules were unreferenced in its
hand-link.
