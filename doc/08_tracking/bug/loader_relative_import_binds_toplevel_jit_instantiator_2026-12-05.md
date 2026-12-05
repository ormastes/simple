# Loader relative `use .jit_instantiator.*` lowers with the tier-root twin in native MIR (2026-12-05)

Status: root cause fixed in MIR (`declared_field_hir_type_of_owner`). The #14395 import-spelling workaround is INERT: the spec example with the absolute spelling fails the same way without this fix. It is left in place (harmless) until a native build confirms the fix.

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

## Root cause (found 2026-12-05)
HIR binds correctly. The wrong owner comes from MIR, which reads a **bare-name layout row**.

1. Native MIR lowers every module on ONE `MirLowering`
   (`driver_pipeline_lowering.spl` `direct_lowering`). Bare layout rows such as
   `struct_field_order["JitInstantiator"]` are last-writer-wins across modules.
   The P3b log shows the overwrite at line 18409:
   `'JitInstantiator' re-registered with a DIFFERENT field list ... keeping NEW`.
   That came from the root twin's class.
2. For `jit.exec_mapper.retain_owner(path)`, HIR leaves the method `Unresolved`. MIR then:
   - recovers the right owner from `struct_value_syms`
     (`compiler.loader.loader.jit_instantiator.SharedExecMapper`);
   - **replaces** it with the receiver's "exact" declared type
     (`method_calls_literals.spl`, the `exact_receiver_type_result` block).
3. That declared type comes from `receiver_declared_type` -> `declared_field_hir_type`
   -> `declared_field_hir_type_of_owner` (`_MirLowering/provider_metadata.spl`). It probed:
   - `mir_class_identity_raw(owner)` (dotted `module.Name`). That is a class key.
     No struct registers it, so for the inner **struct** `JitInstantiator` it always missed.
   - the bare leaf `owner_symbol.name` next, with no conflict check. That read the
     root class's field list and its field type `JitExecMapper`.
4. The result was `owner=compiler.loader.jit_instantiator.JitExecMapper`,
   `record_instance_method=n/a`. It depends on order: whichever twin was lowered
   last before the importer owned the bare row.

## Fix
`declared_field_hir_type_of_owner` now reads only the owner's own declaration row:
- a struct reads `declared_struct_layout_key(composite_layout_key(symbol))`;
- a class reads its class identity;
- the bare leaf is read only when no declaration row exists and the leaf was
  never registered with a different field list (`struct_field_order_conflict_warned`).

Cost is the same dictionary probes as before, O(1), with no new state.

Reproduction: `test/01_unit/compiler/50.mir/tier_twin_field_owner_method_spec.spl`.
It lowers both twins, a services module and a collapsed importer on one `MirLowering`,
in three module orders. Before the fix, the inner-first and the root-before-importer
orders failed with the exact P3b message. The absolute `use compiler.loader.loader.jit_instantiator.*`
spelling failed too, so the workaround does not avoid the bug. After the fix all 9 examples pass.
This is seed evidence, so it is diagnostic only. No native build has run yet.

## Workaround (landed)
The three importers use `use compiler.loader.loader.jit_instantiator.*`. This is the
spelling `module_path_naming.spl` documents for tier-inner twins. It is pinned by
`test/01_unit/compiler/99.loader/loader_twin_import_spelling_spec.spl`. No native
build has exercised it yet: the lane's two failed modules were unreferenced in its
hand-link.
