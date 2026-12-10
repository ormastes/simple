# Library unit iface digest ignores the bodies an importer lowers

- **Severity:** P2 (stale reuse: wrong code, no error)
- **Found:** 2026-12-10, Fable review of `work/lib-unit-iface-lowering-20261210` (`9eb817bf90e`)
- **Code:** `src/compiler/80.driver/driver_build/library_unit_iface_v1.spl:72`
  (`library_unit_module_iface_digest_v1` = `native_interface_whole_digest_v1(native_interface_decls_v1(source))`)

## Defect

The per-module interface digest is taken over body-free declarations. Slice 1
made the `iface_root/` skeleton KEEP some bodies, because an importer lowers
them: trait default methods, and functions whose return type is inferred (or
which declare none). The digest drops those bodies too. So:

- editing a trait default method body, or
- changing what an inferred-return function returns,

changes what a dependent unit compiles against, but leaves the dependency's
iface digest equal. The dependent unit's action key does not move and its
cached objects are reused stale.

## Scope

Predates the dynlib branch: the static lane (`library_unit_static_v1.spl`,
`unit_action_key_v1.spl`) keys on the same digest.

## Fix direction

Fold into the module digest exactly the bodies the skeleton keeps (the same
predicate `library_unit_iface_skeleton_of_module_v1` uses), so the digest and
the carrier cannot disagree. Red spec: edit a trait default body and assert the
digest changes.
