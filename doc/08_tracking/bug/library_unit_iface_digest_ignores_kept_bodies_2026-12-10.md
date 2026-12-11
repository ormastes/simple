# Library unit iface digest ignores the bodies an importer lowers

**Status:** FIX IMPLEMENTED, VERIFICATION PENDING — projected from `bug_db.sdn` status `fix-implemented-verification-pending` on 2026-12-11; this record had no Status line.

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

## Fix (2026-12-11, branch `work/sub4-iface-digest-kept-bodies-20261211`)

The skeleton builder became one walker, `_library_unit_iface_skeleton_and_kept_v1`,
returning the skeleton AND the text (header + body as emitted) of every
block-bodied fn whose body it keeps, in source order. The keep decision is made
once; `library_unit_module_iface_digest_v1` folds those texts (length-framed,
ordered, domain `simple/library-unit-kept-bodies/v1`) as one extra part beside
the declarations digest. Modules with no kept body keep their previous digest.

Evidence: `test/01_unit/compiler/80.driver/library_unit_iface_v1_spec.spl` —
red 22/25 (trait default, inferred return, and the `me grow` no-`->` method all
left the digest equal), green 27/27 after the fix, including generic / `@inline`
/ `const fn` bodies, a kept-body swap, and the negative case (an explicitly
typed, stripped body still leaves the digest equal). Run on the Rust seed
`bin/local/simple` (aarch64, 2026-12-07) — no self-hosted binary in the worktree.
The existing assertion "`me grow` body edit leaves the digest equal" was
inverted: that method has no `->`, so the skeleton keeps its body.

Remaining verification: a self-hosted-binary run of the spec and a dependent-unit
rebuild proving the action key moves.
