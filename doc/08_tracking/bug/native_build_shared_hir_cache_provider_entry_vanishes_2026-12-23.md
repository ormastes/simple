# Provider HIR cache entry removed during a build: fix status (2026-12-23)

**Status:** OPEN (P2)

Bug id: `native_build_shared_hir_cache_provider_entry_vanishes_2026-12-23`
(shard: `db/native_build_shared_hir_cache_provider_entry_vanishes_2026-12-23.sdn`, not edited here).

## Cause

A per-file unit plans a provider as a TLDR summary when the provider's
`.hirkey` sidecar is published. The sidecar lives in the build's own queue; the
cache entry it names lives in a shared directory that other builds sweep. When
the entry was gone at load time the unit failed with
`E-UNIT-TLDR-PROVIDER-METADATA`, although it had the provider's path.

Which sweep removed the entry in the reported builds is not known. The failure
itself is reproduced by removing the entry between planning and loading.

A *refused store* is a different case and is not fatal: it writes no `.hirkey`,
so importers parse the provider's source. Its cost is running uncached.

## Fix

`driver_hir_pipeline_lowering.spl`: a required provider whose load missed
because the entry is absent is lowered from its source by that unit, once, on
the path used for source-fallback imports. The unit reads the text again
(planning freed it), and the existing fingerprint check refuses a file that
changed. The sidecar then names the entry this unit stored, or the one a
peer stored meanwhile and this unit loaded, so later units load it. An entry
removed between the existence check and the read counts as absent too.

Unchanged: a damaged or foreign entry, a missing sidecar, and an import with no
required declarations. The added work runs only after a miss, apart from two
reads of an in-memory counter per import load.

## Verification

`test/01_unit/compiler/80.driver/unit_vanished_provider_hir_spec.spl` runs real
units in child processes (Rust seed, interpreted). The provider is not the entry
and imports a module its importers do not. Covered: entry removed (lowered once,
the next unit loads the new entry, same ABI interface digest as an untouched
cache), entry damaged, entry removed and source edited. The two races above have no
case: both need another process to act inside one load.

Not run: a self-hosted compiler, an AOT compile (the fixture uses check mode,
so the interface-only store after the fallback was only read), code generation
after the fallback, or a pooled build with a concurrent sweep.

## Known limits

- Eviction is unchanged. A build that keeps losing entries lowers those
  providers again and is slower; two units that find the same entry gone at
  once each lower it.
- A provider with only consts, enums, traits or impls is not covered: see
  `unit_tldr_vanished_decl_only_provider_not_gated_2026-12-23`.
- The MIR shard lane's reload of a claimed module's body
  (`driver_pipeline_lowering.spl`, "body reload refused") also fails when its
  entry is gone. It is another site with another error and is not changed here.
