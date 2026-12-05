# Forward advice may be dropped in a worker whose HIR comes entirely from the cache

- **Date:** 2026-11-30
- **Status:** open, unconfirmed. Static reading only; no build was run.
- **Severity:** latent. `src/` declares no `@advice(...)`, so no current build is affected.
- **Area:** `src/compiler/10.frontend/aspect_registry.spl`,
  `src/compiler/35.semantics/aspect_validation.spl`, `aspect_weave.spl`,
  `src/compiler/80.driver/driver_hir_pipeline_support.spl`.
- **Found:** while fixing `mir_shard_interface_hir_drops_forward_advice_2026-11-29.md`.
  It predates that flag and is independent of it.

## The question

The aspect registry is filled at **parse** time (`aspect_registry_declare`).
Its readers all return early when it is empty:

- `validate_aspect_claim_join_points_v1` (`aspect_validation.spl`),
- `weave_forward_advice...` (`aspect_weave.spl`),
- the directory TLDR snapshot capture (`directory_tldr_snapshot_capture_v2.spl`),
- and, since 2026-11-30, the MIR shard `aspect-advice` refusal and the weave
  guard (`driver_mir_shard_hir_residency_v1.spl`).

A worker that loads every module's HIR from the cache parses nothing. If
nothing else repopulates the registry there (the weave also takes
`aop_snapshots`, whose reach was not traced), that worker neither validates
nor weaves forward advice, with `SIMPLE_MIR_SHARD_INTERFACE_HIR` set or unset.
The advice would be dropped from the objects it emits, with no diagnostic.

## Scope

Only the **forward** kind is woven at HIR level, so only it depends on this
registry at this point. `before` and `around` (`on pc{...}` execution advice)
are MIR-level: `driver_pipeline_aop.spl` reads `HirModule.aop_advices`, which
the HIR cache carries by value.

## Next steps

1. Two-module fixture: module B has a forwarder, module A declares
   `@advice(forward, <B's forwarder>)`. Build it twice on the streaming
   surfaces route with MIR shards, so the second build's workers are cache-fed.
2. Compare the woven call in the object against a single-process build.
3. If it is dropped: carry the claims with the HIR cache entry or the surface,
   and make the readers above consult that instead of the parse-time registry.
