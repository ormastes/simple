# A vanished provider with only consts, enums, traits or impls is not gated (2026-12-23)

Bug id: `unit_tldr_vanished_decl_only_provider_not_gated_2026-12-23` (shard: `db/unit_tldr_vanished_decl_only_provider_not_gated_2026-12-23.sdn`). Status: open.

**From reading the source. Not reproduced; no failing build is known.**

## What the source says

- The planner treats impl, trait, const and enum rows as needing the
  provider's interface HIR for MIR (`_unit_tldr_rows_need_hir_v1`,
  `src/compiler/80.driver/driver_unit_tldr_imports_v1.spl`). With a published
  `.hirkey` it plans such a provider as a summary.
- The required set covers only class, struct and unit headers
  (`_unit_tldr_nominal_header_v1`, `driver_unit_tldr_metadata_v1.spl`).
- When that provider's cache entry is gone at load time, the row stays
  summary-only: the source fallback applies only to paths in the required set
  (`driver_hir_pipeline_lowering.spl`, `hir_unit_entry_vanished`), and the final
  gate `unit_tldr_required_hir_error_v1` checks the same set, so it passes.

## Possible effect

MIR runs without the provider's constants, enums, traits or impls. Whether that
gives a later error or wrong code was not checked. A damaged entry of such a
provider takes the same path.

## Fix direction

Use one definition of "needs provider HIR" for the planner, the vanished-entry
fallback and the final gate. Check the cost: more providers would be lowered
again after an eviction.

Related: `native_build_shared_hir_cache_provider_entry_vanishes_2026-12-23`.
