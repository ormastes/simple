# Unit TLDR summary registration drops the picked files' own surfaces on a module-committing parse

- **Status:** fixed (seed spec verified)
- **Date:** 2026-12-14
- **Area:** compiler / 80.driver (`driver_tldr_surface_register_v1.spl`)
- **Spec:** `test/01_unit/compiler/driver/unit_lane_tldr_imports_spec.spl`

## Symptom

`leaf unit: parsed=1 summaries=2 import_hir_lowered=0 and the leaf lowers`
failed on `release/1.0.0` (`fba372d470c`) with

    [build] phase=hir state=running unit_kind=modules done=0 total=2 ...
    [ERROR] phase 3 FAILED
    [ERROR]   Missing module surface alias for c
    [unit-tldr] unit=u0 parsed=1 summaries=2 fallbacks=0 import_hir_lowered=0
    expected Missing module surface alias for c to equal none

The TLDR plan and summary registration succeeded (`summaries=2`); phase 3
failed. (The `summaries=0 ... import_hir_lowered=2` line in the same log is
the next example, switch `0`, which passes.)

## Root cause

`driver_register_tldr_surfaces_v1` rebuilds the surface registry from the
driver's current registry plus the summary surfaces. The current registry is
the streaming owner (when `streaming_surface_owner_ready`) or
`ctx.module_surfaces`. A driver whose phase 2 took the module-committing lane
(`parse_all_committing_impl` -> `parse_all_impl`: neither
`SIMPLE_FILE_WORKER_UNIT=1` nor `SIMPLE_TLDR_IMPORTS=1` routes it to streaming)
fills `ctx.modules` but commits no registry, so `current` was empty. The
rebuilt registry held only the two summaries (`total=2`), and the function
then set `streaming_surface_owner_ready = true`, which routes phase 3
(`lower_and_check_retained_owner_impl`, driver_hir_pipeline_lowering.spl
`streaming_ready_flag or streaming_config_gate`) into the streaming lowering.
That lane looks up every source's module name in the registry and found no
`c`.

History: `28dd6f601b7` (2026-11-03) made `unit_lower_v1` return
`stage-lower-hir-gap:split-impl-provider-unverified` before phase 3 unless
`SIMPLE_UNIT_TLDR_STAGE_HIR=1`, so the leaf example never reached HIR. Removing
that workaround in `10a6a9401ba` (2026-11-26) let phase 3 run and exposed this
defect. The first commit where the example failed on this error was not
bisected. (The same removal left two stale expectations in
`test/01_unit/compiler/80.driver/driver_stage_hir_cov_spec.spl`, which still
expect that gap; not changed here.)

Production impact: none observed. `unit_lower_v1` and
`driver_register_tldr_surfaces_v1` have no caller under `src/`; the production
unit child (`SIMPLE_FILE_WORKER_UNIT=1`, streaming parse via `21da6dcb794`)
adds summary surfaces inside the streaming parse
(`driver_source_parse_streaming.spl`, `row_summary` branch). The defect is in
the registration helper, so it is fixed there rather than by weakening the spec.

Unverified sibling observation: the untouched branch that re-registers a
committed registry's surfaces calls `add_surface_canonical_identity` on
surfaces that freezing already marked frozen; `module_surfaces_freeze` rejects
those ("module surface is already frozen", seen during this fix). No passing
example exercises that branch (the `tldr_route_spec` cases that reach it stop
at `parse-failed`, identically on base).

## Fix

When no registry was committed (`not streaming_surface_owner_ready`,
`ctx.module_surfaces` is `None`, sources present), add the parsed modules'
surfaces to the builder with `add_parsed_modules(ctx.modules, ctx.sources)` --
the same derivation the retained HIR path uses (`module_surfaces_from_modules`)
-- before the summaries, and leave
`streaming_surface_owner_ready` unchanged, so phase 3 stays on the retained
lane and lowers `ctx.modules` against the combined registry.

## Specs

- Reproduction: `leaf unit: parsed=1 summaries=2 import_hir_lowered=0 and the leaf lowers`.
- Generalization: `registration on a module-committing parse keeps every parsed surface and the retained lane`
  (same file) -- registry facts after registering summaries over a
  non-streaming parse: parsed surface kept, all three names resolvable, the
  readiness flag not flipped.

Implementation note: a frozen registry's surfaces cannot be re-registered
(`module_surfaces_freeze` rejects an already-frozen surface), so the seed is
built unfrozen through the new `ModuleSurfaceBuilder.add_parsed_modules`
(the body of `module_surfaces_from_modules`, which now calls it).

## Verification (seed `pinned-ff342f3001e9`)

- `unit_lane_tldr_imports_spec.spl`: base 12 total / 11 passed / 1 failed ->
  14 total / 14 passed / 0 failed.
- `tldr_route_spec.spl` (20/13/7), `driver_stage_hir_cov_spec.spl` (25/23/2):
  identical failure sets on base and with the fix (pre-existing, unrelated).
- `unit_offload_classifier_v1_spec.spl`: 9/9 with the fix.
