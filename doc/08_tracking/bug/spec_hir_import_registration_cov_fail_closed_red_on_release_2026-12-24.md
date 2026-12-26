# Spec red on release: hir_import_registration_cov_fail_closed_spec 37 of 38

**Status:** FIXED (P2)

test/01_unit/compiler/20.hir/hir_import_registration_cov_fail_closed_spec.spl passes 37 of 38 cases on release. Red case: 'does not memoize a miss the walk could not complete', with 'expected 1 to equal 0' twice.

## Evidence

2026-12-24: release fd0a9f8992f, seed runs the compiler source: executed 38, passed 37, failed 1.

Found while the 48 specs that name a warning code were run for the lowering.warnings list; red with the same numbers with and without that change, so not caused by it. No cause located; the file named is the spec.

## Resolution (2026-12-26, rel100-lane-c29)

- **Root cause:** Stale pre-NEGCACHE test expectation. On 2026-12-16 (`stage2_hir_unresolved_reexport_chase_130s_per_module_2026-12-16`), `find_reexport_source` intentionally began recording depth-truncated misses in `reexport_root_memo` alongside `reexport_root_memo_walk_flag_values` so subsequent hits replay `reexport_walk_complete == false` without re-walking the graph (pinned by `test/01_unit/compiler/hir/hir_reexport_truncated_miss_negcache_spec.spl`).
- **Fix:** Updated the depth-truncated example in `test/01_unit/compiler/20.hir/hir_import_registration_cov_fail_closed_spec.spl` to verify the NEGCACHE fail-closed contract (memoized miss, single revalidation, and replayed `reexport_walk_complete == false` on cached hits) and imported `module_surface_export_origin_index_empty`/`put` from `module_surface_types`.
- **Verification (`--mode=interpreter`, linux_x86_64, base `a8176593e32f83f08880309a62eaeb625ac4c06b`, seed sha256 `448cdc015a510559143c5cf2b158169f9565f58f58348996dc62a5721fe2f4e4`):**
  - `test/01_unit/compiler/20.hir/hir_import_registration_cov_fail_closed_spec.spl`: 38/38 PASS
  - `test/01_unit/compiler/hir/hir_reexport_truncated_miss_negcache_spec.spl`: 6/6 PASS
