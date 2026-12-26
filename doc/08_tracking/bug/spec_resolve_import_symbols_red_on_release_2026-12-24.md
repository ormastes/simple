# Spec red on release: resolve_import_symbols_spec 32 of 38

**Status:** FIXED (P2)

test/01_unit/compiler/hir/resolve_import_symbols_spec.spl passes 32 of 38 cases on release. First red case: 'fails closed when a plain facade export has two sibling owners', with 'semantic: called unwrap_err on Ok'; then 'uses generated facade provenance when sibling owners are ambiguous' with 'undefined field owner_module: cannot access field on value of type nil'. An older row, resolve_import_symbols_spec_field_and_wiring_repair_2026-07-29, is about the same spec; whether it is the same fault was not checked.

## Evidence

2026-12-24: release fd0a9f8992f, seed runs the compiler source: executed 38, passed 32, failed 6.

Found while the 48 specs that name a warning code were run for the lowering.warnings list; red with the same numbers with and without that change, so not caused by it. No cause located; the file named is the spec.

## Resolution (2026-12-26, rel100-lane-c29)

- **Root causes fixed:**
  1. **Compiler bug (`src/compiler/20.hir/hir_lowering/module_surface_selected_exports_v1.spl`):** Tier-4 bare-export sibling lookup (`selected_candidates_into_v1` and `module_surface_selected_export_hop_v1`) only searched `module_surface_package_name(surface)` and missed a file facade's same-named sibling directory (e.g. `tree/io.spl` -> `tree/io/ops.spl`). Added nested child-directory lookup preferring `surface.canonical_name` for non-`__init__` file facades while preserving parent-sibling fallback for ordinary modules.
  2. **Stale pre-`selected_exports_v1` expectations (`test/01_unit/compiler/hir/resolve_import_symbols_spec.spl`):** Updated the 2 ambiguous-sibling examples and 2 `# Re-exported from ...` comment-hint examples to assert the canonical typed `selected_exports_v1` fail-closed contract (`ModuleSurfaceExportSelectionStateV1.Ambiguous`, `semantic_cacheable == false`, absent from `export_origins`, and comments never supplying frozen route authority).
  3. **Fixture package isolation (`test/01_unit/compiler/hir/resolve_import_symbols_spec.spl`):** Moved the consumer in `keeps a complete module alias when that module exists` to `alias_caller.consumer` so directory-package sibling sharing (`resolve_package_sibling_symbols`) does not independently prebind `alias.provider.orig`.
- **Verification (`--mode=interpreter`, linux_x86_64, base `a8176593e32f83f08880309a62eaeb625ac4c06b`, seed sha256 `448cdc015a510559143c5cf2b158169f9565f58f58348996dc62a5721fe2f4e4`):**
  - `test/01_unit/compiler/hir/resolve_import_symbols_spec.spl`: 38/38 PASS
  - `test/01_unit/compiler/hir/bare_facade_export_sibling_lookup_spec.spl`: 7/7 PASS
  - `test/01_unit/compiler/hir/module_surface_selected_exports_v1_spec.spl`: 15/15 PASS
  - `test/01_unit/compiler/hir/export_origin_explicit_comment_spec.spl`: 8/8 PASS
