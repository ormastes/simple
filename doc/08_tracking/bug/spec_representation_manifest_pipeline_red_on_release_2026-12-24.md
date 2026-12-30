# Spec red on release: representation_manifest_pipeline_spec 6 of 10

**Status:** FIXED (P2)

test/02_integration/compiler/representation_manifest_pipeline_spec.spl passes 6 of 10 cases on release. First red case: 'binds a valid source attribute to its parsed declaration and critical HIR receipt', with 'expected 1 to equal 0'.

## Evidence

2026-12-24: release fd0a9f8992f, seed runs the compiler source: executed 10, passed 6, failed 4.

Found while the 48 specs that name a warning code were run for the lowering.warnings list; red with the same numbers with and without that change, so not caused by it. No cause located; the file named is the spec.

## Resolution (2026-12-26, rel100-lane-c29)

- **Root causes:**
  1. `src/compiler/10.frontend/desugar/desugar_async.spl` omitted `representation_declarations: module.representation_declarations` when rebuilding `ParserModule`, silently dropping all parsed `@representation_boundary` metadata to `[]` and breaking positional field order.
  2. `src/compiler/20.hir/hir_lowering/_Items/module_declarations_bootstrap.spl` defined module classes, structs, enums, functions, and impl methods with `Span.empty()` (`0..0`) instead of their real parser spans, causing `representation_bind_hir_v1` to fail exact symbol/span binding (`E-MC-REP-001` / `E-MC-REP-002`).
  3. `lower_representation_fixture_v1` in `test/02_integration/compiler/representation_manifest_pipeline_spec.spl` passed a mismatched `module_name` to `parse_full_frontend` while lowering with `HirLowering.with_filename(path)`, failing `parsed_module_matches_owner_v1`.
- **Verification (`--mode=interpreter`, linux_x86_64, base `a8176593e32f83f08880309a62eaeb625ac4c06b`, seed sha256 `448cdc015a510559143c5cf2b158169f9565f58f58348996dc62a5721fe2f4e4`):**
  - `test/02_integration/compiler/representation_manifest_pipeline_spec.spl`: 10/10 PASS
  - `test/03_system/compiler/representation_manifest_spec.spl`: 16/16 PASS
