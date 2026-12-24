# Spec red on release: resolve_import_symbols_spec 32 of 38

**Status:** OPEN (P2)

test/01_unit/compiler/hir/resolve_import_symbols_spec.spl passes 32 of 38 cases on release. First red case: 'fails closed when a plain facade export has two sibling owners', with 'semantic: called unwrap_err on Ok'; then 'uses generated facade provenance when sibling owners are ambiguous' with 'undefined field owner_module: cannot access field on value of type nil'. An older row, resolve_import_symbols_spec_field_and_wiring_repair_2026-07-29, is about the same spec; whether it is the same fault was not checked.

## Evidence

2026-12-24: release fd0a9f8992f, seed runs the compiler source: executed 38, passed 32, failed 6.

Found while the 48 specs that name a warning code were run for the lowering.warnings list; red with the same numbers with and without that change, so not caused by it. No cause located; the file named is the spec.
