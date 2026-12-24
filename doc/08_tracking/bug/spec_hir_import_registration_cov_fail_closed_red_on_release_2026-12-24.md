# Spec red on release: hir_import_registration_cov_fail_closed_spec 37 of 38

**Status:** OPEN (P2)

test/01_unit/compiler/20.hir/hir_import_registration_cov_fail_closed_spec.spl passes 37 of 38 cases on release. Red case: 'does not memoize a miss the walk could not complete', with 'expected 1 to equal 0' twice.

## Evidence

2026-12-24: release fd0a9f8992f, seed runs the compiler source: executed 38, passed 37, failed 1.

Found while the 48 specs that name a warning code were run for the lowering.warnings list; red with the same numbers with and without that change, so not caused by it. No cause located; the file named is the spec.
