# Spec red on release: representation_manifest_spec 6 of 16

**Status:** OPEN (P2)

test/03_system/compiler/representation_manifest_spec.spl passes 6 of 16 cases on release. First red case: 'retains the real source declaration at its owning identity', with 'expected 1 to equal 0'.

## Evidence

2026-12-24: release fd0a9f8992f, seed runs the compiler source: executed 16, passed 6, failed 10.

Found while the 48 specs that name a warning code were run for the lowering.warnings list; red with the same numbers with and without that change, so not caused by it. No cause located; the file named is the spec.
