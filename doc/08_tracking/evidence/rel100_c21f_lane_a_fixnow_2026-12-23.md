# Lane A, "fix now" rows (2026-12-23, linux_aarch64)

Seed interpreter, sha256 471f3e4839dc3f4c6cd32e271480642bdd2d0d8c14df43d1da8a2ea0fa516cab,
`simple test --no-db <spec>`, 4 GB cap, one run at a time.

## native_cache_mir_fingerprint_prerequisite_blocked_2026-08-02

Source 37ecaafffe8774ea2be6a17176feda06561bc2f1. The spec fails on its parent
b797158ff3f (0/1, record log of 2026-12-19 and 2026-12-23) and passes on this commit:

| spec | verdict |
|---|---|
| test/01_unit/compiler/driver/native_cache_mir_fingerprint_prerequisite_spec.spl | outcome=OK executed=1 passed=1 failed=0 |
| test/01_unit/compiler/driver/native_prelower_mir_fingerprint_gate_spec.spl | outcome=OK executed=3 passed=3 failed=0 |
| test/01_unit/compiler/50.mir/mir_canonical_fingerprint_spec.spl | outcome=OK executed=6 passed=6 failed=0 |

Not run: a native build that writes a prelower-v1 entry (blocker blk_native_prelower_store).

## package_sibling_names_visible_without_import_2026-12-23

Scan of the import repair (decision 10): 1,224 pairs of file and name are used and not
imported. 601 of them, in 148 files, name something that a file of the same directory
defines; the other 623 come from elsewhere.
