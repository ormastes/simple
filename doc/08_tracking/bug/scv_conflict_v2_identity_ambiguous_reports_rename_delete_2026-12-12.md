# scv conflict_v2 spec gets entity_rename_delete where entity_identity_ambiguous is expected

**Status:** CLOSED (P2) — 2026-12-16: `test/02_integration/app/scv_conflict_v2_spec.spl` 4/4 PASS and `test/01_unit/compiler/80.driver/scv/conflict_v2_store_dir_spec.spl` 2/2 PASS on deployed canonical seed `380c1296513` (linux-aarch64).
Date: 2026-12-12

## Symptom

`test/02_integration/app/scv_conflict_v2_spec.spl`: expected conflict kind
`entity_identity_ambiguous`, got `entity_rename_delete`. Reported result 2/4.

## State

Undiagnosed. Reported by the 2026-12-12 release/1.0.0 sweep; not re-run when
filed.
