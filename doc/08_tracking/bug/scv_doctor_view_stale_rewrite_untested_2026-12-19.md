# SCV doctor view-STALE rewrite untested, dead journal STALE branch, and older-op corrupt restore-op case

Date: 2026-12-19
Status: CLOSED (P3)

## Fix

- `src/compiler/80.driver/scv/stabilize.spl`: removed unreachable `journal_row`
  `STALE` branch after fail-closed WAL recovery (`scv_wal_recover` returns only
  `"wal clean\n"` or `"ERROR..."`); `scv_doctor` now emits `"journal  OK\n"` directly.
- `test/02_integration/app/scv_doctor_spec.spl`: added `view  STALE` rewrite test
  (corrupting derived `.scv/meta/workspaces.sdn` on clean WAL, asserting first
  `scv doctor` emits `view  STALE`, `PASS — 8 check(s), 0 failed`, rewrites
  `workspaces.sdn`, and second `scv doctor` emits `view  OK`). Also added
  `${SIMPLE_BINARY:-$REPO/bin/simple}` support and `TMP` cleanup.
- `test/02_integration/app/scv_restore_export_safety_spec.spl`: restored the
  older-op corrupt chunk `restore-op` refusal test (advancing `HEAD_OP` to a
  second healthy snapshot before corrupting `BASE_CHUNK.blob` and verifying
  `restore-op "$BASE_OP"` fails closed with `ERROR corrupt chunk` without moving
  `HEAD_OP` or modifying working files).

## Verification (`SEED_TIP --mode=interpreter`)

- `test/02_integration/app/scv_doctor_spec.spl`: 5/5 PASS (`outcome=OK`)
- `test/02_integration/app/scv_restore_export_safety_spec.spl`: 6/6 PASS (`outcome=OK`)
