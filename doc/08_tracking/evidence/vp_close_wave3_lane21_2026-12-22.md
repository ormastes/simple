# Wave 3 Lane 21 — `scv_identity_no_writer_lock_2026-12-22`

- **Date:** 2026-12-22
- **Environment:** `linux_aarch64`
- **Fix commit:** `f95f3d891de9968bfa8cf82d21bb5c5654ba3585`
- **Scope:** `common`, `toolchain.scv`, `implementation`, `reviewed`

## Root Cause
`src/compiler/80.driver/scv/identity.spl` and `src/compiler/80.driver/scv/identity_corrections.spl` read, updated, and wrote `file_identity_seq`, `file_identity.sdn`, `identity_edges.sdn`, and `identity_corrections.sdn` without an exclusive writer lock. Concurrent writer processes could reserve duplicate `file_<n>` IDs, pick duplicate correction sequence numbers, or lose rows on whole-file rewrite.

## Fix Summary
- `src/compiler/80.driver/scv/identity.spl`:
  - Imported `file_lock`, `file_unlock` from `std.nogc_sync_mut.io.file_ops`.
  - Added `scv_identity_lock_path(root)` (`<meta>/identity.lock`), `scv_identity_lock_acquire(root)` (30s exclusive lock, creates meta dir), and `scv_identity_lock_release(handle)`.
  - Serialized all public mutating entrypoints (`scv_identity_allocate_with_origin`, `scv_identity_split_rows`, `scv_identity_record_move`, `scv_identity_record_copy`, `scv_identity_record_delete`) with fail-closed refusal (`""`/`[]`) on lock failure and guaranteed release on every return path.
  - Exported `scv_identity_split_rows_unlocked` so callers already holding `identity.lock` avoid nested self-deadlock.
- `src/compiler/80.driver/scv/identity_corrections.spl`:
  - Wrapped `scv_identity_correct_link`, `scv_identity_correct_unlink`, `scv_identity_correct_split`, and `scv_identity_correct_merge` around `_scv_identity_correct_*_unlocked` helpers so the single writer lock is held across read-check-write-edge-log and always released on every return path; split calls `scv_identity_split_rows_unlocked`.
  - Preserved all 5 pre-existing NUL bytes inside `\x00keep` sentinels.
- `config/build/carbon_lib_packs.sdn`: bumped `compiler_driver` `1.40.0 -> 1.41.0` for the new exports and resealed (`xxh3_a855ab47b59d47dd`).
- `test/01_unit/compiler/driver/scv_identity_writer_lock_repro_spec.spl`: spawns two real concurrent child processes each allocating 8 distinct paths (16 total) against the same SCV repo simultaneously; verifies both exit 0, zero allocation failures, all 16 rows survive, all 16 IDs are unique, and every path resolves to its live ID.
- `test/01_unit/compiler/driver/scv_identity_writer_lock_prevention_spec.spl`: verifies lock acquire/release across every mutating operation without deadlock and keeps lock guards wired across `identity.spl` and `identity_corrections.spl`.

## Verification
- Live 2-process `file_lock` mutual-exclusion probe on Rust seed: holder acquired `fd=4`, waiter blocked full 1s timeout and returned `-1`.
- `test/01_unit/compiler/driver/scv_identity_writer_lock_repro_spec.spl`: `1/1 PASS` (2 concurrent processes, 16 unique IDs, 16 surviving rows)
- `test/01_unit/compiler/driver/scv_identity_writer_lock_prevention_spec.spl`: `2/2 PASS`
- `test/01_unit/compiler/driver/scv_identity_split_live_path_prevention_spec.spl`: `2/2 PASS`
- `test/02_integration/app/scv_identity_corrections_spec.spl`: `7/7 PASS`
- `sh scripts/build/build-carbon-libs.shs --check-versions --base c8350b708a6e64a6acf241b8e38557649d7ad081`: `PASS — 16 pack(s) verified (rebuild=1 relink_only=0, 0 cycles, versions valid)`
