# Wave S2 Evidence: Tracking Single-Shard Path & Malformed `bug_blockers` Repair (2026-12-22)

- **Branch:** `work/rel100-carbon-wave-s2-tracking-shard-dir-and-malformed-sdn-20261222`
- **Base commit (`S_BASE`):** `f9cad8f87e6452e170d8f3ae1db2c0830dd396a1`
- **Commit 1 (`FIX_SHA`):** `05000e87d22ab4b9c9dc8af344e326c35e47fb24`
- **Bootstrap seed:** `<wave-s-base-seed>` (`sha256: b971462491a23d668f82529274bed61f1fa738cad10d7ef8bcfbb326270668d5`)
- **Host:** `linux_aarch64` (NVIDIA GB10 GPU)

## 1. Commit 1 — Single-Shard `--db .../db/<id>.sdn` Fix

### Changes
- `src/lib/nogc_sync_mut/database/bug.spl`:
  - Added `_bug_is_single_shard_path(path)` detecting parent directory `"db"`, filename ending in `".sdn"`, and filename != `"bug_db.sdn"`.
  - Updated `bug_shard_dir(path)` to return the parent `.../db` directory for single-shard paths instead of doubling `.../db/db`, while keeping legacy `.../bug_db.sdn` -> `.../db` unchanged.
  - Added `_bug_single_shard_observed(db, path)` so `load_bug_database_checked` and `merge_bug_database_shards_checked` validate and load ONLY the targeted shard (with snapshot retention for safe optimistic-concurrency publishing) without scanning sibling shards in `doc/08_tracking/bug/db/`.
  - Updated `BugDatabase.update_bug` so moving a row between `bugs_active` and `bugs` when the target table is absent (common when loading a single active/closed shard directly) creates the missing target table with `current_table.columns` and preserves opaque fields.
- `src/app/tracking/cli_verify_close.spl`:
  - Updated `dry_run_plan` formatting so when `--db` points directly at the shard file, it reports `shard <shard_file> (+ .csm)` instead of falsely stating the shard itself stays byte-identical.
- `test/01_unit/lib/database/bug_db_shards_spec.spl`:
  - Added 3 unit tests covering `bug_shard_dir` single-shard mapping, single-shard load+save round-trip (with an untouched sibling and an unreadable/corrupt sibling, asserting no `db/db/` creation), and rejection of a single shard whose row id does not match its filename stem.

### Test Results (`<wave-s-base-seed> test --no-db --mode=interpreter`)
- `test/01_unit/lib/database/bug_db_shards_spec.spl`: `outcome=OK`, `9 total, 9 passed, 0 failed`
- `test/01_unit/lib/database/bug_db_shards_async_spec.spl`: `outcome=OK`, `4 total, 4 passed, 0 failed`
- `test/01_unit/lib/database/tracking_policy_v2_spec.spl`: `outcome=OK`, `14 total, 14 passed, 0 failed`
- `test/01_unit/app/bug_resolve/bug_close_gate_spec.spl`: `outcome=OK`, `6 total, 6 passed, 0 failed`
- `test/02_integration/app/bug_closure_wiring_spec.spl`: `outcome=OK`, `10 total, 10 passed, 0 failed`

## 2. Commit 2 — Repair Malformed `bug_blockers` Table

- **File:** `doc/08_tracking/bug/db/interpreter_copyout_specs_near_6gb_2026-12-15.sdn`
- **Issue:** `bug_blockers` had a non-canonical 8-column header (`bug_id, blocker_id, kind, summary, owner_ref, status, evidence_ref, created_at`) instead of the canonical 6-column schema.
- **Fix:** Normalized `bug_blockers` to `bug_id, blocker_id, kind, target_ref, resume_condition, recorded_at`, mapping `owner_ref` -> `target_ref`, `created_at` -> `recorded_at`, and preserving `status`, `summary`, and `evidence_ref` verbatim inside double-quoted `resume_condition`.
- **Reseal:** Replaced `interpreter_copyout_specs_near_6gb_2026-12-15.xxh3_90712bf0c41e3b78.csm` with `interpreter_copyout_specs_near_6gb_2026-12-15.xxh3_d46b2e857a108413.csm` via `scripts/check/reseal-sdn-crc32.shs`.
- **Verification:**
  - `sh scripts/check/check-bug-db-table-shape.shs --baseline /dev/null doc/08_tracking/bug/db/interpreter_copyout_specs_near_6gb_2026-12-15.sdn`:
    `PASS — 14 row(s) checked across 11 table(s), 0 malformed (0 baselined)`
  - `SIMPLE_LIB=src <wave-s-base-seed> src/app/tracking/main.spl show bug interpreter_copyout_specs_near_6gb_2026-12-15 --db doc/08_tracking/bug/db/interpreter_copyout_specs_near_6gb_2026-12-15.sdn`:
    `SHOW_EXIT=0`, canonical 6-column `blockers` rendered cleanly.
  - `SIMPLE_LIB=src <wave-s-base-seed> src/app/tracking/main.spl close bug interpreter_copyout_specs_near_6gb_2026-12-15 --db doc/08_tracking/bug/db/interpreter_copyout_specs_near_6gb_2026-12-15.sdn --dry-run`:
    `CLOSE_EXIT=1`, `verdict: refused_contradictory_failure`, `missing_criteria: crit_mut_param_copyout_s2`, `dry_run_plan: shard doc/08_tracking/bug/db/interpreter_copyout_specs_near_6gb_2026-12-15.sdn (+ .csm)` (no schema error, no `db/db/` doubling; honest refusal due to existing fail receipt `c1_20261219_s2_direct_run_fail`).
