# Evidence: `scv_object_index_unsealed_accepted_after_seal_delete_2026-12-19`

- **Date:** 2026-12-21
- **Branch:** `work/rel100-fix-scv-object-index-seal-20261221`
- **Base SHA (`origin/release/1.0.0`):** `2be60cc07fb`
- **Fix Commit SHA (`source_sha`):** `182a45afea82c1886dcb23408215ac903fe395b5`
- **Environment:** `linux-aarch64`
- **Runtime:** `/home/yoon/dev/simple/bin/local/simple` (`execution_mode=interpreter`, `backend=rust_seed`, `stage=seed`, **not** stage4 / pure_simple)
- **Seed SHA-256:** `8fa24ec3f70f7103e1b59f238edf6d55e88568f2faa5bcbda5d64ee35d58eb11`

## Root Cause & Fix

`scv_validate_object_index` delegated seal checking solely to `SdnDatabase.load(index_path)` -> `csm_load_body(index_path, raw_content)`. Because `.scv/meta/object_index.sdn` is not listed in `config/check/sdn_seal_policy.sdn`, deleting `.scv/meta/object_index.*.csm` caused `csm_verify` to return `CSM_MISSING`, which `csm_load_body` accepted as an unsealed generic DB. As a result, an unedited index without its sidecar passed `fsck` (`OK checked=1`), and an edited index without its sidecar bypassed fail-closed load rejection and fell through to row validation.

- **`src/compiler/80.driver/scv/integrity.spl` & `src/compiler/80.driver/scv/integrity_object.spl`:** Imported `csm_verify, CSM_OK` from `std.nogc_sync_mut.database.csm_seal` and enforced `if csm_verify(index_path, content).state != CSM_OK: return "bad object index database\n"` directly inside `scv_validate_object_index` (after existing absent-file and empty-file checks, since `scv init` initializes an empty `object_index.sdn` without a sidecar). Verified `scv_rebuild_object_index` (`src/compiler/80.driver/scv/maintenance.spl`) writes via `SdnDatabase.save()`, which always publishes a single `.csm` sidecar.
- **`test/02_integration/app/scv_storage_safety_spec.spl`:**
  - Added `# @timeout_secs 1500` because 16 integration tests take ~877 s on the Rust seed interpreter (exceeding the 900 s default daemon budget).
  - Updated `it "rejects stale object index rows during fsck"` to reseal `.scv/meta/object_index.sdn` via `scripts/check/reseal-sdn-crc32.shs --no-selftest` after editing so it continues exercising row validation (`invalid object index row:`) on a properly-sealed index.
  - Added `it "rejects an object index whose seal sidecar is deleted"` asserting `seals=1` after `db-index`, then deleting `.scv/meta/object_index.*.csm` and verifying `fsck` exits `1` with `bad object index database` for both unedited and edited `object_index.sdn` (never emitting `invalid object index row:`).
- **`config/build/carbon_lib_packs.sdn`:** Bumped `compiler_driver` patch version `1.34.0 -> 1.34.1` (ABI `1.34`, preserving `compiler_hir` `3.0.0`) for the internal `use csm_seal` import digest change and resealed (`xxh3_4bea07661c01199c`).

## Verification Results (`--mode=interpreter`, `MemoryMax=4G`)

| Spec | Result | Count | Duration |
| --- | --- | --- | --- |
| `test/02_integration/app/scv_storage_safety_spec.spl` | PASS (`outcome=OK`, exit `0`) | `16/16` | `876742ms` |
| `test/01_unit/lib/nogc_sync_mut/database/csm_seal_spec.spl` | PASS (`outcome=OK`, exit `0`) | `13/13` | `599ms` |

Note: both runs reported MC/DC `DEGRADED` (`mcdc-unavailable:compiler-lacks-probe-emission`) because `/home/yoon/dev/simple/bin/local/simple` is the Rust bootstrap seed. `scv_storage_safety_spec.spl` ran on base `f451e9b449a` + this exact fix diff (identical to `182a45afea82c1886dcb23408215ac903fe395b5` for all touched files; the subsequent fast-forward merge to `2be60cc07fb` did not overlap `integrity.spl`, `integrity_object.spl`, or `scv_storage_safety_spec.spl`, and only changed `.to_int()` -> `.parse_i64()` in unrelated event-batch helpers in `journal.spl`). `csm_seal_spec.spl` ran on base `970f788a735` + this exact fix diff (no changes to `csm_seal.spl` or `csm_seal_spec.spl` between `970f788a735` and `2be60cc07fb`).

## Red/Green Sabotage Proof

Temporarily changed `if seal_verdict.state != CSM_OK:` to `if false and seal_verdict.state != CSM_OK:` in `src/compiler/80.driver/scv/integrity.spl` (restored via `trap EXIT`) and ran the exact seal-deletion CLI probe:

- **RED (bypassed check):**
  - Unedited, seal deleted: `sabotage_unedited_code=0`, `OK checked=1`
  - Edited, seal deleted: `sabotage_edited_code=1`, `invalid object index row: chunks sha256_d4e4877bac978b7952f0d544fc52ebff5411d351d129f1f056fa43f11da9af2b`
- **GREEN (restored fix):**
  - Unedited, seal deleted: `unedited_code=1`, `ERROR fsck failed`, `bad object index database`
  - Edited, seal deleted: `edited_code=1`, `ERROR fsck failed`, `bad object index database`
  - Edited, resealed (`xxh3_2cde424c8e2b25c9`): `resealed_code=1`, `ERROR fsck failed`, `invalid object index row: chunks sha256_d4e4877bac978b7952f0d544fc52ebff5411d351d129f1f056fa43f11da9af2b`
