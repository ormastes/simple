# Windows W3-4 Bcrypt & Credential Verification Evidence (2026-12-18)

- **Lane:** `Win W3-4 Bcrypt & Creds`
- **Host / Environment:** `windows_x86_64`
- **Base Commit (`origin/release/1.0.0`):** `b8fc4f00fcc413ededce6a8d0d3241a465e7f13a`
- **Worktree:** `C:\dev\wt-w3-bcrypt-creds` (branch `work/rel100-w3-bcrypt-creds-20261218`)
- **Runner Binary:** `C:\dev\simple\src\compiler_rust\target\bootstrap\simple.exe` (`sha256:f9e2a738355ca9ee96f1258f79bc14e3dd7f00a6b8c2a263c7e11f3269fe6273`) with `SIMPLE_LIB=C:\dev\wt-w3-bcrypt-creds\src`, `--mode=interpreter`

---

## 1. Windows x86_64 Spec Run Matrix (25 Specs, 108/108 Passed After Fix)

### 1.1 Assigned Bug `1316` & Test Runner Verdict Specs

| Spec | Outcome | Executed / Passed / Failed | Notes |
|---|---|---|---|
| `test/01_unit/lib/terminal/credential_kdf_multi_derivation_spec.spl` | `OK` | `3 / 3 / 0` | 6 cost-4 derivations, elapsed `5m59s`, `rc=0` |
| `test/01_unit/app/test_runner_new/bounded_run_classification_spec.spl` | `OK` | `8 / 8 / 0` | `rc=0` |

### 1.2 All Remaining `test/01_unit/lib/terminal/credential_*_spec.spl` Specs

| Spec | Outcome | Executed / Passed / Failed | Notes |
|---|---|---|---|
| `test/01_unit/lib/terminal/credential_config_upgrade_on_write_spec.spl` | `OK` | `5 / 5 / 0` | `5886 ms`, `rc=0` |
| `test/01_unit/lib/terminal/credential_hardening_provider_rotation_spec.spl` | `OK` | `5 / 5 / 0` | `13144 ms`, `rc=0`; symlink-refusal RUN + live `windows.credman` (`CredWriteW`/`CredReadW`/`CredDeleteW`) PASS |
| `test/01_unit/lib/terminal/credential_kdf_passphrase_distinct_spec.spl` | `OK` | `1 / 1 / 0` | `126365 ms`, `rc=0` |
| `test/01_unit/lib/terminal/credential_kdf_v2_to_v3_rotation_spec.spl` | `OK` | `1 / 1 / 0` | `58136 ms`, `rc=0` |
| `test/01_unit/lib/terminal/credential_key_file_format_spec.spl` | `OK` | `15 / 15 / 0` | `4022 ms`, `rc=0` |
| `test/01_unit/lib/terminal/credential_key_full_width_spec.spl` | `OK` | `1 / 1 / 0` | `57161 ms`, `rc=0` |
| `test/01_unit/lib/terminal/credential_rotate_partial_failure_spec.spl` | `OK` (after fix) | `1 / 1 / 0` | Initial `0/1` (`rc=1`, `8648 ms`) fixed via Windows DACL fault injection (`owner_only_acl_apply_mask_v1`), re-run `1/1` PASS (`rc=0`) |
| `test/01_unit/lib/terminal/credential_rotation_pending_spec.spl` | `OK` | `2 / 2 / 0` | `3427 ms`, `rc=0` |
| `test/01_unit/lib/terminal/credential_store_aead_v3_spec.spl` | `OK` | `4 / 4 / 0` | `3976 ms`, `rc=0` |
| `test/01_unit/lib/terminal/credential_store_cbc_migration_spec.spl` | `OK` | `8 / 8 / 0` | `4177 ms`, `rc=0` |
| `test/01_unit/lib/terminal/credential_upgrade_persist_spec.spl` | `OK` | `13 / 13 / 0` | `4810 ms`, `rc=0` |

### 1.3 All `test/01_unit/lib/crypto/*bcrypt*_spec.spl` Specs

| Spec | Outcome | Executed / Passed / Failed | Notes |
|---|---|---|---|
| `test/01_unit/lib/crypto/bcrypt_kat_spec.spl` | `OK` | `12 / 12 / 0` | `290638 ms`, `rc=0` |
| `test/01_unit/lib/crypto/std_bcrypt_kat_72_byte_cap_spec.spl` | `OK` | `1 / 1 / 0` | `186777 ms`, `rc=0` |
| `test/01_unit/lib/crypto/std_bcrypt_kat_second_salt_spec.spl` | `OK` | `1 / 1 / 0` | `90240 ms`, `rc=0` |
| `test/01_unit/lib/crypto/std_bcrypt_kat_utf8_spec.spl` | `OK` | `2 / 2 / 0` | `128423 ms`, `rc=0` |
| `test/01_unit/lib/crypto/std_bcrypt_kat_vectors_spec.spl` | `OK` | `2 / 2 / 0` | `87368 ms`, `rc=0` |
| `test/01_unit/lib/crypto/std_bcrypt_utf8_bytes_spec.spl` | `OK` | `5 / 5 / 0` | `2734 ms`, `rc=0` |
| `test/01_unit/lib/crypto/std_bcrypt_verify_compare_spec.spl` | `OK` | `4 / 4 / 0` | `88594 ms`, `rc=0` |
| `test/01_unit/lib/crypto/std_bcrypt_verify_cost_field_spec.spl` | `OK` | `4 / 4 / 0` | `2867 ms`, `rc=0` |
| `test/01_unit/lib/crypto/std_bcrypt_verify_prefix_spec.spl` | `OK` | `3 / 3 / 0` | `87961 ms`, `rc=0` |

### 1.4 Related `test/01_unit/lib/security/` Credential Specs

| Spec | Outcome | Executed / Passed / Failed | Notes |
|---|---|---|---|
| `test/01_unit/lib/security/credential_store_apply_derive_spec.spl` | `OK` | `4 / 4 / 0` | `3070 ms`, `rc=0` |
| `test/01_unit/lib/security/phase1_vault_provider_broker_spec.spl` | `OK` | `5 / 5 / 0` | `15876 ms`, `rc=0` |
| `test/01_unit/lib/security/phase4_bsd_simpleos_policy_caret_spec.spl` | `OK` | `3 / 3 / 0` | `7390 ms`, `rc=0` |

---

## 2. Diagnosis & Fix Landed

- **Reproduced failure:** `test/01_unit/lib/terminal/credential_rotate_partial_failure_spec.spl` failed `0/1` (`rc=1`) on `windows_x86_64`.
- **Root cause:** The test's fault injection used `rt_package_chmod(dir_b, 0o555)` to make `dir_b` non-writable so the second atomic temp-and-rename write would fail. On Windows, `_chmod` does not block file creation inside a directory, so `credential_rotate_random_key` succeeded instead of failing at `cfg_b`.
- **Fix:** Updated `test/01_unit/lib/terminal/credential_rotate_partial_failure_spec.spl` to apply `owner_only_acl_apply_mask_v1(dir_b, OWNER_ONLY_READ_EXECUTE, OWNER_ONLY_INHERIT_ALL)` when `is_windows()` (and restore `OWNER_ONLY_GENERIC_ALL` before setup/resume), matching `credential_upgrade_persist_spec.spl`. Re-ran `credential_rotate_partial_failure_spec.spl` after the edit -> `1/1` PASS (`outcome=OK`, `rc=0`).
- **Source libraries (`src/lib/common/bcrypt/`, `src/lib/nogc_sync_mut/terminal/credential/`):** No `.length()` dispatch bug, `$2b$` prefix defect, or Windows ACL/CredMan runtime failure reproduced.

---

## 3. Tracking v2 §9 Closure Assessment

### TODO `1316` (`credential_kdf_multi_derivation_spec_aborts_runner_2026-08-08`) — `closable: NO`

- **Recorded Windows receipts in `doc/08_tracking/bug/db/credential_kdf_multi_derivation_spec_aborts_runner_2026-08-08.sdn`:**
  - `seed_multi_kdf` -> `rcpt_win_w3_4_kdf_20261218`: `pass`, `executed_count: 3`, `environment_id: windows_x86_64`, `execution_mode: interpreter`, `backend: interpreter`, `stage: seed`, `source_sha: b8fc4f00fcc413ededce6a8d0d3241a465e7f13a`, `artifact_digest: f9e2a738355ca9ee96f1258f79bc14e3dd7f00a6b8c2a263c7e11f3269fe6273`, `evidence_ref: doc/08_tracking/evidence/win_w3_bcrypt_creds_2026-12-18.md`, `recorded_at: 2026-12-18`.
  - `bounded_run_verdict` -> `rcpt_win_w3_4_bnd_20261218`: `pass`, `executed_count: 8`, `environment_id: windows_x86_64`, `execution_mode: interpreter`, `backend: interpreter`, `stage: seed`, `source_sha: b8fc4f00fcc413ededce6a8d0d3241a465e7f13a`, `artifact_digest: f9e2a738355ca9ee96f1258f79bc14e3dd7f00a6b8c2a263c7e11f3269fe6273`, `evidence_ref: doc/08_tracking/evidence/win_w3_bcrypt_creds_2026-12-18.md`, `recorded_at: 2026-12-18`.
  - `native_runner_multi_kdf` -> `rcpt_win_w3_4_native_pending_20261218`: `not_run`, `executed_count: 0`, `environment_id: windows_x86_64`, `execution_mode: native`, `backend: llvm`, `stage: stage4`, `source_sha: b8fc4f00fcc413ededce6a8d0d3241a465e7f13a`, `artifact_digest: `, `evidence_ref: doc/08_tracking/evidence/win_w3_bcrypt_creds_2026-12-18.md`, `recorded_at: 2026-12-18`.
- **Remaining blocker:** `blk_p2w6_b7_native_test_cli` — `1316` is seed-interpreter-verified only (`native_runner_multi_kdf` remains `not_run` awaiting Stage-4 native `test` CLI and native KDF memory bound). Bug status remains `verification_pending`.

### TODO `965` (`credential_storage_hardening_2026-09-29.md`) — `closable: NO`

- **Windows native & interpreter passes recorded:**
  - Live Windows Credential Manager (`windows.credman` via `advapi32.dll` `CredWriteW`/`CredReadW`/`CredDeleteW`/`CredFree`) round-trip, overwrite, delete, invalid key rejection, and `:` target separator rejection (`credential_hardening_provider_rotation_spec.spl`: 5/5 PASS with real `rt_package_create_symlink` refusal).
  - Windows owner-only DACL checks, narrowing, and rotation fault-injection (`credential_upgrade_persist_spec.spl` 13/13 PASS; `credential_rotate_partial_failure_spec.spl` 1/1 PASS after DACL fix).
  - All 12 `test/01_unit/lib/terminal/credential_*_spec.spl` specs (59/59 PASS), all 9 `test/01_unit/lib/crypto/*bcrypt*_spec.spl` specs (37/37 PASS), and 3 `test/01_unit/lib/security/` specs (12/12 PASS).
- **Remaining open acceptance items:**
  - Live macOS Keychain (`security -i`) host verification receipt.
  - Live Linux Secret Service (`secret-tool` + D-Bus session) host verification receipt.
  - Live FreeBSD (and separate OpenBSD/NetBSD if claimed) Secret Service / host verification receipt.
  - Independent security review.
  - Stage-4 native binary verification receipt (`primary` `execution=native` selector).
