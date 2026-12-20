# Harden saved credentials across Windows, Linux, macOS and BSD

Status: OPEN. Priority: high. Requested by user on 2026-09-29.
Owner: stdlib security / host credential provider.

Current implementation: `src/lib/nogc_sync_mut/terminal/credential/store.spl`.
The v2 record uses AES-256-CBC with a random IV, but has no authentication tag.
The final decryption key is saved in `~/.simple/credential_key` as encoded key
bytes, protected by file permissions rather than a separate wrapping key.
Encryption therefore does not protect against theft of both config and key.
The module documentation also incorrectly describes the current hex key-file
format as base64. No cross-platform security claim follows from mode 0600.

The user accepts reusing this format for mail now, with these limitations
documented. This TODO does not certify the existing store as hardened.

Required follow-up:

1. Introduce one host credential interface with native providers: Windows
   Credential Manager/DPAPI, macOS Keychain, and Secret Service on supported
   Linux/BSD installations. Keep platform dispatch out of app code.
2. Protect the encryption key through those providers. Define a headless
   encrypted-vault option with an independently supplied unlock secret; do not
   store the unlock secret alongside the ciphertext. Fail closed if unavailable.
3. Introduce a versioned authenticated-encryption format using a reviewed AEAD
   implementation, binding account/server/protocol identity as associated data.
   Reject tampering and truncation before returning plaintext; do not invent a
   cipher, MAC, nonce scheme, or password KDF.
4. Migrate legacy records explicitly and atomically, retaining recovery until
   read-back succeeds. Never overwrite an existing key or silently downgrade.
5. Verify Windows ACLs and POSIX permissions, parent directories, symlink
   handling, atomic replacement, concurrent updates, key rotation and backup.
6. Minimize plaintext lifetime and prevent argv/log/error/trace disclosure.

Acceptance: independent review plus native Windows/macOS/Linux/FreeBSD tests;
headless locked/unavailable-store cases; wrong-key, modified-IV/ciphertext/tag,
truncation, cross-account substitution, migration interruption, rotation and
permission checks. Other BSDs require their own evidence, not FreeBSD inference.

## Update 2026-12-07 (Goal Lane B / TODO #965)

- **Implemented in `src/lib/nogc_sync_mut/terminal/credential/store.spl` (and facade re-exports in `nogc_async_mut`, `gc_async_mut`, `gc_sync_mut`)**:
  - Added versioned authenticated encryption (`encrypted:v3:<24-hex-nonce><hex-ct><32-hex-tag>`) backed by the in-tree reviewed `std.common.crypto.chacha20_poly1305` (`chacha20_poly1305_seal`/`open`) with explicit domain+context AAD (`simple-credential-store/chacha20-poly1305/v3|<aad_context>`) via `credential_encrypt_v3`, `credential_decrypt_for`, `credential_resolve_for`, `credential_needs_aead_upgrade`, and `credential_upgrade_record_v3`.
  - Added volatile zeroization of transient key/plaintext `[u8]` buffers via `secure_zero_u8_slots`.
  - Added no-follow regular-file enforcement (`file_is_regular_no_follow`) in `credential_load_key` and `credential_key_generate` so symlinked key targets are refused.
  - Fixed stale docstrings in `store.spl` and `__init__.spl` (key file is hex `v2:<hex_salt>:<hex_key>`, not base64).
  - Fixed `_tmp_dir()` in `test/01_unit/lib/terminal/credential_config_upgrade_on_write_spec.spl` (use `get_temp_dir()` instead of `env_get("TEMP") ?? ...` which returned `""` on Linux).
- **Verified (seed interpreter, ARM64 Linux)**:
  - `test/01_unit/lib/terminal/credential_store_aead_v3_spec.spl`: 4/4 PASS (v3 round-trip + random nonce, cross-account/server AAD substitution rejection, wrong-key/truncation/tamper rejection, v1/v2 -> v3 upgrade, symlink refusal).
  - `test/01_unit/lib/terminal/credential_store_cbc_migration_spec.spl`: 8/8 PASS.
  - `test/01_unit/lib/terminal/credential_upgrade_persist_spec.spl`: 13/13 PASS.
  - `test/01_unit/lib/terminal/credential_config_upgrade_on_write_spec.spl`: 5/5 PASS.
  - `test/01_unit/lib/terminal/credential_key_file_format_spec.spl`: 12/12 PASS.
  - `test/01_unit/lib/terminal/credential_key_full_width_spec.spl`: 1/1 PASS.
  - `test/01_unit/lib/security/credential_store_apply_derive_spec.spl`: 4/4 PASS.
  - `test/01_unit/lib/security/phase1_vault_provider_broker_spec.spl`: 5/5 PASS.
  - `test/01_unit/lib/security/phase4_bsd_simpleos_policy_caret_spec.spl`: 3/3 PASS.
- **Remaining for full cross-platform closure (keeps TODO #965 open)**:
  - Live OS native keystore provider dispatch (Windows DPAPI/Credential Manager, macOS Keychain, Linux/FreeBSD/OpenBSD/NetBSD Secret Service / native IPC) wiring into `terminal/credential` and native multi-OS host test receipts (`Windows`, `macOS`, `FreeBSD` live guests/runners).

## Update 2026-12-09 (Wave 6 / TODO #965)

- Added `src/lib/nogc_sync_mut/terminal/credential/provider.spl` (and facade re-exports in `nogc_async_mut`, `gc_async_mut`, `gc_sync_mut` + `__init__.spl`):
  - Platform-dispatched host credential provider interface (`CredentialProviderKind`, `HostCredentialProviderConfig`, `detect_host_credential_provider`, `credential_provider_available`, `host_credential_store_key_hex`, `host_credential_load_key_hex`) supporting Linux/BSD Secret Service (`secret-tool`, stdin-only), macOS Keychain (`security -i`, stdin-only), Windows Credential Manager fail-closed guard, `ProtectedKeyFile` (mode `0600`, symlink-refused), and `HeadlessCredentialVault`.
  - `HeadlessCredentialVault` backed by `VaultStoreV1` (Argon2id + ChaCha20-Poly1305) with an independently supplied unlock secret (never stored alongside ciphertext), fail-closed locked state, volatile zeroization on `lock()`, and v3 AAD-bound credential encryption/decryption.
- Hardened `src/lib/nogc_sync_mut/terminal/credential/store.spl`:
  - Added volatile zeroization of `ikm` and `okm` buffers in `credential_derive_key`.
  - Added `credential_verify_key_permissions`, `credential_upgrade_file_v3` (atomic v1/v2 -> v3 AEAD file migration preserving comments/mode), and `credential_rotate_key` / `credential_rotate_random_key` (0600 backup recovery, round-trip verification before atomic swap, symlink refusal).
- Verified (`--mode=interpreter`): `credential_hardening_provider_rotation_spec.spl` (3/3), `credential_store_aead_v3_spec.spl` (4/4), `credential_store_cbc_migration_spec.spl` (8/8), `credential_upgrade_persist_spec.spl` (13/13), `credential_config_upgrade_on_write_spec.spl` (5/5), `credential_key_file_format_spec.spl` (12/12).
- Remaining for full closure: live multi-OS host receipts (Windows CredMan/DPAPI, macOS Keychain, Linux/BSD interactive Secret Service).

## Update 2026-12-12 (PRs #16282 and #16397 / TODO #965)

- Fixed the Windows symlink fixtures to create a real link with
  `rt_package_create_symlink` before asserting no-follow refusal. The previous
  Git Bash `ln -s` path could create a regular-file copy, so it did not exercise
  the production check.
- PR #16282 (merge `0467a2603610`): `ProtectedKeyFile` passed 5/5 on the Windows
  seed, with the symlink-refusal assertions run rather than skipped.
- PR #16397 (merge `f3f83c6e81ab`): `credential_store_aead_v3_spec` improved
  from 3/4 to 4/4; key-file format passed 12/12, full-width key 1/1 and CBC
  migration 8/8. Configuration-upgrade, provider-rotation and upgrade-persist
  suites were not rerun in that PR.
- TODO #965 stays open: live multi-OS host receipts for Windows
  CredMan/DPAPI, macOS Keychain and Linux/BSD Secret Service remain required.

## Update 2026-12-18 (Lane W3-4 / TODO #965, Windows x86_64)

- **Environment & Binary:** `windows_x86_64`, commit `b8fc4f00fcc413ededce6a8d0d3241a465e7f13a` (`origin/release/1.0.0`), `C:\dev\simple\src\compiler_rust\target\bootstrap\simple.exe` (`sha256:f9e2a738355ca9ee96f1258f79bc14e3dd7f00a6b8c2a263c7e11f3269fe6273`, `--mode=interpreter` with `SIMPLE_LIB=C:\dev\wt-w3-bcrypt-creds\src`).
- **Passed on Windows x86_64:**
  - Live Windows Credential Manager (`windows.credman` via `advapi32.dll` `CredWriteW`/`CredReadW`/`CredDeleteW`/`CredFree`), Windows owner-only DACL checks/narrowing (`owner_only_acl_v1`), real symlink creation/refusal (`rt_package_create_symlink`), `HeadlessCredentialVault`, and key rotation (`credential_hardening_provider_rotation_spec.spl`: 5/5 PASS; symlink-refusal assertions RUN).
  - Fixed Windows directory fault-injection in `test/01_unit/lib/terminal/credential_rotate_partial_failure_spec.spl`: `rt_package_chmod(dir_b, 0o555)` is a no-op on Windows directories; added `owner_only_acl_apply_mask_v1(dir_b, OWNER_ONLY_READ_EXECUTE, OWNER_ONLY_INHERIT_ALL)` / `OWNER_ONLY_GENERIC_ALL` under `if is_windows():` (matching `credential_upgrade_persist_spec.spl`), advancing it from 0/1 FAIL to 1/1 PASS.
  - All 12 `test/01_unit/lib/terminal/credential_*_spec.spl` specs (59/59 examples PASS), all 9 `test/01_unit/lib/crypto/*bcrypt*_spec.spl` specs (37/37 examples PASS), and 3 `test/01_unit/lib/security/` credential specs (12/12 examples PASS).
- **Remaining open for TODO #965 closure (`closable: NO`):**
  - Live macOS Keychain (`security -i`) host verification receipt.
  - Live Linux Secret Service (`secret-tool` + D-Bus session) host verification receipt.
  - Live FreeBSD (and separate OpenBSD/NetBSD if claimed) Secret Service / host verification receipt.
  - Independent security review required by Acceptance.
  - Stage-4 native binary verification receipt (`primary` execution=native selector).
