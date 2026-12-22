# Wave 3 Lane 24 — SSHD Password Verifier KDF Record, KAT & Zeroization Closure (2026-12-22)

- **Host:** `linux_aarch64`
- **Base SHA:** `ce142564dc23e502347d392eb073a1a705b95f48`
- **Seed binary:** `sha256:8fa24ec3f70f7103e1b59f238edf6d55e88568f2faa5bcbda5d64ee35d58eb11`

## Closed (1 bug — P3, `common` / `core_lib.crypto` / `reviewed`)

### `sshd_password_verifier_zeroization_gap_2026-08-20`
- **Disposition:** `fixed` -> `closed` (`tracking close --dry-run`: `verdict: allowed_common_global`, `DRY_RC=0`).
- **Root cause:** While `ssh_password_bytes_match_and_wipe` already wiped legacy `[u8]` compare buffers using `secure_zero_u8_slots`, two gaps remained:
  1. `src/lib/common/crypto/pbkdf2.spl` retained HMAC/KDF temporary buffers (`inner1`, `u1`, `w`, `u`, `inner`, `t`, `in_buf`, `out_buf`, `u1_in`, `ist`, `ost`, and hashed `key` copies) without volatile zeroization.
  2. `src/os/apps/sshd/ssh_auth.spl` lacked a versioned, domain-separated KDF password verifier record, creation/verification APIs that wipe caller byte buffers on every exit path, and independent PBKDF2-HMAC-SHA256 KAT coverage.
- **Changes:**
  - `src/lib/common/crypto/pbkdf2.spl`: imported `std.common.crypto.secure_memory.{secure_zero_u8_slots, secure_zero_i64_slots}` and zeroized internal KDF/HMAC temporary buffers on every exit path (including error/fallback returns) across `_pbkdf2_s256_block_pure`, `_pbkdf2_block_sha256`, `_pbkdf2_block_sha256_fast_bufs`, `_pbkdf2_block_sha256_fast`, `pbkdf2_sha256_bytes_pure`, and `pbkdf2_sha256_bytes`. Hashed-key tracking (`key_is_hashed`) ensures caller `password` buffers are never mutated. All public signatures remain unchanged.
  - `src/os/apps/sshd/ssh_auth.spl`: added `SshPasswordVerifier`, `SshUser.password_verifier`, `SshUserDb.add_user_verifier`, `SshUserDb.authenticate_password_bytes_and_wipe`, `SSH_PASSWORD_VERIFIER_VERSION_V1` (`"pbkdf2-sha256-v1"`), `SSH_PASSWORD_VERIFIER_DOMAIN_V1` (`"simple-sshd-pw-v1:"`), `SSH_PASSWORD_VERIFIER_DK_LEN_V1` (`32`), `SSH_PASSWORD_VERIFIER_MIN_SALT_BYTES` (`16`), `SSH_PASSWORD_VERIFIER_MIN_ITERATIONS` (`1000`), `ssh_password_verifier_is_valid`, `ssh_password_verifier_create_and_wipe`, and `ssh_password_verifier_verify_and_wipe`, delegating derivation to `std.common.crypto.pbkdf2.pbkdf2_sha256_bytes`.
  - `test/01_unit/os/apps/sshd/ssh_auth_kdf_verifier_kat_spec.spl`: new 5-example KAT & zeroization prevention spec verifying two independent Python `hashlib.pbkdf2_hmac` SHA-256 vectors (`c=1000`, `dk=32`, short 21-byte password and >64-byte 90-byte password), cross-username rejection, fail-closed validation/wiping, and non-fallback verifier-backed `SshUserDb` authentication.
- **Policy note:** Production daemon password authentication in `src/os/apps/sshd/ssh_session.spl:437` remains fail-closed by policy. This closure admits the KDF verifier record, KAT, and compiler-resistant buffer zeroization contract without enabling daemon password login. Immutable `text` fields (`SshUser.password`) remain a legacy console path; verifier-backed users store `password: ""` and never fall back to plaintext.

## Verification Evidence (`linux_aarch64`, seed interpreter, `MemoryMax=4G`, `MemorySwapMax=0`)

- `test/01_unit/os/apps/sshd/ssh_auth_kdf_verifier_kat_spec.spl`: **5/5 PASS** (`RC=0`)
- `test/01_unit/os/apps/sshd/ssh_auth_password_spec.spl`: **7/7 PASS** (`RC=0`)
- `test/01_unit/lib/crypto/secure_memory_fill_span_prevention_spec.spl`: **7/7 PASS** (`RC=0`)
- `test/01_unit/os/apps/sshd/ssh_auth_attempt_budget_spec.spl`: **5/5 PASS** (`RC=0`)
- `test/01_unit/lib/common/crypto/pbkdf2_sha256_fast_spec.spl`: **5/5 PASS** (`RC=0`)
- `test/01_unit/lib/common/crypto/pbkdf2_u8_repeat_prevention_spec.spl`: **2/2 PASS** (`RC=0`)
- `sh scripts/build/build-carbon-libs.shs --check-versions`: **PASS** (`16 pack(s) verified`, `version_bump_required: 0`, `0 cycles`, `CARBON_RC=0`)
- **Close evidence:** `reproducer=test/01_unit/os/apps/sshd/ssh_auth_password_spec.spl`, `prevention=test/01_unit/os/apps/sshd/ssh_auth_kdf_verifier_kat_spec.spl`.
