# Crypto audit real-authority gaps — 2026-12-19

Lane diagnosis of the three blocking crypto audit scripts (todo rows 446/448).
Cause classes: (a) host artifact, (b) baseline/registry drift, (c) real authority
gap. Fixed (b) in the scripts; (c) items are documented here and intentionally
NOT papered over.

## Fixed: baseline/registry drift

- `scripts/audit/aes256-gcm-sffi-authority.shs` — drift vs pure-Simple rewrite
  `e5459ea7f5d` (native-link fix `os_crypto_native_failures_2026_10_31`).
  `src/os/crypto/aes256_gcm.spl` dropped the two seed-only
  `rt_tls13_aes256_gcm_{encrypt,decrypt}` externs and delegates to
  `std.common.crypto.aes_gcm`. Audit re-aimed: 1 module extern
  (`rt_bytes_u8_at`, bare by src/lib convention) / 33 audited call sites /
  0 unsafe wrappers / constant-time tag accumulator checked at its new owner
  `src/lib/common/crypto/aes_gcm.spl:956` / schedule-once still 2 / fast-path
  absence guarded. Registry+interpreter parity for all three symbols kept
  (symbols remain live for `src/os/apps/sshd/ssh_cipher_live.spl`).
- `scripts/audit/crypto-sffi-checked-callers.shs` (credential sub-check) —
  drift vs `src/lib/nogc_sync_mut/terminal/credential/store.spl`, which now has
  five verified checked-entropy sites (KDF salt :433, AES IV :604, AEAD nonce
  :656, backup salt :1333, backup key :1334) instead of the stale exact count
  2. No raw `rt_random_hex` in the module. Exact count updated 2 → 5 (still a
  drift guard, not an exemption).

## Real gaps (c) — script stays red until the code is migrated

### crypto-sffi-checked-callers.shs (7 sub-checks still failing)

1. `src/os/crypto/rsa.spl:21-22` — raw `extern fn rt_rsa_sha256_sign` /
   `rt_rsa_sha512_sign`; `:45-52` empty-array `_unwrap_sig` coercion; facade
   exposes `fn rsa_sha256_sign(...) -> [u8]` (empty-on-error, checked with
   `rsa_sig_valid`) instead of `Result<[u8], text>`. Checked owners
   `rsa_sha256_sign_checked` / `rsa_sha512_sign_checked` exist in every
   `src/lib/*/io/signature_sffi.spl` lane; the verify path was migrated in
   `aa4110c95a1` but the sign path was not.
2. `src/app/io/crypto_ffi.spl:13-51,59-340` — full Tier-1 duplicate provider
   declarations (`rt_hash_*`, `rt_hmac_*`, `rt_password_*`, `rt_encrypt_*`,
   `rt_generate_key*`, `rt_derive_key_pbkdf2`, `rt_random_bytes`,
   `rt_random_hex`) plus wrappers. Contract requires a pure re-export:
   `export use std.nogc_sync_mut.io.crypto_sffi.*`.
3. `src/app/ui.web/session_token.spl:22,56-62,85,189` — module-local raw
   `extern fn rt_random_hex` behind `session_token_runtime_random_hex`; missing
   canonical import `random_hex as checked_random_hex` (the pattern is proven
   in gc_async_mut: `ws_crypto.spl`, `oauth/utilities.spl`).
4. `src/os/tls13/_CertVerify/der_parsing.spl:32,607-619` and
   `src/os/tls13/_CertVerify/signature_verify.spl:32,263` — TLS certificate
   verification still calls legacy sentinel `rsa_pss_sha{256,384,512}_verify`
   from `os.crypto.rsa_pss`; checked variants exist in the signature_sffi
   lanes. Fail-open shape: sentinel boolean instead of typed error.

### ssh-cipher-pure-boundary.shs (1 check failing)

5. `src/os/apps/sshd/ssh_cipher.spl` — the pure module regained a foreign and
   diagnostic boundary via side-branch merge `e274cd33719`:
   - `:27-28` `extern fn serial_println` / `extern fn rt_bytes_u8_at`
   - `:58,:223,:227` `_u8_at` / `format_hex` / `_u8s_hex` helpers
   - `:417` `serial_println("[ssh-cipher] encrypt ... aad={_u8s_hex(aad)}")` —
     logs the per-packet AAD of every encrypted SSH packet to the serial
     console; security-sensitive beyond the purity contract.
   Module is live: `src/os/apps/sshd/mod.spl:21`,
   `src/os/tools/net/_SshTool/run.spl:49`, `transport.spl:49` import
   `SshCipher` from it. Fix belongs in the module (strip the diagnostic /
   re-implement `_u8_at` natively), not in the audit.
