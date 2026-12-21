# Crypto Authority Audit Gaps Closed — 2026-12-20

Closes all real code/authority gaps documented in `doc/08_tracking/evidence/crypto_audit_real_gaps_2026-12-19.md` across TODOs `#444`, `#446`, and `#448` without weakening any audit script.

- **Base branch / SHA:** `origin/release/1.0.0` @ `083a332d04f8907a1b8552b452e37c9cb24463fb`
- **Source fix SHA:** `fd4e2c2c40455153e1359b3aa8c170d10d3d3c40`
- **Branch:** `work/rel100-cplan-crypto-audits-20261220`

## Root-Cause Code Fixes

1. **`#444` — `src/os/crypto/curve25519_smalllimb.spl` (`curve25519-smalllimb-sffi-authority.shs`):**
   - Removed no-op `_sl_curve_debug` and its 9 hot-path calls while preserving the 255-step Montgomery ladder and radix-2^25/2^26 carry flow.
   - Added explicit `@unsafe(reason: ..., capabilities: [ffi])` authority annotations on `rt_bytes_u8_at`, `_u8_at`, `_load3`, `_load4`, `_x25519_fe_from_bytes`, `_sl_clamp_scalar`, `_mask_u_coord`, `x25519_smalllimb`, `x25519_base_smalllimb`, and the 3 unchecked 32-byte probe entrypoints (12 sites total).
2. **`#444` — `src/os/apps/sshd/ssh_session_kex.spl` & `ssh_session.spl` (`ssh-kex-pure-push-boundary.shs`):**
   - Restored the 113 bootstrap packet-builder byte appends through the module-local `@inline` Pure Simple `rt_push_byte` (`_append_byte`) helper (0 raw `extern fn rt_push_byte` providers).
   - Removed raw `serial_println`, `log_raw_println`, `_bytes_to_hex`, and dead `_live_exchange_hash_{debug,fast}` helpers (plus stale `serial_println`/`log_raw_println` re-export in `ssh_session.spl`), leaving only the 6 bounded `unsafe(capabilities: [ffi])` foreign calls.
3. **`#446` — `src/os/crypto/rsa.spl`, `src/app/io/crypto_ffi.spl`, `src/app/ui.web/session_token.spl`, `src/os/tls13/_CertVerify/{der_parsing,signature_verify}.spl` (`crypto-sffi-checked-callers.shs`):**
   - `src/os/crypto/rsa.spl`: deleted raw `extern fn rt_rsa_sha{256,512}_sign` and empty-array `_unwrap_sig`; routed `rsa_sha{256,512}_{sign,verify}` through `std.nogc_sync_mut.io.signature_sffi.*_checked` returning `Result<[u8], text>` / `Result<bool, text>` (matching `src/lib/common/jwt/sign.spl`) and updated RSA verify caller specs.
   - `src/app/io/crypto_ffi.spl`: replaced 17 duplicate provider declarations and Tier-2 wrappers with pure canonical re-export `export use std.nogc_sync_mut.io.crypto_sffi.*`.
   - `src/app/ui.web/session_token.spl`: removed local `extern fn rt_random_hex` and routed `random_hex` / `session_token_runtime_random_hex` through `std.nogc_sync_mut.io.crypto_sffi.{random_hex as checked_random_hex}`.
   - `src/os/tls13/_CertVerify/{der_parsing,signature_verify}.spl`: replaced legacy boolean `rsa_pss_sha{256,384,512}_verify` calls with `rsa_pss_sha{256,384,512}_verify_checked`, separating provider/input errors from signature mismatches.
4. **`#448` — `src/os/apps/sshd/ssh_cipher.spl` (`ssh-cipher-pure-boundary.shs`):**
   - Removed `extern fn serial_println`, `extern fn rt_bytes_u8_at`, `format_hex`, `_u8s_hex`, and per-packet AAD serial logging in `_encrypt_chacha20`; replaced `_u8_at` with bounds-checked Pure Simple indexing.
   - Enforced exact 32-byte key, 12-byte `GCM_NONCE_LEN` IV/nonce, `SSH_GCM_PACKET_BODY_MAX` (`_ssh_gcm_frame_allowed`), `body.len() + GCM_TAG_LEN` ciphertext output, and `plaintext.len() == ct_len` decrypt contracts.

## Audit Results (All Exit `0`)

| Script | Exit | Verbatim Output |
|---|---:|---|
| `sh scripts/audit/curve25519-smalllimb-sffi-authority.shs` | `0` | `Curve25519 small-limb SFFI authority audit: PASS (1 byte-access call/1 symbol; 1 both/0 one/0 no-provider; 26 serial writes and 9 no-op debug calls removed; fixed ladder/radix arithmetic retained; unchecked 32-byte contracts remain unsafe)` |
| `sh scripts/audit/ssh-kex-pure-push-boundary.shs` | `0` | `SSH KEX boundary audit: PASS (113 per-byte foreign calls removed; fixed-width outputs and bounded KDF enforced; raw diagnostics absent)` |
| `sh scripts/audit/crypto-sffi-checked-callers.shs` | `0` | `crypto SFFI checked-caller audit: PASS` |
| `sh scripts/audit/ssh-cipher-pure-boundary.shs` | `0` | `Pure Simple SSH cipher boundary audit: PASS (no SFFI/logging; exact AES key/IV/frame/output contracts)` |
| `sh scripts/audit/aes256-gcm-sffi-authority.shs` | `0` | `AES-256-GCM SFFI authority audit: PASS (33 audited byte-read calls/1 module extern; rt_tls13_aes256_gcm_{encrypt,decrypt} remain registry/interpreter-backed for ssh_cipher_live; constant-time tag accumulator in std.common.crypto.aes_gcm; once-per-message schedule retained; no unsafe wrappers or forced inlining)` |
| `sh scripts/audit/direct-env-runtime-guard.shs --working` | `0` | `STATUS: PASS direct-env-runtime-guard` |
| `sh scripts/check/check-frozen-migrated-sources.shs --range origin/release/1.0.0..HEAD` | `0` | `PASS — 15 frozen prefix(es), 51 changed path(s) checked, 7 trailer-authorized, 0 violations` |

## Spec Verification (`systemd-run --user --scope -p MemoryMax=4G timeout 180`, `SIMPLE_LIB=/tmp/fix-cplan-lane-4/src`)

### Required Crypto Specs (5/5 files, 48/48 examples PASS)

| Spec | Passed / Total | Exit |
|---|---:|---:|
| `test/01_unit/lib/crypto/curve25519_rfc7748_spec.spl` | `10 / 10` | `0` |
| `test/01_unit/lib/crypto/chacha20_poly1305_rfc8439_spec.spl` | `12 / 12` | `0` |
| `test/01_unit/lib/crypto/chacha20_poly1305_dyn_input_rejection_spec.spl` | `2 / 2` | `0` |
| `test/01_unit/os/crypto/aes_modes_nist_spec.spl` | `22 / 22` | `0` |
| `test/01_unit/lib/crypto/aes256_gcm_no_seed_extern_spec.spl` | `2 / 2` | `0` |

### Additional Migrated Caller Specs Verified

- `test/01_unit/app/ui.web/session_token_entropy_fail_closed_spec.spl`: `10 / 10` PASS
- `test/01_unit/os/crypto/rsa_verify_checked_callers_spec.spl`: `5 / 5` PASS
- `test/02_integration/os/crypto/legacy_verify_callers_removed_spec.spl`: `3 / 3` PASS
- `test/01_unit/lib/crypto/rsa_pkcs1_v15_spec.spl`: `10 / 10` PASS
- `test/01_unit/lib/common/jwt_spec.spl`: `12 / 12` PASS
- `test/03_system/os/os_tls_cert_chain_spec.spl`: `5 / 5` PASS
