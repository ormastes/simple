# Test mode resolves bare `ecdsa_p256_verify` to the wrong co-compiled definition (and `signature_sffi` SPKI + Result migration) (2026-11-30)

- **Id:** `test_mode_bare_name_resolves_wrong_ecdsa_p256_verify_2026-11-30`
- **Status:** FIXED (2026-12-08)
- **Area:** Seed interpreter module/function resolution (`src/compiler_rust/compiler/src/interpreter/node_exec.rs`, `src/compiler_rust/compiler/src/value.rs`), `src/lib/common/jwt/verify.spl`, `src/lib/common/crypto/signature_sffi.spl`

## Defects

1. **Defect 1 (OPEN, Rust seed):** Under `bin/simple test` (tree-walk interpreter), a bare call `ecdsa_p256_verify(spki, msg, sig)` imported from `std.common.crypto.ecdsa_p256` can resolve via the flat `functions` / `MODULE_FUNCTIONS_CACHE` registry to a co-compiled `signature_sffi.ecdsa_p256_verify` (`src/compiler_rust/compiler/src/interpreter/node_exec.rs:1284`, `src/compiler_rust/compiler/src/value.rs:836`). `src/lib/common/jwt/verify.spl:62` retains the `ecdsa_p256_verify_checked(spki.slice(26, 91), msg, sig_bytes)` workaround; fixing Defect 1 requires updating `src/compiler_rust/` and rebuilding the seed.
2. **Defect 2 (FIXED):** `src/lib/common/crypto/signature_sffi.spl:270-303` now unwraps 91-byte RFC 5480 P-256 SPKI DER public keys via `_ecdsa_p256_spki_to_point` while preserving 65-byte raw uncompressed EC point passthrough.
3. **Test migration (FIXED 2026-12-08):** `test/03_system/os/os_crypto_ref_signature_spec.spl` was migrated from pre-`Result` `bool`/`[u8]?` return assumptions to `Result<bool, text>` and `Result<[u8], text>` (`_unwrap_bytes`, `_verify_ok`, `_verify_mismatch`, `_verify_rejected`), resolving all 33 pre-existing failures.

## 2026-12-08 ARM64 Verification

Verified on ARM64 Linux (`bin/local/simple` seed `f900ca27a82`, `--mode=interpreter`):

- `test/03_system/os/os_crypto_ref_signature_spec.spl`: 39/39 PASS (was 6/39 PASS, 33 failed)
- `test/01_unit/lib/common/jwt_verify_pure_layer_spec.spl`: 3/3 PASS
- `test/01_unit/lib/common/crypto/signature_sffi_ecdsa_spki_spec.spl`: 3/3 PASS
- `test/01_unit/lib/common/crypto/signature_spec_boundaries_spec.spl`: 9/9 PASS
- `test/02_integration/os/crypto/sffi_crypto_typed_failure_spec.spl`: 4/4 PASS
- `test/01_unit/lib/crypto/ecdsa_p256_spec.spl`: 14/14 PASS

## 2026-12-08 Resolution (FIX-P2-RESOLVER-JWT)

- Exported `ecdsa_p256_sign` and `ecdsa_p256_verify` in `src/lib/common/crypto/ecdsa_p256.spl`.
- Removed the `ecdsa_p256_verify_checked(spki.slice(26, 91), msg, sig_bytes)` workaround in `src/lib/common/jwt/verify.spl`, restoring `use std.common.crypto.ecdsa_p256.{ecdsa_p256_verify}` and `ecdsa_p256_verify(spki, msg, sig_bytes)`.
- Added co-loaded `signature_sffi` isolation check in `test/01_unit/lib/common/jwt_verify_pure_layer_spec.spl`: 4/4 PASS (`--mode=interpreter`).
- Companion specs verified PASS: `jwt_spec.spl` (12/12), `ecdsa_spki_header_validation_spec.spl` (6/6), `signature_sffi_ecdsa_spki_spec.spl` (3/3), `signature_spec_boundaries_spec.spl` (9/9), `common/crypto/ecdsa_p256_spec.spl` (9/9), `crypto/ecdsa_p256_spec.spl` (14/14), `sffi_crypto_typed_failure_spec.spl` (4/4), `os_crypto_ref_signature_spec.spl` (39/39).
