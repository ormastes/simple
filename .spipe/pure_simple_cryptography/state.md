# SPipe State — pure_simple_cryptography (`release/1.0.0`)

- **Feature ID:** `pure_simple_cryptography`
- **Target Branch:** `release/1.0.0`
- **Policy Registry:** `config/crypto/policy_registry_v1.sdn` (version 1)
- **SEQ Expert:** `doc/00_llm_process/feature_expert/secure_crypto/skill.md`
- **ARM64 Baseline Report:** `doc/09_report/pure_simple_crypto_aarch64_baseline_2026-12-06.md`

## Wave 1 Verified Checks (Merged in PR #14931)
- `test/01_unit/lib/crypto/purpose_crypto_facade_spec.spl`: 8 passed, 0 failed
- `test/01_unit/os/crypto/dual_backend_proof_spec.spl`: 5 passed, 0 failed
- `test/02_integration/app/llm_process/secure_crypto_routing_spec.spl`: 2 passed, 0 failed
- `test/01_unit/lib/crypto/hkdf_rfc5869_spec.spl`: 14 passed, 0 failed
- `test/01_unit/lib/crypto/ml_dsa_44_kat_spec.spl`: 6 passed, 0 failed
- `test/01_unit/lib/crypto/ml_dsa_65_spec.spl`: 22 passed, 0 failed
- `test/01_unit/lib/crypto/ml_dsa_87_kat_spec.spl`: 6 passed, 0 failed

## Wave 2 Parallel Lanes & Manuals
- **Lane A (SLH-DSA FIPS 205):** `src/os/crypto/slh_dsa_wots.spl`, `src/os/crypto/slh_dsa.spl`, manual `doc/06_spec/01_unit/lib/crypto/slh_dsa_256s_fips205_spec.md`
- **Lane B (ML-KEM Checked 512/768/1024):** `src/os/crypto/ml_kem.spl`, manual `doc/06_spec/01_unit/lib/crypto/ml_kem_1024_checked_spec.md`
- **Lane C (SHAKE & Streaming Hashes):** `sha3.spl`, `sha256.spl`, `sha512.spl`, `blake3.spl`, `constant_time.spl`, `typed/hashes.spl`, manual `doc/06_spec/01_unit/lib/crypto/streaming_hashes_and_shake_spec.md`
- **Lane D (Purpose Facade + ML-DSA Exports + Argon2id):** `argon2.spl`, `purpose.spl`, `ml_dsa.spl`, manual `doc/06_spec/01_unit/lib/crypto/purpose_crypto_facade_spec.md`
- **Lane E (NVFS v2 & TUF v2 Migration):** `encryption_v2.spl`, `tuf_versioned_v2.spl`, manual `doc/06_spec/01_unit/os/nvfs/nvfs_encryption_v2_spec.md`

## Wave 2 Verified Checks
- `test/01_unit/os/update/tuf_versioned_v2_spec.spl`: 5 passed, 0 failed
- `test/01_unit/os/nvfs/nvfs_encryption_v2_spec.spl`: 5 passed, 0 failed
- `test/01_unit/lib/crypto/purpose_crypto_facade_spec.spl`: 11 passed, 0 failed
- `test/01_unit/lib/crypto/streaming_hashes_and_shake_spec.spl`: 13 passed, 0 failed
- `test/01_unit/lib/crypto/ml_kem_512_kat_spec.spl`: 17 passed, 0 failed
- `test/01_unit/lib/crypto/ml_kem_1024_kat_spec.spl`: 17 passed, 0 failed
- `test/02_integration/app/llm_process/secure_crypto_routing_spec.spl`: 2 passed, 0 failed
- `test/01_unit/lib/crypto/slh_dsa_128s_spec.spl` (Cranelift JIT): 7 passed, 0 failed
- `test/01_unit/lib/crypto/slh_dsa_192s_256s_spec.spl` (Cranelift JIT): 21 passed, 0 failed
- `sh scripts/audit/direct-env-runtime-guard.shs --working`: `STATUS: PASS direct-env-runtime-guard`
- `find doc/06_spec -name '*_spec.spl' | wc -l`: `0`
