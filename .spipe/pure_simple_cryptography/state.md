# SPipe State — pure_simple_cryptography (`release/1.0.0`)

- **Feature ID:** `pure_simple_cryptography`
- **Target Branch:** `release/1.0.0`
- **Policy Registry:** `config/crypto/policy_registry_v1.sdn` (version 1)
- **SEQ Expert:** `doc/00_llm_process/feature_expert/secure_crypto/skill.md`

## Wave 1 Verified Checks
- `test/01_unit/lib/crypto/purpose_crypto_facade_spec.spl`: 8 passed, 0 failed
- `test/01_unit/os/crypto/dual_backend_proof_spec.spl`: 5 passed, 0 failed
- `test/02_integration/app/llm_process/secure_crypto_routing_spec.spl`: 2 passed, 0 failed
- `test/01_unit/lib/crypto/hkdf_rfc5869_spec.spl`: 14 passed, 0 failed
- `scripts/audit/direct-env-runtime-guard.shs --working`: PASS
- `find doc/06_spec -name '*_spec.spl' | wc -l`: 0

## Wave 2 Parallel Lanes
- **Lane A:** SLH-DSA FIPS-205 §11.2.1 SHA-256/SHA-512 separation, `H_msg`, external `ctx`, 256s KAT & manual
- **Lane B:** ML-KEM-1024/512 FIPS-203 checked APIs & implicit rejection spec + manual
- **Lane C:** SHAKE-128/256 + streaming SHA-256/SHA-512/BLAKE3 + typed exports + manual
- **Lane D:** Purpose façade Argon2id hash/verify, HKDF-SHA-512 session KDF, ML-DSA-87/65 & dual-PQ release verification + manual
- **Lane E:** NVFS v2 (CSPRNG + HKDF-SHA-512 + AES-256-GCM + atomic nonce + migration journal) & TUF v2 (v1/v2 + dual-root rotation + rollback floor)
