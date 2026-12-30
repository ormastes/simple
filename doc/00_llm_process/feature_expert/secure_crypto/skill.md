# Feature Expert: Secure Crypto Coding (`SEQ`)

## Role

Own secure-coding procedure, algorithm selection, and policy verification across
application, service, OS, and cryptographic library changes on `release/1.0.0`.
One authoritative decision table (`config/crypto/policy_registry_v1.sdn`) and
one developer guide (`doc/07_guide/crypto/secure_coding.md`) govern every choice.

## Canonical Links

- Developer guide: [secure_coding.md](../../../07_guide/crypto/secure_coding.md)
- Policy registry: [policy_registry_v1.sdn](../../../../config/crypto/policy_registry_v1.sdn)
- Architecture: [pure_simple_cryptography_and_secure_coding.md](../../../04_architecture/crypto/pure_simple_cryptography_and_secure_coding.md)
- Purpose façade: `src/lib/common/crypto/purpose.spl`
- Policy audit: `src/lib/common/crypto/policy_audit.spl`
- Companion experts:
  - [x25519mlkem768_acceleration](../x25519mlkem768_acceleration/skill.md)
  - [secure_pure_simple_servers](../secure_pure_simple_servers/skill.md)
  - [server_transport_security](../../layer_expert/server_transport_security/skill.md)
- ARM64 benchmark baseline: `doc/09_report/pure_simple_crypto_aarch64_baseline_2026-12-06.md`
- Qualifying SPipe manuals (`doc/06_spec/`):
  - `doc/06_spec/01_unit/lib/crypto/purpose_crypto_facade_spec.md`
  - `doc/06_spec/01_unit/lib/crypto/streaming_hashes_and_shake_spec.md`
  - `doc/06_spec/01_unit/lib/crypto/ml_kem_1024_checked_spec.md`
  - `doc/06_spec/01_unit/lib/crypto/slh_dsa_256s_fips205_spec.md`
  - `doc/06_spec/01_unit/os/nvfs/nvfs_encryption_v2_spec.md`

## SEQ Procedure (Mandatory for Every Secure-Code Change)

1. **Classify the task.** Record asset, trust boundary, attacker control,
   lifetime, operation, format/protocol, and target. Select the matching row of
   `doc/07_guide/crypto/secure_coding.md` (`config/crypto/policy_registry_v1.sdn`).
   For download/release hashing, verify where the expected digest comes from;
   when authenticity matters, require a signed manifest.
2. **Resolve the contract.** Load `secure_crypto` and affected layer knowledge.
   Resolve the exported purpose façade (`std.common.crypto.purpose`,
   `std.common.crypto.typed`), minimum policy, and qualified backend. Existing
   wire formats keep their registered algorithms and transcript rules. If no
   qualified path exists, fail closed and record the gap.
3. **Write through the façade.** Audit entropy origin, nonce ownership,
   authenticated fields (version, algo, key ID, AAD), peer/signer identity,
   failure propagation, and secret lifetime/zeroization. Only primitive-owner
   modules (`src/lib/common/crypto/**`, `src/os/crypto/**`) may implement
   arithmetic or wire encoding.
4. **Verify behavior.** Exercise the real entry point with:
   - valid positive flow,
   - malformed/truncated input,
   - tampered ciphertext/tag/manifest/AAD or wrong key ID, and
   - policy/rollback/exhaustion or entropy failure.
   For dual-backend differential checks, require `dual_backend_verify_both_bytes`
   (`both_ran == true` and `matched == true`).
   A digest is also checked in a native program: bytes in a `list` or a bare `[]`
   gave a wrong SHA-1 and JWT signature there while the interpreter was right.
   Use `[i64]` or `[u8]` and `xs[i]`
   (`test/03_system/compiler/crypto_native_kat_spec.spl`).
5. **Leave reproducible evidence.** Record the selected knowledge receipt,
   policy registry version (`version: 1`), qualifying spec IDs, backends
   exercised, and remaining gaps (never secrets or key material).

## Enforcement Rules (`src/lib/common/crypto/policy_audit.spl`)

- `SEQ-001`: Fast non-cryptographic hashes (`xxh3`, `gxhash`, `crc32`) must not
  be used for release, manifest, or trust verification.
- `SEQ-002`: Deterministic keygen (`_gen_key_bytes`) and hardcoded default
  passphrases (`default_pass`) are prohibited outside exempted test fixtures.
- `SEQ-003`: Application modules outside `src/lib/common/crypto/`,
  `src/os/crypto/`, and `test/` must import `std.common.crypto.purpose` or
  `std.common.crypto.typed`, not low-level primitive modules directly.
- `SEQ-004`: Never discard authentication/open/verify results with `val _ =`.

## TLS 1.2 key derivation (2026-12-23)

`std.nogc_sync_mut.tls.cipher` derives keys over byte lists (`[i64]`) or hex
text; its hashes come from `std.common.crypto`, never from a local copy. Vectors:
`test/01_unit/lib/nogc_sync_mut/tls/tls12_key_derivation_spec.spl`.
History: `doc/08_tracking/bug/tls12_helpers_wrong_or_aborting_2026-12-23.md`.

## Array parameters and wipes in `src/lib/common/crypto` (2026-12-29)

- A function that fills or wipes an array for its caller declares that parameter `mut`. Without it `simple run`
  changes a copy and native code changes the caller's array, so a known-answer test passes natively and fails under
  `run`, and a wipe helper silently clears nothing. The compiler names every such site: `W-PARAM-WRITE-NO-MUT`.
  Record: `doc/08_tracking/bug/crypto_plain_array_param_writes_lost_under_run_2026-12-29.md`.
- `sha512_bytes`, `sha384_bytes`, `sha512_256_bytes`, `sha256_bytes`, the HMACs over them and `Sha512Hasher` wipe
  their own block, state, key block, pads and inner digest. The caller wipes only what it holds: its input, the
  returned bytes, and a streaming hasher through `reset()`. The text forms (`hmac_sha512`, `sha512_text`, ...) leave a
  byte copy of the key or data that nobody wipes: use the bytes forms for secrets.
- A change there is checked natively by `test/01_unit/lib/crypto/native/secret_memory.shs <compiler>`.
