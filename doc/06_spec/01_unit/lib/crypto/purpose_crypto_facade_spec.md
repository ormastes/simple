# Purpose Crypto Facade Specification

> Tests covering Purpose-based cryptography facade (M2), HKDF-SHA-512 (M1, Python hmac/hashlib reference vector), SEQ crypto policy source audit (§8 enforcement).

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 11 | 11 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Purpose Crypto Facade Specification

## Scenarios

### Purpose-based cryptography facade (M2)

#### distinguishes non-cryptographic lookup from BLAKE3-256 content identity

- Compute non-cryptographic XXH3-128 lookup fingerprint and BLAKE3-256 content identity
   - Expected: `lookup_fingerprint(data).algo` equals `"xxh3-128"` and `cryptographic` equals `false`
   - Expected: `content_identity_blake3(data).algo` equals `"blake3-256"` and `content_identity_verify` accepts exact bytes and rejects single-bit tamper

<details>
<summary>Executable SSpec</summary>

```simple
# @req REQ-LIB-CRYPTO-001
step("Compute non-cryptographic XXH3-128 lookup fingerprint and BLAKE3-256 content identity")
val data = crypto_text_to_bytes("hello-simple-crypto")
val fp = lookup_fingerprint(data)
expect(fp.algo).to_equal("xxh3-128")
expect(fp.cryptographic).to_equal(false)
expect(fp.hex.byte_len()).to_equal(32)

val cid = content_identity_blake3(data)
expect(cid.algo).to_equal("blake3-256")
expect(cid.digest.len()).to_equal(32)
expect(content_identity_verify(cid, data)).to_equal(true)
expect(content_identity_verify(cid, crypto_text_to_bytes("hello-simple-cryptp"))).to_equal(false)
```

</details>

#### verifies signed SHA-512 release manifests and rejects downgrade, tamper, or fast hash

- Verify Ed25519 SHA-512 release manifest and reject downgrade, wrong key_id, fast hash, or tamper
   - Expected: `_verify_release_case_ok()` is `true`
   - Expected: `_verify_release_rejects_bad_cases()` is `true`

<details>
<summary>Executable SSpec</summary>

```simple
# @req REQ-LIB-CRYPTO-001
step("Verify Ed25519 SHA-512 release manifest and reject downgrade, wrong key_id, fast hash, or tamper")
expect(_verify_release_case_ok()).to_equal(true)
expect(_verify_release_rejects_bad_cases()).to_equal(true)
```

</details>

#### fails closed for ML-DSA-87, ML-DSA-65, and dual Ed25519+ML-DSA-87 release verification

- Reject invalid lengths, policy mismatches, and unauthenticated PQ or dual release signatures
   - Expected: `_pq_release_verifier_failclosed_ok()` is `true`

<details>
<summary>Executable SSpec</summary>

```simple
# @req REQ-LIB-CRYPTO-001
step("Reject invalid lengths, policy mismatches, and unauthenticated PQ or dual release signatures")
expect(_pq_release_verifier_failclosed_ok()).to_equal(true)
```

</details>

#### owns AES-256-GCM nonce counters, binds AAD/key_id, and enforces exhaustion

- Seal and open records with NonceCounterSealer and enforce AAD, key_id, tag, and counter bounds
   - Expected: `_sealer_roundtrip_and_guards_ok()` is `true`

<details>
<summary>Executable SSpec</summary>

```simple
# @req REQ-LIB-CRYPTO-001
step("Seal and open records with NonceCounterSealer and enforce AAD, key_id, tag, and counter bounds")
expect(_sealer_roundtrip_and_guards_ok()).to_equal(true)
```

</details>

#### bounds Argon2id password parameters before allocation and flags stale hashes

- Validate Argon2id password_policy_default_v1 (19456/2/1) bounds and rehash checks
   - Expected: `password_policy_validate` accepts `19456/2/1` and rejects under-floor memory, over-ceiling memory, and short salt
   - Expected: `password_needs_rehash` returns `true` for lower memory or older version

<details>
<summary>Executable SSpec</summary>

```simple
# @req REQ-LIB-CRYPTO-001
step("Validate Argon2id password_policy_default_v1 (19456/2/1) bounds and rehash checks")
val pol = password_policy_default_v1()
expect(_policy_validate_is_ok(password_policy_validate(pol, 19456, 2, 1, 16, 32))).to_equal(true)
expect(_policy_validate_is_ok(password_policy_validate(pol, 4096, 2, 1, 16, 32))).to_equal(false)
expect(_policy_validate_is_ok(password_policy_validate(pol, 2097152, 2, 1, 16, 32))).to_equal(false)
expect(_policy_validate_is_ok(password_policy_validate(pol, 19456, 2, 1, 8, 32))).to_equal(false)
expect(password_needs_rehash(pol, 19, 19456, 2, 1)).to_equal(false)
expect(password_needs_rehash(pol, 19, 4096, 2, 1)).to_equal(true)
expect(password_needs_rehash(pol, 18, 19456, 2, 1)).to_equal(true)
```

</details>

#### hashes and verifies Argon2id password records with DoS bounds and rehash signaling

- Exercise password_hash_argon2id and password_verify_argon2id with fast 32 KiB policy
   - Expected: `_argon2id_password_roundtrip_and_guards_ok()` is `true`
   - Expected: `argon2id_bytes` fails closed (`len() == 0`) on invalid `t_cost`, `m_cost < 8 * p`, `p < 1`, or `tag_len < 4`

<details>
<summary>Executable SSpec</summary>

```simple
# @req REQ-LIB-CRYPTO-001
step("Exercise password_hash_argon2id and password_verify_argon2id with fast 32 KiB policy")
expect(_argon2id_password_roundtrip_and_guards_ok()).to_equal(true)
val pwd = crypto_text_to_bytes("pwd")
val salt = _zero_bytes(16)
expect(argon2id_bytes(pwd, salt, 0, 32, 1, 32).len()).to_equal(0)
expect(argon2id_bytes(pwd, salt, 1, 4, 1, 32).len()).to_equal(0)
expect(argon2id_bytes(pwd, salt, 1, 32, 0, 32).len()).to_equal(0)
expect(argon2id_bytes(pwd, salt, 1, 32, 1, 3).len()).to_equal(0)
```

</details>

#### derives domain-separated HKDF-SHA-512 session keys and rejects empty inputs or bad lengths

- Verify derive_session_key_sha512 domain separation and fail-closed parameter checks
   - Expected: `_derive_session_key_guards_ok()` is `true`

<details>
<summary>Executable SSpec</summary>

```simple
# @req REQ-LIB-CRYPTO-001
step("Verify derive_session_key_sha512 domain separation and fail-closed parameter checks")
expect(_derive_session_key_guards_ok()).to_equal(true)
```

</details>

#### resolves canonical task-picker algorithms across profiles

- Check resolve_purpose_algorithm across HighMargin and Balanced profiles
   - Expected: returns canonical algorithm IDs for lookup, hash, MAC, KDF, KEM, sign, and offline-root-sign purposes

<details>
<summary>Executable SSpec</summary>

```simple
# @req REQ-LIB-CRYPTO-001
step("Check resolve_purpose_algorithm across HighMargin and Balanced profiles")
expect(resolve_purpose_algorithm("lookup-ephemeral", CryptoPolicyProfile.HighMargin)).to_equal("xxh3-64")
expect(resolve_purpose_algorithm("lookup-persistent", CryptoPolicyProfile.HighMargin)).to_equal("xxh3-128")
expect(resolve_purpose_algorithm("untrusted-hashtable", CryptoPolicyProfile.HighMargin)).to_equal("siphash-2-4")
expect(resolve_purpose_algorithm("scv-content", CryptoPolicyProfile.HighMargin)).to_equal("blake3-256")
expect(resolve_purpose_algorithm("release-digest", CryptoPolicyProfile.HighMargin)).to_equal("sha512")
expect(resolve_purpose_algorithm("kdf", CryptoPolicyProfile.HighMargin)).to_equal("hkdf-sha512")
expect(resolve_purpose_algorithm("kem", CryptoPolicyProfile.HighMargin)).to_equal("ml-kem-1024")
expect(resolve_purpose_algorithm("kem", CryptoPolicyProfile.Balanced)).to_equal("ml-kem-768")
expect(resolve_purpose_algorithm("sign", CryptoPolicyProfile.HighMargin)).to_equal("ml-dsa-87")
expect(resolve_purpose_algorithm("sign", CryptoPolicyProfile.Balanced)).to_equal("ml-dsa-65")
expect(resolve_purpose_algorithm("offline-root-sign", CryptoPolicyProfile.HighMargin)).to_equal("slh-dsa-sha2-256s")
```

</details>

#### quarantines legacy NVFS encryption writes until M4

- Confirm legacy NVFS production writes remain quarantined until M4
   - Expected: `nvfs_production_writes_admitted()` equals `false`
   - Expected: `nvfs_production_admission_blocker()` contains `"AES-256-GCM"`

<details>
<summary>Executable SSpec</summary>

```simple
# @req REQ-LIB-CRYPTO-001
step("Confirm legacy NVFS production writes remain quarantined until M4")
expect(nvfs_production_writes_admitted()).to_equal(false)
expect(nvfs_production_admission_blocker()).to_contain("AES-256-GCM")
```

</details>

### HKDF-SHA-512 (M1, Python hmac/hashlib reference vector)

#### matches independently derived SHA-512 PRK and 80-byte OKM

- Compare hkdf_extract_sha512, hkdf_sha512, and typed hkdf_sha512 against RFC vector
   - Expected: PRK and 80-byte OKM match reference hex vectors and out-of-range lengths return `[]`

<details>
<summary>Executable SSpec</summary>

```simple
# @req REQ-LIB-CRYPTO-001
step("Compare hkdf_extract_sha512, hkdf_sha512, and typed hkdf_sha512 against RFC vector")
val prk = hkdf_extract_sha512(_a1_salt(), _a1_ikm())
expect(bytes_to_hex(prk)).to_equal(
    "665799823737ded04a88e47e54a5890bb2c3d247c7a4254a8e61350723590a26c36238127d8661b88cf80ef802d57e2f7cebcf1e00e083848be19929c61b4237"
)
val okm = hkdf_sha512(_a1_salt(), _a1_ikm(), _a1_info(), 80)
expect(bytes_to_hex(okm)).to_equal(
    "832390086cda71fb47625bb5ceb168e4c8e26a1a16ed34d9fc7fe92c1481579338da362cb8d9f925d7cbcce0dff7098769cf15959867d571c1715450cb530137be3fb62f3cf32b84feba8f1eb1b563e2"
)
val typed_okm = typed_hkdf_sha512(
    ByteSpan.new(_a1_salt()),
    ByteSpan.new(_a1_ikm()),
    ByteSpan.new(_a1_info()),
    80
)
expect(bytes_to_hex(typed_okm.bytes().to_bytes())).to_equal(bytes_to_hex(okm))
expect(hkdf_sha512(_a1_salt(), _a1_ikm(), _a1_info(), 0).len()).to_equal(0)
expect(hkdf_sha512(_a1_salt(), _a1_ikm(), _a1_info(), 16321).len()).to_equal(0)
```

</details>

### SEQ crypto policy source audit (§8 enforcement)

#### detects SEQ-001..004 in application code and allows compliant facade or annotated fixtures

- Run audit_source_for_crypto_policy on bad, good, and annotated application snippets
   - Expected: detects SEQ-003, SEQ-001, SEQ-002, SEQ-004 on non-compliant source and 0 hits on compliant or annotated source

<details>
<summary>Executable SSpec</summary>

```simple
# @req REQ-LIB-CRYPTO-001
step("Run audit_source_for_crypto_policy on bad, good, and annotated application snippets")
val bad_src = "use os.crypto.ml_dsa.{{ml_dsa_sign_87}}\n" +
    "val h = verify_release(xxh3_128_hex(data))\n" +
    "val k = _gen_key_bytes(1)\n" +
    "val _ = sealer_open(key, id, rec, aad)\n"
val bad_hits = audit_source_for_crypto_policy("src/app/pkg/bad_loader.spl", bad_src)
expect(bad_hits.len()).to_equal(4)
expect(bad_hits[0].rule_id).to_equal("SEQ-003")
expect(bad_hits[1].rule_id).to_equal("SEQ-001")
expect(bad_hits[2].rule_id).to_equal("SEQ-002")
expect(bad_hits[3].rule_id).to_equal("SEQ-004")

val good_src = "use std.common.crypto.purpose.{{verify_release_manifest_ed25519}}\n" +
    "val res = verify_release_manifest_ed25519(pk, id, 1, m, sig, img)\n"
expect(audit_source_for_crypto_policy("src/app/pkg/good_loader.spl", good_src).len()).to_equal(0)

val annotated = "# @allow(crypto_test_fixture)\nval k = _gen_key_bytes(1)\n"
expect(audit_source_for_crypto_policy("src/app/pkg/fixture.spl", annotated).len()).to_equal(0)
```

</details>

</details>
