# Secure Cryptography in Simple

**Machine-readable policy:** `config/crypto/policy_registry_v1.sdn`
**Architecture:** `doc/04_architecture/crypto/pure_simple_cryptography_and_secure_coding.md`
**Agent skill (SEQ):** `doc/00_llm_process/feature_expert/secure_crypto/skill.md`

> **Status separation (`release/1.0.0`):**
> - **Normative target (post-qualification):** New Simple-controlled formats target `SHA-512`, `HMAC-SHA-512`, `HKDF-SHA-512`, `ML-KEM-1024`, `ML-DSA-87`, `AES-256-GCM`, and `Argon2id` (with `ML-KEM-768` and `ML-DSA-65` as explicit balanced options).
> - **Observed on `release/1.0.0`:** Pure-Simple scalar cores and purpose wrappers are implemented for streaming/one-shot hashes (`Sha256Hasher`, `Sha512Hasher`, `Blake3Hasher`, `shake128_bytes`, `shake256_bytes`), MAC/KDF (`hkdf_sha512`, `derive_session_key_sha512`), `Argon2id` (`password_hash_argon2id`, `password_verify_argon2id`), `AES-256-GCM` (`NonceCounterSealer`), `Ed25519`, checked `ML-KEM-512/768/1024`, `ML-DSA-44/65/87` (`verify_release_manifest_ml_dsa_87`, `verify_release_manifest_dual_ed25519_mldsa87`), `SLH-DSA` (FIPS 205 §11.2.1 SHA-2 separation + `H_msg` + external `ctx`), `NVFS v2` (`encryption_v2.spl`), and `TUF v2` (`tuf_versioned_v2.spl`).
> - **Open before production promotion (M1–M5):** External NIST ACVP vector runs for `ML-DSA-65/87` and full-parameter `SLH-DSA-SHA2-256s`, ARM64/x86-64 native AOT parity benchmarks (blocked on host `llc`/`clang` + MIR shard ICE per `doc/09_report/pure_simple_crypto_aarch64_baseline_2026-12-06.md`), TLS 1.3 / SSH PQ handshake wiring, and OS VFS/update cutover to `encryption_v2`/`tuf_versioned_v2` (legacy `encryption.spl` writes remain quarantined via `nvfs_production_writes_admitted() == false`).

## Canonical Task Picker

| When writing Simple code to… | Select | Contract the caller must satisfy |
|---|---|---|
| Bucket trusted local data or check for accidental changes | `XXH3-64` (ephemeral), `XXH3-128` (persistent lookup), `gxHash-128` (tagged local format only) | Verify exact bytes or a cryptographic identity before trusting a shared cache hit. |
| Put untrusted request keys in a hash table | `SipHash-2-4` with random process/table seed | Keep the seed private. Map bucket order has no persistent meaning. |
| Address native SCV objects | `BLAKE3-256` (keep `SHA-256` aliases where required) | Read the algorithm ID alongside the digest. Use an authenticated manifest for distribution. |
| Digest a high-value release or firmware image | `SHA-512` (or explicitly tagged `SHA3-512`) | Sign a canonical manifest binding digest algorithm, digest, byte length, product, version, and rollback epoch. |
| Authenticate bytes with a shared secret | `HMAC-SHA-512` (or protocol-mandated HMAC; `BLAKE3` keyed explicit option) | Separate keys by purpose. Compare tags via library constant-time verifier. |
| Derive session or subkeys from high-entropy input | Protocol-defined HKDF, e.g. `HKDF-SHA-512` | Bind roles, protocol version, and context. Respect protocol labels. |
| Store passwords or unlock a password-wrapped key | `Argon2id` with random salt and versioned cost tuple | Calibrate costs, validate policy floors/ceilings before allocation, and rehash on login when policy advances. |
| Encrypt and authenticate application data | `AES-256-GCM` (96-bit per-key unique nonce, 128-bit tag) or `ChaCha20-Poly1305` | Let the sealing context own nonce allocation. Bind version, key ID, and AAD. Release plaintext only on tag success. |
| Establish a shared secret | `ML-KEM-1024` (high-margin), `ML-KEM-768` (balanced), or protocol hybrid | Authenticate peer key/transcript. Keep KEM and signing keys distinct. |
| Sign releases, packages, or identity assertions | `ML-DSA-87` (high-margin), `ML-DSA-65` (balanced) | Bind signer role, context, and canonical bytes. Pin trusted public keys independently. |
| Protect a rarely used offline root with independent math | `SLH-DSA-SHA2-256s` (or dual `ML-DSA-87` + `SLH-DSA-SHA2-256s`) | Specify exact algorithm pair, role, object bytes, and threshold in authenticated policy. |

## Examples (Purpose Façade)

### 1. Local Lookup Fingerprint (Non-Cryptographic)

```simple
use std.common.crypto.purpose.{lookup_fingerprint}
use std.common.crypto.types.{crypto_text_to_bytes}

val fp = lookup_fingerprint(crypto_text_to_bytes("cache-key-v1"))
# fp.algo == "xxh3-128", fp.cryptographic == false
```

### 2. Native SCV Content Identity (`BLAKE3-256`)

```simple
use std.common.crypto.purpose.{content_identity_blake3, content_identity_verify}
use std.common.crypto.types.{crypto_text_to_bytes}

val payload = crypto_text_to_bytes("scv-object-body")
val id = content_identity_blake3(payload)
val ok = content_identity_verify(id, payload)
```

### 3. Password Cost Bounds & Rehash Policy (`Argon2id`)

```simple
use std.common.crypto.purpose.{
    password_policy_default_v1, password_policy_validate, password_needs_rehash,
    PasswordPolicyCheckResult
}

val policy = password_policy_default_v1()
val check = password_policy_validate(policy, 19456, 2, 1, 16, 32)
match check:
    case PasswordPolicyCheckResult.Ok:
        val rehash = password_needs_rehash(policy, 19, 4096, 1, 1)
    case PasswordPolicyCheckResult.Err(reason):
        pass_do_nothing
```

### 4. Signed Release Manifest Verification (`SHA-512` + `Ed25519` legacy compat baseline)

> **Compatibility scope:** `verify_release_manifest_ed25519` is the `LegacyCompat` baseline (`CryptoPolicyProfile.LegacyCompat`: `release-digest -> sha256`/`sha512`, `sign -> ed25519`). New high-value SPK releases target `HighMargin` (`release-digest -> sha512`, `sign -> ml-dsa-87` or dual `ed25519+ml-dsa-87`, `offline-root-sign -> slh-dsa-sha2-256s`).

```simple
use std.common.crypto.purpose.{
    ReleaseManifestV1, VerifyReleaseResult,
    streaming_release_digest_new, verify_release_manifest_ed25519_digest
}

# Stream file chunks into streaming_release_digest_new() and verify against pinned v1 root:
var streamer = streaming_release_digest_new()
streamer.update(chunk)
val res = verify_release_manifest_ed25519_digest(
    trusted_pk, "rel-root-2026", 1, manifest, signature,
    streamer.finalize(), streamer.total_bytes()
)
match res:
    case VerifyReleaseResult.Ok(verified):
        # Safe to consume verified.release_version and verified.digest_hex
        pass_do_nothing
    case VerifyReleaseResult.Err(reason):
        # Fail closed
        pass_do_nothing
```

### 5. Owned-Nonce AEAD Sealing (`AES-256-GCM`)

```simple
use std.common.crypto.purpose.{sealer_new, sealer_seal, sealer_open, SealResult, OpenRecordResult}

val s0 = sealer_new(key32, "app-data-k1", 1, 0, 1000)
match sealer_seal(s0, plaintext, aad):
    case SealResult.Ok(record, s1):
        match sealer_open(key32, "app-data-k1", record, aad):
            case OpenRecordResult.Ok(pt):
                pass_do_nothing
            case OpenRecordResult.Err(err):
                pass_do_nothing
    case SealResult.Err(err):
        pass_do_nothing
```

### 6. Domain-Separated Session Key Derivation (`HKDF-SHA-512`)

```simple
use std.common.crypto.purpose.{derive_session_key_sha512, DeriveKeyResult}

match derive_session_key_sha512(salt, shared_ikm, "v1", "client-traffic", context_bytes, 32):
    case DeriveKeyResult.Ok(session_key):
        pass_do_nothing
    case DeriveKeyResult.Err(err):
        pass_do_nothing
```

### 7. Argon2id Password Hash & Verify (`$argon2id$v=19$...`)

```simple
use std.common.crypto.purpose.{
    password_policy_default_v1, password_hash_argon2id, password_verify_argon2id,
    PasswordHashResult, PasswordVerifyResult
}

val policy = password_policy_default_v1()
match password_hash_argon2id(policy, password_bytes, random_salt16):
    case PasswordHashResult.Ok(encoded):
        match password_verify_argon2id(policy, encoded, password_bytes):
            case PasswordVerifyResult.Matched(needs_rehash):
                pass_do_nothing
            case PasswordVerifyResult.Rejected(reason):
                pass_do_nothing
    case PasswordHashResult.Err(reason):
        pass_do_nothing
```

### 8. Streaming Hashing & SHAKE-256 (`Sha512Hasher`, `Blake3Hasher`, `shake256_bytes`)

```simple
use std.common.crypto.sha512.{sha512_hasher_new}
use std.common.crypto.blake3.{blake3_hasher_new}
use std.common.crypto.sha3.{shake256_bytes}

var h512 = sha512_hasher_new()
h512.update(chunk1)
h512.update(chunk2)
val digest512 = h512.finalize()

var hb3 = blake3_hasher_new()
hb3.update(chunk1)
val digest_b3 = hb3.finalize()

val xof32 = shake256_bytes(seed_bytes, 32)
```

### 9. Checked ML-KEM-1024 Encapsulation (`FIPS 203`)

```simple
use os.crypto.ml_kem.{ml_kem_1024_encaps_checked}

match ml_kem_1024_encaps_checked(peer_ek1568, random_m32):
    case Ok((shared_secret32, ciphertext1568)):
        pass_do_nothing
    case Err(reason):
        # Rejects wrong-length or non-canonical ek (coeff >= 3329) fail closed
        pass_do_nothing
```

### 10. NVFS v2 Encryption & TUF v2 Versioned Verification

- **Storage encryption (`src/os/services/nvfs/core/encryption_v2.spl`):** Requires 32-byte non-zero CSPRNG entropy (`nvfs_v2_accept_entropy`), derives keys via `hkdf_sha512`, seals blocks with `nvfs_v2_seal_record` (`AES-256-GCM` + partitioned writer nonce counters + snapshot-rollback detection), and supports resumable journaled migration (`NvfsMigrationJournalV2`).
- **Update authentication (`src/os/services/update/tuf_versioned_v2.spl`):** Reads v1 (`Ed25519` + `SHA-256`), v2 (`ML-DSA-87` + `SHA-512`), and dual-root rotation (`tuf_v2_verify_dual_root_rotation`), enforces monotonic `TufRollbackFloor`, and rejects schema `> 2` with `TUF_V2_UPGRADE_REQUIRED`.

### 11. SPK release signing and first install (`purpose` IDs: `release-digest`, `sign`, `offline-root-sign`)

Package releases and WP6 self-installers authenticate through `std.common.crypto.purpose` (`HighMargin` policy: `release-digest -> sha512`, `sign -> ml-dsa-87` or dual `ed25519+ml-dsa-87`, `offline-root-sign -> slh-dsa-sha2-256s`) and `app.pkg.registry_trust_v2`. Never trust keys or checksums shipped solely inside an unverified download; bootstrap trust in the outer setup via OS code signing or an externally pinned root key and detached signed v2 metadata.

1. **Signed offline archive example (`ML-DSA-87` + streaming `SHA-512`):**

```simple
use std.common.crypto.purpose.{
    ReleaseManifestV1, streaming_release_digest_new,
    sign_release_manifest_ml_dsa_87, verify_release_manifest_ml_dsa_87_digest
}
use app.pkg.digest_contract.{package_file_dual_digest_streaming}
use app.pkg.registry_trust_v2.{
    SpkReleaseMetadataV2, SpkTrustKeysV2, default_v2_trust_floor,
    verify_spk_release_v2_streaming
}

val floor = default_v2_trust_floor(1, 1)
val verified = verify_spk_release_v2_streaming(
    "/opt/offline/objects/sha512/my_pkg.spk", 536870912,
    meta_v2, floor, pinned_keys,
    "simple.official", "@alice/sdk", "distribution", "aarch64-unknown-linux-gnu",
    now_unix, [], mldsa_sig
)
```

2. **Independently authenticated WP6 installer example (`ed25519+ml-dsa-87` dual signature):**
   - Outer setup digest (`meta_v2.outer_digest`, `sha512`) and inner canonical archive digest (`meta_v2.inner_digest`, `sha512`) are bound together in detached signed metadata verified against an independently provisioned root before `spk-installer/1` unpacks `installer/package.spk`.

3. **Negative case (archive and adjacent checksum both replaced):**
   - An attacker replaces both `my_pkg.spk` and its adjacent `.sha256` / `.sha512` checksum file without the pinned `ML-DSA-87` / dual signing key.
   - `verify_spk_release_v2_streaming` computes the actual SHA-512 over `my_pkg.spk`, rejects the forged manifest/signature (`policy_verification_failed`), and leaves the active generation pointer untouched.
   - Once `RegistryTrustFloorV2.min_schema_version == 2` is pinned, offering a v1 (`schema_version: 1`) manifest or downgraded `ed25519`-only signature fails closed with `policy_downgrade_schema` / `policy_downgrade_signature_suite`, even on offline/cache hits.
