# Secure Cryptography in Simple

**Machine-readable policy:** `config/crypto/policy_registry_v1.sdn`
**Architecture:** `doc/04_architecture/crypto/pure_simple_cryptography_and_secure_coding.md`
**Agent skill (SEQ):** `doc/00_llm_process/feature_expert/secure_crypto/skill.md`

> **Status separation (`release/1.0.0`):**
> - **Normative target (post-qualification):** New Simple-controlled formats target `SHA-512`, `HMAC-SHA-512`, `HKDF-SHA-512`, `ML-KEM-1024`, `ML-DSA-87`, `AES-256-GCM`, and `Argon2id` (with `ML-KEM-768` and `ML-DSA-65` as explicit balanced options).
> - **Observed on `release/1.0.0`:** Pure-Simple scalar cores exist for hashes, MAC/KDF (`hkdf_sha512`), `Argon2id`, `AES-256-GCM`, `Ed25519`, `ML-KEM-768/1024`, `ML-DSA-44/65/87`, and `SLH-DSA`. Purpose wrappers live in `std.common.crypto.purpose` and `std.common.crypto.typed`.
> - **Open before production promotion (M1–M5):** External NIST ACVP vector verification for `ML-DSA-65/87` and full `SLH-DSA-SHA2-256s`, native CPU SIMD / GPU parity benchmarks, TLS 1.3 / SSH PQ handshake wiring, and M4 NVFS AES-256-GCM migration (legacy NVFS writes are quarantined via `nvfs_production_writes_admitted() == false`).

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

### 4. Signed Release Manifest Verification (`SHA-512` + `Ed25519` baseline)

```simple
use std.common.crypto.purpose.{
    ReleaseManifestV1, VerifyReleaseResult,
    release_digest_sha512, verify_release_manifest_ed25519
}

# Build manifest from release_digest_sha512(image_bytes) and verify against pinned root:
val res = verify_release_manifest_ed25519(trusted_pk, "rel-root-2026", 1, manifest, signature, image_bytes)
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

### 6. Key Derivation (`HKDF-SHA-512`)

```simple
use std.common.crypto.hkdf.{hkdf_sha512}
val session_key = hkdf_sha512(salt, shared_ikm, context_info, 32)
```
