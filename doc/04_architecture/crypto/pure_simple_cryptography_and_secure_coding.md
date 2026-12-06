# Pure Simple Cryptography, C Performance Parity, and Secure-Coding Architecture

**Target branch:** `release/1.0.0` · **Baseline:** `3e06dcf9` · **Machine-readable policy:** `config/crypto/policy_registry_v1.sdn`

## 1. Purpose and Normative Scope

Application authors MUST consume a small, purpose-based façade (`std.common.crypto.purpose` and `std.common.crypto.typed`) rather than assembling primitives directly. The library owns algorithm selection, key separation, framing, nonce ownership, and fail-closed verification.

This document separates:
- **Normative policy** (what new Simple-controlled formats MUST target once qualified),
- **Observed `release/1.0.0` status** (what is verified right now in-tree), and
- **Milestone targets** (what M1–M6 must qualify with independent vectors, leakage checks, and pinned C/GPU benchmarks before promotion).

No performance parity or constant-time claim is made without measured native execution on named hardware.

## 2. Dependency Direction and Layering

```text
Application / Service
  └─> Purpose Façade (std.common.crypto.purpose, std.lib.scv.hash_v1)
        └─> Policy & Typed Keys (config/crypto/policy_registry_v1.sdn, std.common.crypto.typed)
              └─> Algorithm Owner (src/lib/common/crypto/**, src/os/crypto/**)
                    └─> Scalar Oracle OR Qualified ISA/Accelerator Kernel
```

1. **Common kernel layer (`src/lib/common/crypto/**`, `src/lib/common/hash/**`)**: Lowest compatible no-GC layer usable from `nogc_async_mut`, `nogc_sync_mut`, `gc_async_mut`, and SimpleOS adapters. Leaf operations stay bounded and synchronous.
2. **Typed & purpose boundary**: Validates lengths, canonical encodings, algorithm IDs, key IDs, and rollback epochs before work proceeds. Errors are returned via concrete result enums (avoiding generic `Result<Struct, text>` until compiler generic struct lowering is resolved).
3. **Secret ownership & zeroization**: Secret buffers are uniquely owned, never implicitly formatted or logged, and cleared on success, error, cancellation, and rotation. Compiler-supported zeroization must be inspected in emitted native code before certifying secret-bearing optimized kernels.
4. **Lightweight hash-only closure**: SCV, compiler cache identity, and hash-table callers import `std.common.hash.*`, `std.common.crypto.blake3`, or `std.common.crypto.purpose` lookup helpers without pulling PQ signing or transport suites into the binary link closure.

## 3. Algorithm Selection Policy

- **High-margin Simple-controlled formats (post-qualification target):** `SHA-512`, `HMAC-SHA-512`, `HKDF-SHA-512`, `ML-KEM-1024`, `ML-DSA-87`, `AES-256-GCM`, `Argon2id`.
- **Balanced lower-bandwidth profile (explicit opt-in):** `ML-KEM-768`, `ML-DSA-65`.
- **Trusted local lookup:** `XXH3-64` (ephemeral buckets), `XXH3-128` (persistent lookup), `gxHash-128` (explicitly tagged local formats only). Never trust a fast fingerprint across an untrusted boundary without verifying exact bytes or a cryptographic identity.
- **Untrusted hash tables:** `SipHash-2-4` with private per-process/table random seed.
- **Native SCV content identity:** `BLAKE3-256` alongside explicit `SHA-256` interop aliases; distribution trust requires an authenticated manifest.
- **Offline root diversity:** `SLH-DSA-SHA2-256s` (and optional dual-signature policy requiring both `ML-DSA-87` and `SLH-DSA-SHA2-256s` over the same canonical manifest).
- **Protocol independence:** TLS 1.3, SSH, TUF, and existing artifact formats retain their registered wire algorithms and transcript schedules until protocol-specific migration completes.

## 4. Dual Backend, CPU SIMD, and GPU Acceleration

1. **Differential verification proof (`src/os/crypto/dual_backend.spl`):** Alpha/Beta dual-run diagnostics must never count an absent-oracle fallback as differential verification. Use `dual_backend_verify_both_bytes` when recording verification evidence so `both_ran == true` and `matched == true` are explicitly required.
2. **Scoped admission:** Every accelerated kernel is admitted per `(operation × parameter_set × backend × target)` only. Qualifying ML-KEM-768 NTT does not admit ML-KEM-1024 decapsulation or ML-DSA-87 verification.
3. **Portable scalar oracle:** Every admitted SIMD or GPU kernel keeps a qualified pure-Simple scalar implementation of the **same algorithm**. Failure to satisfy a required security policy fails closed rather than downgrading algorithms.
4. **GPU boundary:** Public hashing/verification (BLAKE3 trees, SHA batches, ML-DSA/SLH-DSA batch verification) is qualified before any secret-bearing GPU operation. Sweep batch sizes `1..1024` for both host-resident and device-resident buffers, record cold load separately, and store a conservative crossover table invalidated on driver/device/compiler changes.

## 5. C Performance Parity Protocol

- **Comparison unit:** One complete public operation on one pinned platform, provider, compiler backend, and input class.
- **Dual baselines:** Publish both portable-C (reference) and production-optimized C (e.g., OpenSSL / upstream xxHash / BLAKE3 / libargon2 / mlkem-native), recording the actual C ISA provider that ran.
- **Paired statistics:** Alternate A/B execution over at least 30 paired batches after warm-up on a quiet native runner. Let ratio `R = Simple / C`.
  - **At least as fast:** upper bound of paired 95% CI `<= 1.00`.
  - **Within 5%:** upper bound of paired 95% CI `<= 1.05`.
  - Wide intervals crossing the boundary are reported as inconclusive; wins are never averaged across algorithms.

## 6. Migration Order

1. Publish version-aware readers and verifier capability first (accepting legacy artifacts and new versioned artifacts).
2. Persist minimum accepted generation / rollback epoch across reboot; binary rollback must preserve the minimum epoch floor.
3. For NVFS encryption (`src/os/services/nvfs/core/encryption.spl`), production writes remain quarantined (`nvfs_production_writes_admitted() == false`) until CSPRNG key generation, HKDF-SHA-512 derivation, AES-256-GCM sealing, atomic monotonic nonce allocation, and journaled versioned copy-verify-cutover migration are implemented and verified.
