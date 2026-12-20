# Pure Simple Cryptography & Secure-Coding Roadmap (`release/1.0.0`)

- **Architecture:** `doc/04_architecture/crypto/pure_simple_cryptography_and_secure_coding.md`
- **Policy Registry:** `config/crypto/policy_registry_v1.sdn`
- **Guide:** `doc/07_guide/crypto/secure_coding.md`
- **SEQ Skill:** `doc/00_llm_process/feature_expert/secure_crypto/skill.md`
- **Sidecar Lanes:** `N/A` (direct single-lane implementation for M0+M1+M2 foundation; future M3–M5 hardware lanes split by ISA/device)
- **Merge Owner / Final Reviewer:** Active session maintainer on `release/1.0.0`

## Milestones & Exit Conditions

| Milestone | Scope | Status on `release/1.0.0` | Exit Condition |
|---|---|---|---|
| **M0 · Inventory & Publication** | Source inventory, SDN policy registry, architecture doc, task picker, SEQ routing & wiki entry | **Landed (this wave)** | `policy_registry_v1.sdn`, `secure_coding.md`, `secure_crypto/skill.md`, `llm_wiki.md`, and `knowledge_registry.sdn` routing spec pass. |
| **M1 · Reference Correctness** | Fix ML-DSA `c_tilde` widths (32/48/64), canonical hint unpacking, input length guards, XOF continuations, external `ctx` framing; add HKDF-SHA-512; add dual-backend proof-both-ran receipt; quarantine legacy NVFS writes | **Partial (ML-DSA fixes, HKDF-SHA-512, dual-backend receipt, NVFS quarantine landed; external NIST ACVP & full SLH-DSA-256s vectors open)** | External NIST ACVP vector suite passes for ML-KEM-768/1024, ML-DSA-44/65/87, SLH-DSA-SHA2-256s; CSPRNG entropy failure and compiler-verified zeroization pass native inspection. |
| **M2 · Public API & Scalar Performance** | Purpose-based façade (`std.common.crypto.purpose`), policy audit (`policy_audit.spl`), borrowed-span hot paths, portable-C & optimized-C baseline harness | **Foundation landed (`purpose.spl` + `policy_audit.spl`); borrowed-span zero-copy & C baseline suite open** | Callers migrate to purpose façade; small hash users maintain small link closure; paired scalar-vs-C baseline rows published. |
| **M3 · Native CPU SIMD** | x86-64 (AVX2/AES-NI/PCLMUL) & AArch64 (NEON/AES/PMULL) kernels, leakage (`dudect`-style) and paired CI `<= 1.00` / `<= 1.05` rows | **Open** | Per-(op × param × backend × target) differential, leakage, and paired benchmarks pass on pinned Linux x86-64 and ARM64 hosts. |
| **M4 · Protocol & Storage Migration** | TLS 1.3 PQ hybrid handshake, SSH hybrid wire codec, TUF/registry versioned manifests & root rotation, NVFS AES-256-GCM + atomic nonce + resumable migration | **Open (NVFS writes quarantined in M1)** | Real connect/accept, rollback-resistant manifest verification, and interrupted NVFS migration specs pass. |
| **M5 · GPU Provider Packages** | Public verification/hash batching first (CUDA / Vulkan / Metal), crossover table (`1..1024`), same-device parity vs cuPQC | **Open** | End-to-end batch verification, reset/cancellation handling, and crossover receipts published. |
| **M6 · Regression & Release Control** | CI policy enforcement across app trees, compiled guide examples as acceptance fixtures, target-scoped release notes | **Partial (`policy_audit.spl` & routing spec landed; CI wiring open)** | CI fails newly introduced `SEQ-001..004` violations; all guide examples compile and pass. |
