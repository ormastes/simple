# Domain Research — Distributed & Offloaded Large-App Native Codegen

**Feature Slug:** `carbon_large_app_offload_codegen`  
**Date:** 2026-12-08  
**Research Method:** Web search (`search_web`) across RBE/REAPI, Buck2, Bazel, `sccache-dist`, `icecc`, `distcc`, Go build cache (`ActionID` + export data), and Distributed ThinLTO.

---

## 1. Prior Art Synthesis

### 1.1 Remote Build Execution (Bazel REAPI & Buck2 "Build Without the Bytes")
- **Action Digest & Hermetic Inputs:** In REAPI and Buck2, every compile unit is identified by a cryptographic `Action` digest binding canonical compiler flags, target/toolchain identity, and a Merkle digest of its transitive input surface (never raw local paths).
- **Content-Addressable Storage (CAS) & Deferred Materialization:** Outputs are written to CAS keyed by content digest. Remote actions return only an `ActionResult` containing output digests and byte lengths. Downstream remote steps consume blobs directly from CAS by digest; the coordinator materializes bytes locally (`BatchReadBlobs` / pinned file ranges) only for artifacts actually required by the final local link ("Build Without the Bytes").
- **Relevance to Simple:** Maps directly onto `binary_object_cas.spl`, `ObjectHandoffDescriptorV1` (`OBJ_BACKING_PINNED_FILE_RANGE`, `payload_writes_on_hit == 0`), and the landed `LinkerTransportPlanV1` in `src/compiler/70.backend/linker/object_handoff_link_bridge_v1.spl` so offloaded `.o` files never bounce unnecessarily through intermediate coordinator buffers.

### 1.2 Go Compiler `ActionID` + Package Export Data
- **Interface-Only Downstream Compilation:** Go emits a unified package archive containing both machine code and compact **export data** (exported types, signatures, constants, and inlineable bodies). Importing package `B` reads only `A`'s export data without re-parsing or type-checking `A`'s private implementation.
- **Two-Digest Separation (`ActionID` vs `OutputID`):** Go separates the input `ActionID` (inputs + toolchain + flags + dependency `ActionID`s) from the artifact `OutputID`. When `A`'s private body changes without changing its export data, `A`'s `OutputID` changes (triggering relink) while `B`'s `ActionID` can reuse `A`'s interface summary.
- **Relevance to Simple:** Validates completing `PrebuiltSourceLayersV1` (`iface_digest` vs `spec_facts_digest` vs `source_digest`) in `sidecar_main.spl` and `prebuilt.spl`, so Carbon's 16 prebuilt packs achieve `parsed=0, typed=0, lowered=0, emitted=0` across consumer builds, and ordinary unit workers compile against frozen `.tldr`/`.hirkey` surfaces with `import_hir_lowered=0`.

### 1.3 `sccache-dist`, `icecc`, and `distcc` (Pre-Classified Offload vs Local Fallback)
- **`distcc` / `icecc` Lesson:** Shipping only preprocessed / self-contained translation units to remote workers works when the unit has zero hidden whole-program or local filesystem side effects; units needing local-only state (e.g., complex plugin/macro hooks or missing headers) must be classified upfront and kept local rather than failing mid-remote execution.
- **`sccache` + `sccache-dist` Lesson:** Combining local/shared CAS caching with remote worker offload ensures exact repeats short-circuit (`0` remote RPCs) while cache-missing pure translation units fan out across heterogeneous remote hosts bound to an explicit toolchain digest (`icecc`-style toolchain packaging or `ObservedExecutionEnvironment` verification).
- **Relevance to Simple:** Motivates a deterministic pre-dispatch classifier (`UnitOffloadClassifierV1`) that strictly separates `PURE_ORDINARY_OFFLOAD` units (offloadable locally or remotely) from `MACRO_BARRIER_LOCAL`, `AOP_WEAVE_LOCAL`, and `TLDR_FALLBACK_LOCAL` units, and enforces `RemoteCompletionEnvelopeV1` Ed25519 signature + `toolchain_digest` verification before admitting any remote `.o` into the local CAS/link.

### 1.4 Distributed ThinLTO & Bounded Memory Windows
- **Summary-First Partitioning:** ThinLTO separates lightweight summary resolution (coordinator/thin-link) from bounded parallel backend codegen workers, preventing single-process memory blowups on `1,000+` modules.
- **Relevance to Simple:** Mirrors Simple's problem where `NativeFileUnitProcessInvokerV1` or unsharded HIR/MIR balloons RSS (>8–83 GiB historically) unless workers receive a compact frozen surface/TLDR projection and retire MIR batches per unit (`SIMPLE_BATCH_MIR_RECLAIM=1` + process-level isolation).

---

## 2. Key Architectural Principles Derived for Simple

| Principle | External Precedent | Concrete Mapping in Simple |
|---|---|---|
| **One Canonical Action Identity** | Go `ActionID` + REAPI `ActionDigest` | `UnitActionKeyV1` binding `source_digest`, `iface_digest` closure, `spec_facts_digest`, `compiler_identity`, `target`, `profile`, `variant_id` (alongside `ConcreteTldrKey`, `DirFactsKey`, `PointcutMatchKey`, `MacroDefKey`, `MacroExpandKey`; `.rr` never a forward key input). |
| **Pre-Dispatch Offload Eligibility** | `distcc` preprocessing gate | `UnitOffloadClassifierV1` gating `PURE_ORDINARY_OFFLOAD` vs `MACRO_BARRIER_LOCAL` / `AOP_WEAVE_LOCAL` / `TLDR_FALLBACK_LOCAL`. |
| **Untrusted Worker, Verified CAS Handoff** | REAPI CAS + Buck2 deferred materialization | Workers sign `RemoteCompletionEnvelopeV1`; coordinator verifies Ed25519 + epoch + grant + CAS `sha256` before registering `ObjectHandoffDescriptorV1` in `LinkerTransportPlanV1`. |
| **Zero-Codegen Prebuilt Archives** | Go `.a` export data | `sidecar_main.spl` emits full `PrebuiltSidecarV1` with canonical `iface_digest` & `spec_facts_digest`; `prebuilt_admit_archive_v1` enforces `parsed=0, typed=0, lowered=0, emitted=0`. |
