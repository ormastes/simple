# Architecture: `Immutable<T>` / `RevisionImmutable<T>` / `FrozenImmutable<T>` & `@support_async_immutable` Zero-Copy Concurrent Sharing

**Date:** 2026-12-08
**Feature Slug:** `carbon_immutable_async_sharing`
**Status:** Architecture Specification (reconciled onto `P0..P7`, `C1..C5`, `node_attributes_release_bootstrap_2026-11-29.md`, PR `#15374`, `parallel-ownership`, and `simple.carbon-lib-packs/v1`)
**Authoritative Parent Plans:**
- [immutable_views_async_init_revisions_2026-11-13.md](../../03_plan/compiler/data/immutable_views_async_init_revisions_2026-11-13.md)
- [node_attributes_release_bootstrap_2026-11-29.md](../../03_plan/compiler/data/node_attributes_release_bootstrap_2026-11-29.md)
- [pseudo_immutable_cache_async_build_design.md](../../05_design/compiler/cache/pseudo_immutable_cache_async_build_design.md)
- [parallel_ownership_model.md](../language/parallel_ownership_model.md)

---

## 1. Architectural Thesis & Non-Duplication Rule

Per `immutable_views_async_init_revisions_2026-11-13.md:28` and `node_attributes_release_bootstrap_2026-11-29.md:79-85`, this architecture introduces **zero** parallel once-only state machines, **zero** duplicate frozen codecs, and **zero** disconnected revision lease tables:

1. **Three Distinct Capability Contracts (`W2c`):**
   - `Immutable<T>`: live read-only projection (writes/mutations emit `E_IMMUTABLE_WRITE`; observes external synchronized writes; NOT `Send`/`Share` across threads without sync).
   - `RevisionImmutable<T>`: logically pinned revision handle (writes emit `E_IMMUTABLE_WRITE`; `var` alias emits `E_FROZEN_ALIAS`; protected from reclamation by SCV `scv_compile_snapshot_lease_pin_v1` / `ProviderPinLeaseV1`).
   - `FrozenImmutable<T>`: permanently immutable value/artifact (`val` / detached copy / CAS sealed payload via `frozen_immutable_codec_v1.spl` SDN or `canonical_cache_codec_v1.spl` **kind id `6`** + `.spab` `0x0900` / `FPT1` `MAP_SHARED` via `PersistentMappedFileViewV1` and `frozen_provider_mmap_v1.spl`).
2. **One Write-Once Async Init State Machine (`P3` / `W2b`):**
   - `phase_cell_*_v1` (`src/compiler/00.common/data/node_lifecycle_contracts.spl`) + `AsyncInitRegistryV1` (`src/compiler/00.common/data/async_init_registry_v1.spl`) remain the **single authoritative state machine**.
   - Runtime scalability adds only numeric-ID slot indexing and an `AsyncInitWaitPortV1` wait/wake bridge (`rt_phase_cell_wait_u32_v1` / `rt_phase_cell_wake_v1` + `async_host` `Waker` / `fiber_sched_wake`) whose transitions agree 100% with `phase_cell_*_v1`.

| Capability | Write via Handle | Observe External Mutation | Cross-Thread / Cross-Process Share | Authoritative Existing Owner |
|---|---|---|---|---|
| `Immutable<T>` | **No** (`E_IMMUTABLE_WRITE`) | **Yes** (same owner domain) | **No** (`E_INIT_CAPABILITY_ESCAPE` if captured by async producer) | `hir_lowering/types.spl`, `statements.spl` |
| `RevisionImmutable<T>` | **No** (`E_IMMUTABLE_WRITE`, `E_FROZEN_ALIAS`) | **No** (pinned to revision `R`) | **Yes (Read-Only within SCV/provider pin)** | `scv_compile_snapshot_lease_pin_v1`, `ProviderPinLeaseV1` |
| `FrozenImmutable<T>` | **No** (`E_IMMUTABLE_WRITE`, `E_FROZEN_ALIAS`) | **No** (permanently immutable) | **Yes (Zero-Copy `Share` across threads & processes)** | `frozen_immutable_codec_v1.spl` (SDN), `canonical_cache_codec_v1.spl` kind id `6` + `frozen_provider_mmap_v1.spl` (`MAP_SHARED`) |

---

## 2. MDSOC Layer Architecture, Carbon 16-Pack Boundaries & Slim-Core Ratchet

Under `config/build/carbon_lib_packs.sdn` (`simple.carbon-lib-packs/v1`), all extensions MUST respect the acyclic 16-pack DAG and slim-core closure ceilings:

```mermaid
flowchart TD
    P_COMMON["simple_common (src/lib/common)\nTransferEnvelopeV1, ResultEnvelopeV1, FiberSchedV1, Sha256, SdnStrict"]
    P_NOGC_SIM["simple_nogc_sync_immut\nPersistent containers, VersionedSnapshot"]
    P_NOGC_AIM["simple_nogc_async_immut\nAtom, CAS"]
    P_NOGC_AM["simple_nogc_async_mut\nAsyncInitWaitPortV1, async_host Waker, PackedBlobView"]
    P_NOGC_SM["simple_nogc_sync_mut\nAtomicI64, PersistentMappedFileViewV1, ReadOnlyFileViewV1"]
    LIB_SCV["src/lib/scv (outside 16-pack core)\nscv_compile_snapshot_lease_pin_v1, SIMPLE_SCV_PIN_MAX"]

    C_FRONT["compiler_front (00.common + 10.frontend + 15.blocks)\nNodeConstructionFactsV1, phase_cell_*_v1, AsyncInitRegistryV1,\nFrozenImmutableSnapshotV1, canonical_cache_codec_v1 (kind 6), AstPoolSnapshotV1"]
    C_HIR["compiler_hir (20.hir..35.semantics)\nRequiredInitCollectorV1, InitCapabilityScanV1,\nfrozen_provider_mmap_v1, HirColumnArenaV1"]
    C_MIR["compiler_mir (50.mir..60.mir_opt)\nBorrow/NLL escape proofs, ready-dominance elimination"]
    C_DRV["compiler_driver (80.driver + 85.mdsoc + 99.loader)\nDriver HIR/TLDR cache, verified_cas_store, MDSOC ports"]
    APP_LSP["App Layer (src/app/simple_lsp_mcp)\nMulti-revision LSP document pins (REV-01)"]

    P_COMMON --> P_NOGC_SIM
    P_COMMON --> P_NOGC_AIM
    P_COMMON --> P_NOGC_AM
    P_COMMON --> P_NOGC_SM
    P_NOGC_AIM --> P_NOGC_AM
    P_NOGC_SIM --> P_NOGC_SM
    P_NOGC_AM --> P_NOGC_SM

    P_COMMON --> C_FRONT
    P_NOGC_SM --> C_FRONT
    P_NOGC_AM --> C_FRONT

    C_FRONT --> C_HIR
    P_COMMON --> C_HIR
    C_FRONT --> C_MIR
    C_HIR --> C_MIR
    C_MIR --> C_DRV
    C_HIR --> C_DRV
    C_FRONT --> C_DRV
    P_NOGC_SM --> LIB_SCV
    LIB_SCV --> APP_LSP
    C_DRV --> APP_LSP
```

### Carbon 16-Pack & Slim-Core Closure Boundary Rules

Per `config/build/carbon_lib_packs.sdn` (`simple.carbon-lib-packs/v1`) and `test/01_unit/compiler/driver/slim_core_closure_ratchet_spec.spl`:
- `compiler_hir` (`20.hir..35.semantics`) depends **strictly** on `compiler_front + simple_common` (`carbon_lib_packs.sdn:38`) and MUST NOT add direct imports from `simple_nogc_sync_mut` or `simple_nogc_async_mut`.
- `simple_nogc_sync_mut` depends on `simple_common + simple_nogc_sync_immut + simple_nogc_async_mut` (`carbon_lib_packs.sdn:30`, NOT `simple_nogc_async_immut`).
- `src/lib/scv/` is a standalone library outside the 16 packs and is NOT assigned to `simple_nogc_sync_mut`; `REV-01` pin logic stays in `src/lib/scv/compile_snapshot_retention_v1.spl` + `src/app/simple_lsp_mcp/`.
- **Slim-core closure ceilings:** All new runtime wait-port, kind-id-6 codec, and SCV pin-binding helpers MUST stay outside the `default_composition` (`DEFAULT_COMPOSITION_CLOSURE_CEILING = 26`) and `core_host_slim` / `cli/main.spl` (`CLI_MAIN_CLOSURE_CEILING = 1669`) static closures.

| Pack / Library | Owned Modules for This Feature | Forbidden Dependencies |
|---|---|---|
| `simple_common` | `structural/transfer/`, `structural/parallel_commit/` (`parallel_commit_publish_envelopes`, `ParallelCommitReceiptV1`, `ResultEnvelopeV1`), `task_runner/fiber_scheduler.spl` (`FiberSchedV1`), `sdn/strict_v1.spl`, `crypto/sha256` | Zero upward deps (`none`) |
| `simple_nogc_async_mut` | `async/async_init_wait_port_v1.spl`, `async_host/{waker,scheduler}.spl` (`Waker`, `HostTaskContext`), `sosix/packed_blob_view.spl` | Must not import `compiler_*` or `gc_*` |
| `simple_nogc_sync_mut` | `atomic.spl` (`AtomicI64`, `rt_par_atomic_*`), `io/read_only_file_view.spl` (`PersistentMappedFileViewV1`), depends on `simple_common + simple_nogc_sync_immut + simple_nogc_async_mut` | Must not import `compiler_*` or `gc_*`; does not own `src/lib/scv/` |
| `src/lib/scv/` (standalone lib) | `compile_snapshot_retention_v1.spl` (`scv_compile_snapshot_lease_pin_v1`, `scv_compile_snapshot_lease_unpin_v1`, `SIMPLE_SCV_PIN_MAX`) | Must not import `compiler_hir+` or `gc_*` |
| `compiler_front` | `00.common/data/{node_lifecycle_contracts,async_init_registry_v1,frozen_immutable_codec_v1,data_schema_contracts_v3,data_semantic_type_identity_v1}.spl`, `00.common/cache_contract/{canonical_cache_codec_v1,generic_tldr_view_v1}.spl`, `10.frontend/snapshot/ast_pool_snapshot_v1.spl` | Must not import `20.hir+`, `80.driver`, `85.mdsoc` |
| `compiler_hir` | `20.hir/hir_lowering/{required_field_init_v1,types,statements}.spl`, `20.hir/{hir_definitions,hir_column_arena_v1,frozen_provider_table_v1,frozen_provider_mmap_v1}.spl` | Strictly `compiler_front + simple_common` only; no new `simple_nogc_sync_mut` / `simple_nogc_async_mut` imports |
| `compiler_mir` | `50.mir/` lowering of ready-proven fields, `55.borrow/borrow_check/` escape + `Immutable<T>` alias boundary | Must not import `80.driver` |
| `compiler_driver` | `80.driver/{driver_hir_cache,cache/cas/verified_cas_store}.spl`, `85.mdsoc/` phase-cell & SCV pin adapters | Routes via MDSOC ports only |

---

## 3. `parallel-ownership` Integration & Boundary Classification

Every boundary crossing follows `.agents/skills/parallel-ownership/SKILL.md` rules 1–11:

| Crossing Boundary | Input Capability | Output Capability | Authoritative Mechanism |
|---|---|---|---|
| Same-thread helper read | `Immutable<T>` | Value / `Immutable<U>` | Zero-cost HIR projection (`T` layout) |
| Async field producer args (`async_init(...)`) | **Immutable values only** (`val`, literal, `FrozenImmutable<T>`, `RevisionImmutable<T>`) | Single-use `AsyncInitProducerPermitV1` -> `AsyncInitRegistryV1` | `InitCapabilityScanV1` (`E_INIT_CAPABILITY_ESCAPE`) |
| Task / Worker read of AST, HIR, TLDR | `FrozenImmutable<T>` (`Share`) | Worker-local `ResultEnvelopeV1` | `canonical_cache_codec_v1.spl` kind id `6` + `.spab` (`0x0900`) / `FPT1` (`frozen_provider_mmap_attach_v1`) over `PersistentMappedFileViewV1` (`MAP_SHARED`) |
| Worker commit back to parent | Child-created isolated output | Owner validates `base_revision`, `epoch`, `attempt`, deterministic order | `parallel_commit_publish_envelopes` / `ParallelCommitStateV1` / `ParallelCommitReceiptV1` / `AsyncInitRegistryV1` |
| LSP concurrent document queries (`REV-01`) | `RevisionImmutable<T>` | Read-only query result | Named SCV pin (`scv_compile_snapshot_lease_pin_v1` -> `receipts/<rev>.pin.<pid>`) + `ProviderPinLeaseV1` |

---

## 4. End-to-End Lifecycle & State Architecture

```mermaid
flowchart LR
    BUILD["1. Producer Construction\nNotInitNodeV1 (Single Owner)"] --> CHECK["2. HIR Static Gates\nE_ATTR_REQUIRED_UNINIT\nE_INIT_CAPABILITY_ESCAPE\nE_ASYNC_INIT_*"]
    CHECK -->|"Sync Complete"| FREEZE["4a. Freeze / Seal\nSDN (frozen_immutable_codec_v1)\nor Binary (kind id 6 + .spab / FPT1)"]
    CHECK -->|"Async Fields Bound"| CELL["3. AsyncInitRegistryV1 + phase_cell_*_v1\nAsyncInitWaitPortV1 (Cycle Check Before Park)"]
    CELL -->|"await field / phase"| WAKE["Waker / HostTaskContext / FiberSchedV1\nor rt_phase_cell_wait_u32_v1"]
    WAKE -->|"All Required Ready"| FREEZE
    FREEZE --> MAP["5. Zero-Copy Share\nfrozen_provider_mmap_attach_v1\nPersistentMappedFileViewV1 (MAP_SHARED)"]
    MAP --> REV["6. RevisionImmutable Pin\nscv_compile_snapshot_lease_pin_v1\n(Reclaim When Unpinned)"]
```

### Architectural Invariants
1. **Single Write-Once State Machine (I1):** `phase_cell_*_v1` (`node_lifecycle_contracts.spl`) and `AsyncInitRegistryV1` (`async_init_registry_v1.spl`) own all state transitions (`Pending -> Published | Failed`); runtime wait/wake (`AsyncInitWaitPortV1`) agrees 100% with them and performs **Promote-Then-Publish** (`Release` store only after payload/error promotion).
2. **Terminal Attempt Semantics (I2):** A failed attempt stays terminal for all attached waiters (`ProducerFailed`); retry requires explicit owner authority and a fresh `(attempt, identity)`.
3. **Cycle Check Before Park (I3):** Cycle detection runs before waiter registration so any dependency cycle returns `E_ASYNC_INIT_CYCLE` without hanging fibers or OS threads.
4. **Zero Cost When Unused (I4):** Types without `@support_async_immutable` allocate `0` `AsyncInitRegistryV1` slots and emit `0` runtime readiness branches.
5. **Pointer-Free Shared Blobs & Kind `6` (I5):** All cross-process frozen payloads use `canonical_cache_codec_v1.spl` **kind id `6`** + CAS tag (`verified_cas_store.spl`) or `.spab` (`0x0900`) / `FPT1` relative offsets (`frozen_provider_mmap_v1.spl`), failing closed on any raw address, truncation, or tamper.
