# Feature Requirements: `Immutable<T>` / `RevisionImmutable<T>` / `FrozenImmutable<T>` & `@support_async_immutable` Zero-Copy Concurrent Sharing

**Date:** 2026-12-08
**Feature Slug:** `carbon_immutable_async_sharing`
**Status:** Approved Requirements (Selected Options: **F1-A + F2-A + F3-A**, reconciled 1:1 with `P0..P7`, `C1..C5`, `node_attributes_release_bootstrap_2026-11-29.md`, and PR `#15374`)
**Authoritative Parent Plans:**
- [immutable_views_async_init_revisions_2026-11-13.md](../../03_plan/compiler/data/immutable_views_async_init_revisions_2026-11-13.md)
- [node_attributes_release_bootstrap_2026-11-29.md](../../03_plan/compiler/data/node_attributes_release_bootstrap_2026-11-29.md)
- [pseudo_immutable_cache_impl_plan.md](../../03_plan/compiler/cache/pseudo_immutable_cache_impl_plan.md)
- [data_attributes_program_progress_2026-11-07.md](../../08_tracking/data_attributes_program_progress_2026-11-07.md)

**Related Docs:**
- [Local Research](../../01_research/local/carbon_immutable_async_sharing.md)
- [Domain Research](../../01_research/domain/carbon_immutable_async_sharing.md)
- [NFR Requirements](../nfr/carbon_immutable_async_sharing.md)
- [Architecture](../../04_architecture/compiler/carbon_immutable_async_sharing.md)
- [Detail Design](../../05_design/compiler/data/carbon_immutable_async_sharing_design_v1.md)
- [Implementation Plan](../../03_plan/compiler/data/carbon_immutable_async_sharing_plan_2026-12-08.md)
- [System Test Plan](../../03_plan/sys_test/carbon_immutable_async_sharing.md)
- [Agent Tasks](../../03_plan/agent_tasks/carbon_immutable_async_sharing.md)

---

## 1. Selected Scope Summary

The user accepted all recommended options (**F1-A + F2-A + F3-A**), reconciled strictly onto the repository's existing contracts:
1. **F1-A (P1 `# DESUGARED` Migration, Imported Surface Completeness & Default-On Flip):** Complete imported constructor default/requiredness/async-eligibility metadata in `required_field_init_v1.spl` (`sites_unjudged -> 0`) and exported callable readiness across module/generic/trait boundaries; fix statement-start `await x.f` HIR lowering (`parser_stmts.spl`); extend `E_ATTR_NOT_READY` across views/aliases; add cached `init_capability_escape_mode_reload_v1()`; migrate all ~146 `# DESUGARED` `has_<f>` compiler rows (`206` markers across 26 classes + 9 plain classes) to `T?` / defaults; pass the Phase-3 bootstrap Default-On Rule (`PERF-01`); flip `SIMPLE_REQUIRED_INIT_CHECK="error"` and `SIMPLE_INIT_CAPABILITY_ESCAPE="on"` default-on.
2. **F2-A (P3 Runtime Wait/Wake Under Existing `AsyncInitRegistryV1` / `phase_cell_*_v1`):** Keep `phase_cell_*_v1` (`node_lifecycle_contracts.spl`) and `AsyncInitRegistryV1` (`async_init_registry_v1.spl`) as the **single** authoritative write-once state machine (no second state machine). Add numeric-ID slot indexing and an `AsyncInitWaitPortV1` runtime wait/wake adapter backed by inline 32-bit `uint32_t` futex/`WaitOnAddress` subwords (`rt_phase_cell_wait_u32_v1` / `rt_phase_cell_wake_v1`) + `async_host` `Waker` / `fiber_sched_wake` wakers, terminal attempt failure semantics, and `parallel_commit_publish_envelopes` parent-authoritative commit.
3. **F3-A (W2c/W8 Dual SDN + `canonical_cache_codec_v1` Kind `6` `MAP_SHARED` & `REV-01` SCV Pins):** Keep `frozen_immutable_codec_v1.spl` (`FROZEN_IMMUTABLE_SNAPSHOT_SCHEMA_V1`) for canonical SDN snapshots; implement `REV-02` binary pointer-free payloads as `canonical_cache_codec_v1.spl` **kind id `6`** + CAS tag + `.spab` (`0x0900` set-once bitmap) / `FPT1`/`FPT2`/`TLDRP1` `MAP_SHARED` slabs via `PersistentMappedFileViewV1` and PR `#15374`'s `frozen_provider_mmap_v1.spl`; bind `REV-01` (`RevisionImmutable<T>`) directly to `scv_compile_snapshot_lease_pin_v1` / `..._unpin_v1` (`SIMPLE_SCV_PIN_MAX`) and `ProviderPinLeaseV1`; adopt `@support_async_immutable` + `FrozenImmutable<T>` on `AstPoolSnapshotV1`, `HirColumnArenaV1`, and `GenericTemplateEntryV1.open_needs` / `DirectoryTldrSourceSnapshotV2`.

---

## 2. Functional Requirements (`REQ-IAS-*` Bound to Existing Acceptance IDs)

| ID | Existing Plan IDs | Requirement | Acceptance Criteria |
|---|---|---|---|
| **REQ-IAS-001** | `IMM-01`, `IMM-02`, `IMM-03`, `IMM-04` (W2c) | Complete `Immutable<T>` / `RevisionImmutable<T>` / `FrozenImmutable<T>` capability projection, `.immutable()` / `.snapshot()` / `.frozen_copy()` constructors (incl. class-typed detached copy), and return/field capability propagation. | Field/index writes and `me` method calls on all three read-only handles emit `E_IMMUTABLE_WRITE`; `var` alias to `RevisionImmutable`/`FrozenImmutable` emits `E_FROZEN_ALIAS`; external mutable alias updates remain visible via `Immutable<T>` (`IAS-01`). |
| **REQ-IAS-002** | `P1`, `ATTR-01`, `ATTR-04` (W1b/W2b) | Complete imported constructor metadata (`sites_unjudged -> 0`) in `required_field_init_v1.spl`, migrate all ~146 `# DESUGARED` compiler rows (`206` markers) + 9 plain classes to `T?` / defaults, satisfy Default-On Rule (`PERF-01`), and flip `SIMPLE_REQUIRED_INIT_CHECK` default to `"error"`. | `census_required_field_init` reports `0` compiler rows; imported constructors with valid defaults pass and missing required fields fail with `E_ATTR_REQUIRED_UNINIT`; Stage 2 + Stage 3 bootstrap passes (`IAS-02`). |
| **REQ-IAS-003** | `ASY-01..05` (W2b P3) | Fix statement-start `await x.f` lowering (`parser_stmts.spl`), extend `E_ATTR_NOT_READY` across `Immutable<T>` views, aliases, and exported callables across module/generic/trait boundaries, add cached `init_capability_escape_mode_reload_v1()`, and flip `SIMPLE_INIT_CAPABILITY_ESCAPE` default to `"on"`. | Mutable inputs (`var`, `mut`, `me` self, `Ref`/`Ptr`, mutable closure) to `async_init(...)` emit `E_INIT_CAPABILITY_ESCAPE`; unawaited pending reads via local, alias, or `Immutable<T>` emit `E_ATTR_NOT_READY`; statement-start `await local.f` proves subsequent reads ready (`IAS-03`). |
| **REQ-IAS-004** | `ASY-06..08`, `C4` (W2b P3) | Extend `AsyncInitRegistryV1` + `phase_cell_*_v1` (single authoritative state machine; **no second state machine**) with numeric-ID slot indexing and `AsyncInitWaitPortV1` (`rt_phase_cell_wait_u32_v1` / `rt_phase_cell_wake_v1` + `Waker.wake()` / `fiber_sched_wake`), enforcing terminal attempt failure (retry requires owner authority + fresh identity) and `parallel_commit_publish_envelopes` commit. | Sync-only types allocate `0` phase cells; concurrent fiber and OS thread waiters wake exactly once in 100% parity with `phase_cell_*_v1`; cycle check rejects before park (`E_ASYNC_INIT_CYCLE`); stale epoch/attempt/retired handles fail closed (`E_ASYNC_INIT_STALE`) (`IAS-04`). |
| **REQ-IAS-005** | `IMM-04`, `REV-02`, `S3-4..S3-6` (W8/P0 A.11) | Keep `frozen_immutable_codec_v1.spl` canonical SDN (`FrozenImmutableSnapshotV1`, `FrozenImmutablePinV1`, `FrozenImmutableTypedSnapshotV1`); add `canonical_cache_codec_v1.spl` **kind id `6`** + CAS tag (`verified_cas_store.spl`) and pointer-free `.spab` (`0x0900` set-once bitmap) / `FPT1`/`FPT2`/`TLDRP1` `MAP_SHARED` integration via `PersistentMappedFileViewV1` and `frozen_provider_mmap_v1.spl` (`frozen_provider_mmap_attach_v1`). | Canonical SDN round-trips deterministically; `kind id 6` binary payload maps read-only zero-copy across `N >= 4` processes with zero raw pointers, identical reads, and fail-closed `E_FROZEN_TAMPERED` / `E_FROZEN_SCHEMA_MISMATCH` / `E_FROZEN_TYPE_ARGS_MISMATCH` / `E_FROZEN_REVISION_STALE` (`IAS-05`). |
| **REQ-IAS-006** | `IMM-03`, `REV-01` (W8) | Bind `RevisionImmutable<T>` (`.snapshot()`) and `src/app/simple_lsp_mcp/` document sessions directly to existing `scv_compile_snapshot_lease_pin_v1` / `..._unpin_v1` (`SIMPLE_SCV_PIN_MAX`, `scv_compile_snapshot_pin_warning_v1`) and `ProviderPinLeaseV1` (`frozen_provider_table_v1.spl`) — no separate lease table. | Multiple pinned revisions (`rev_a`, `rev_b`) remain readable across concurrent LSP edits and `scv_compile_snapshot_retain_newest_v2` GC while unpinned `rev_c` is reclaimed; exceeding `SIMPLE_SCV_PIN_MAX` refuses without evicting active pins; dead-PID pins are reaped (`IAS-06`). |
| **REQ-IAS-007** | `ATTR-02`, `ATTR-03`, `ATTR-05`, `S3-F1` | Adopt `@support_async_immutable`, `AsyncInitRegistryV1` wait port, and `FrozenImmutable<T>` (`kind id 6` / `.spab` `MAP_SHARED`) on `AstPoolSnapshotV1` (`ast_pool_snapshot_v1.spl`), `HirColumnArenaV1` (`hir_column_arena_v1.spl`), and `GenericTemplateEntryV1.open_needs` / `DirectoryTldrSourceSnapshotV2` (`generic_tldr_view_v1.spl`), reusing `data_schema_*_v3.spl` + `DataSemanticTypeIdentityV1`. | AST/HIR/TLDR tables produce byte-identical HIR/MIR digests across single-process and multi-worker `MAP_SHARED` builds with zero full-blob deserialized copies per worker (`IAS-07`). |
| **REQ-IAS-008** | Carbon 16-Pack & Slim-Core | Enforce `simple.carbon-lib-packs/v1` boundaries (`compiler_hir` depends strictly on `compiler_front + simple_common`; `simple_nogc_sync_mut` depends on `simple_common + simple_nogc_sync_immut + simple_nogc_async_mut`; `src/lib/scv/` stays standalone) and keep new modules off `default_composition` / `cli/main.spl` slim-core closures. | `build-carbon-libs.shs --check-versions` passes with 0 cycles; `slim_core_closure_ratchet_spec.spl` passes (`DEFAULT_COMPOSITION_CLOSURE_CEILING = 26`, `CLI_MAIN_CLOSURE_CEILING = 1669`). |

---

## 3. Out of Scope (Explicitly Excluded)

- Runtime mutable container auto-switching (`W9` / `P6` `ContainerPolicy.selection = runtime`) remains deferred behind W6–W8 evidence.
- C9 GPU device-memory placement / GPU `PhaseCell` kernels remain excluded.
- Replacing `frozen_immutable_codec_v1.spl` canonical SDN or `phase_cell_*_v1` / `async_init_registry_v1.spl` is forbidden.
