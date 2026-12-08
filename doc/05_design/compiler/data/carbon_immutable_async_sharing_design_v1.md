# Detail Design v1: `Immutable<T>` / `RevisionImmutable<T>` / `FrozenImmutable<T>` & `@support_async_immutable` Zero-Copy Sharing

**Date:** 2026-12-08
**Feature Slug:** `carbon_immutable_async_sharing`
**Architecture:** [carbon_immutable_async_sharing.md](file:///home/yoon/dev/simple-carbon-immutable-async/doc/04_architecture/compiler/carbon_immutable_async_sharing.md)
**Reconciled Against:** `immutable_views_async_init_revisions_2026-11-13.md`, `immutable_views_async_init_p0_inventory_2026-11-13.md`, `node_attributes_release_bootstrap_2026-11-29.md`, `pseudo_immutable_cache_async_build_design.md`, and PR `#15374` (`frozen_provider_mmap_v1.spl`).

---

## 1. Startup Path & Gate Configuration

### 1.1 Compiler / Driver Startup Path
1. **Env Latch (Read-Once Per Process):**
   - `required_init_check_mode_v1()` (`src/compiler/20.hir/hir_lowering/required_field_init_v1.spl:83`) reads `SIMPLE_REQUIRED_INIT_CHECK` once per process (post-migration default flips from `"off"` -> `"error"`, keeping `"warning"`/`"off"` only as explicit emergency overrides).
   - `init_capability_escape_enabled_v1()` (`required_field_init_v1.spl:49-50`) is **currently uncached** (calls `env_get_opt(INIT_CAPABILITY_ESCAPE_ENV) ?? ""` on every check). Lane 3 adds the cached-state latch (`0=unread, 1=off, 2=on`) plus `init_capability_escape_mode_reload_v1()` for tests (matching `required_init_check_mode_reload_v1()`), and Lane 4 flips the default to `"on"` alongside `SIMPLE_REQUIRED_INIT_CHECK`.
   - `driver_hir_cache.spl` (`_hir_cache_env_switches_text_v1`, line 468) folds both `SIMPLE_REQUIRED_INIT_CHECK` and `SIMPLE_INIT_CAPABILITY_ESCAPE` into the HIR cache key when non-default and bumps the HIR key tag upon default flip so stale `"off"`-era artifacts are never reused.
2. **LSP / Query Server Startup Path (`simple_lsp_mcp`):**
   - Binds directly to `src/lib/scv/compile_snapshot_retention_v1.spl` (`scv_compile_snapshot_lease_pin_v1` / `..._unpin_v1`, cap `SIMPLE_SCV_PIN_MAX` default `16`, `scv_compile_snapshot_pin_warning_v1`) and `ProviderPinLeaseV1` (`frozen_provider_table_v1.spl`) — zero new lease table, zero startup directory walk (`<= 5 ms` incremental startup overhead).
   - `AsyncInitWaitPortV1` initializes with `capacity = 0` slot backing and allocates lazily only when a `@support_async_immutable` class declares/claims a pending slot.
   - **Slim-core closure guard:** None of the new wait-port, kind-id-6 codec, or SCV pin helpers are imported by `src/compiler/15.blocks/blocks/default_composition.spl` or `src/app/cli/main.spl`, preserving `DEFAULT_COMPOSITION_CLOSURE_CEILING = 26` and `CLI_MAIN_CLOSURE_CEILING = 1669` (`test/01_unit/compiler/driver/slim_core_closure_ratchet_spec.spl`).

---

## 2. Hot Request Paths (Zero Locks, Zero Full-Tree Scans, Zero Deserialization)

### 2.1 Hot Path A: Published `AsyncInitRegistryV1` / `AsyncInitWaitPortV1` Field Read (`<= 50 ns` P50)
1. **Compile-time elimination:** When HIR/MIR dominance proves a top-level `await local.f` precedes the read (`ready_names` + lowered `Await`), MIR emits a direct slot load with **0 branches** and **0 atomic loads**.
2. **Dynamic pending-capable read (`@support_async_immutable`):**
   - Resolve the numeric slot ordinal `slot_id` (interned once at `async_init_claim_v1` under `AsyncInitRegistryV1` — no per-read string key formatting or `Dict` cloning on the hot path).
   - Execute an `Acquire` load on the slot's C-backed `uint32_t` subword via `rt_phase_cell_state_load_u32_v1(slot_id)`:
     - Bits `0..1` == `2` (`Published`): read value/offset directly (`<= 50 ns`).
     - Bits `0..1` == `3` (`Failed`): return terminal `PhaseAwaitOutcomeV1.ProducerFailed` immediately.
     - Bits `0..1` == `0` or `1` (`Pending` / `Claimed`): enter `async_init_await_slow_v1` (§3).

### 2.2 Hot Path B: Zero-Copy `FrozenImmutable<T>` Open & Lookup (`<= 150 us` P95)
1. Use `frozen_immutable_codec_v1.spl` (`FrozenImmutableSnapshotV1`, `FrozenImmutablePinV1`, `FrozenImmutableTypedSnapshotV1<T>`) for canonical SDN snapshots (`<= 1 MiB`), and **`canonical_cache_codec_v1.spl` kind id `6`** (`canonical_cache_kind_frozen_immutable_v1() = 6`) + `verified_cas_kind_registry_v1.spl` (`_legacy_kind_tag_v1`, `verified_cas_kind_known_v1`, `verified_cas_verify_kind_bytes_v1`, registering kind `6` so `verified_cas_store.spl` never rejects with `"unknown-cas-kind"`) + `.spab` (`0x0900` set-once bitmap) / `FPT1` (`frozen_provider_mmap_attach_v1`) over `PersistentMappedFileViewV1` (`read_only_file_view_map_ro_open_v1`) for binary `MAP_SHARED` tables.
2. **O(1) Header & Bounds Verification (No Eager Full-File Scan):**
   - For `FPT1`/`FPT2`/`TLDRP1`: `frozen_provider_mmap_attach_v1` validates magic (`FPT1_MAGIC_U32_LE_V1`), min framing (`>= 116 B`), section offsets, and `content_digest`.
   - For `.spab` (`SPLARTF1`) + `kind id 6`: validate 64-byte header, sorted 32-byte section entries, `schema_id`, `type_args_digest`, `revision_id`, and seal header against `FrozenImmutablePinV1`. Demand-paged `MAP_SHARED` / `MapViewOfFile` faults pages lazily on read; full-payload SHA-256 verification runs at ingest/untrusted boundary, not on every subsequent worker read.

### 2.3 Hot Path C: LSP Multi-Revision Query (`REV-01`)
1. `didOpen` / `didChange` produces revision `R_new` -> `src/app/simple_lsp_mcp/` calls `scv_compile_snapshot_lease_pin_v1(cache_root, R_new)` (`receipts/<R_new>.pin.<pid>`), checking `scv_compile_snapshot_pin_warning_v1` against `SIMPLE_SCV_PIN_MAX` (default 16) and `SIMPLE_SCV_SNAPSHOT_MAX`.
2. Concurrent `hover` / `definition` queries hold `RevisionImmutable<T>` handles pinned to `R_old` while `R_new` compiles; `scv_compile_snapshot_retain_newest_v2` skips any revision with a live `.pin.<pid>` or `ProviderPinLeaseV1`.
3. When a document closes or retires `R_old`, `scv_compile_snapshot_lease_unpin_v1(cache_root, R_old)` removes the `.pin.<pid>` file (if `refcount == 0`), allowing the next retention pass to reclaim unpinned snapshots cleanly.

---

## 3. Single Authoritative State Machine (`AsyncInitRegistryV1` + `AsyncInitWaitPortV1`)

Per `immutable_views_async_init_revisions_2026-11-13.md:28` and `node_attributes_release_bootstrap_2026-11-29.md:79-85`, we **do not** add a second state machine. `node_lifecycle_contracts.spl` (`phase_cell_*_v1`) and `async_init_registry_v1.spl` (`AsyncInitRegistryV1`) remain the single state-machine authority.

### 3.1 Runtime Backing Underneath `AsyncInitRegistryV1` (`AsyncInitWaitPortV1`)
Note: `AtomicI64` (`src/lib/nogc_sync_mut/atomic.spl`) is handle-backed (`_handle: i64`), so its handle must NEVER be passed to Linux 32-bit `FUTEX_WAIT`. Instead, `AsyncInitWaitPortV1` (`src/lib/nogc_async_mut/async/async_init_wait_port_v1.spl`) binds to a C runtime `AsyncInitWaitSlotV1` array (`src/runtime/runtime_thread.c`) with:
- `wait_state_u32: uint32_t` (inline 32-bit atomic futex / `WaitOnAddress` subword):
  - `bits [0..1]`: `PhaseCellStateV1` code (`0=Pending, 1=Claimed, 2=Published, 3=Failed`)
  - `bit [2]`: `HAS_WAITERS` flag
  - `bits [3..31]`: `attempt_gen29` (29-bit monotonic attempt tag, prevents ABA)
- `epoch: i64` (separate 64-bit build/lifecycle epoch fence checked before CAS/wait, outside the 32-bit futex word)
- `waiter_head: AtomicI64` — handle-backed index (`-1` = empty) into bounded `WaiterNodeV1` pool (`kind: FiberWaker | ThreadFutex`, `task_id`, `sched_ref`, `token`, `next_idx`, `woken: AtomicBool`).
- `payload_offset_or_id: i64` and `failure_code_idx: i64` — written **before** `Release` CAS (`Promote-Then-Publish`).

### 3.2 Deterministic Protocol (100% Parity With `phase_cell_*_v1`)
1. **`async_init_claim_v1`:** Validates `declared_type == producer_type` (`E_ASYNC_INIT_TYPE`) and `NodeRegionTableV1.validate_handle(node)` (`E_ASYNC_INIT_STALE`); allocates/binds `slot_id` and CAS-transitions `wait_state_u32` `Pending -> Claimed | attempt_gen29` (duplicate claim -> `E_ASYNC_INIT_DUPLICATE`).
2. **`async_init_await_slow_v1(reg, slot_id, consumer_id)`:**
   - **Step 1 (Cycle Check BEFORE Park):** Walk `awaiting` dependency edges (`phase_cell_await_v1` rule); any cycle immediately returns `Err("E_ASYNC_INIT_CYCLE: await cycle: ...")` without touching `waiter_head`.
   - **Step 2 (Record Edge & CAS-Push Waiter):** Record edge, push `WaiterNodeV1`, set `HAS_WAITERS` bit on `wait_state_u32`, then re-read `wait_state_u32` (lost-wakeup race check).
   - **Step 3 (Suspend):**
     - **Fiber context:** Suspend via `fiber_step_park(token)` (`src/lib/common/task_runner/fiber_scheduler.spl:75`) or `HostTaskContext` + `Waker` (`src/lib/nogc_async_mut/async_host/waker.spl:7`).
     - **Blocking OS thread context:** Call `rt_phase_cell_wait_u32_v1(slot_id, expected_u32)` (`FUTEX_WAIT` on inline `uint32_t` on Linux, `WaitOnAddress` on Windows, `pthread_cond_wait` on macOS/FreeBSD).
3. **`async_init_publish_claimed_v1` / `async_init_fail_claimed_v1`:**
   - Validate `permit.epoch == reg.epoch`, `owner.validate_handle(permit.node)`, and `attempt == permit.attempt` (`E_ASYNC_INIT_STALE`).
   - Failed attempts remain **terminal** for all attached waiters (`ProducerFailed`); retry requires owner authority + fresh `(attempt, identity)`.
   - Promote payload/failure, execute `Release` CAS (`Claimed -> Published|Failed`) on `wait_state_u32`, swap `waiter_head = -1`, wake fiber waiters via `Waker.wake()` (`waker_signal`), `HostTaskContext.wake()`, or `fiber_sched_wake(sched, token)`, and if `HAS_WAITERS` was set call `rt_phase_cell_wake_v1(slot_id)`.

---

## 4. Completing HIR/Import Semantics, `# DESUGARED` Migration & AST/HIR/TLDR Adoption

1. **Imported Constructor & Exported Callable Readiness (`node_attributes_release_bootstrap_2026-11-29.md:86-97`):**
   - `ModuleSurfaceField.has_default`, `ModuleSurfaceComposite.async_immutable` / `async_immutable_fields` (`src/compiler/20.hir/hir_lowering/module_surface_types.spl:64,74-75`), and `module_import_registration.spl:29` already cover imported async-managed constructors (`required_field_init_v1_spec.spl:143-166`). Extend `module_surface_types.spl`, `module_surface_declarations.spl`, `module_import_registration.spl`, `src/compiler/20.hir/hir_codec.spl`, and `src/compiler/20.hir/abi_interface.spl` so **non-async and cached-interface constructors** also preserve `has_default`, requiredness, and `DataSemanticTypeIdentityV1` into `required_field_init_v1.spl` (`sites_unjudged -> 0`). Legacy cached interfaces without these facts refuse implicit readiness proof.
   - Implement exported callable readiness contracts across module, generic, and trait boundaries, plus `.immutable()`, `.snapshot()`, and class-typed `.frozen_copy()` detached constructors (`types.spl` / `statements.spl`).
2. **Statement-Start `await x.f` & Alias/View Flow (`immutable_async_open_questions_2026-11-15.md` §2–§3):**
   - Fix `src/compiler/10.frontend/core/parser_stmts.spl` so statement-start `await x.f` lowers to `HirExprKind.Await` (not dropped), eliminating false-positive `E_ATTR_NOT_READY`.
   - Propagate pending field tracking in `RequiredInitCollectorV1` through `Immutable<T>` views (`b.immutable()`) and local aliases.
3. **`# DESUGARED` Compiler Migration (`146` rows / `206` markers + `9` plain classes -> `0`):**
   - Convert `has_<f>: bool` + `<f>: T` pairs in `hir_definitions.spl` (33), `treesitter_types.spl` (27), `parser_types.spl` (23), `parser_types_expr.spl` (15), `macro_contracts.spl` (9), `lifetime.spl` (9), `borrow_graph.spl` (8), `hygiene.spl` (8), `blocks/definition.spl` (6), `ast.spl` (5), `compiler_sffi.spl`, and remaining compiler files + 9 plain-field classes (`LlvmBackend`, `BlockBuilder`, `TensorSuffix`, `MaybeUninit`, `DataLoaderIterator`, `JitExecutionEngine`, `LoaderInstantiationRecord`, `ThreePayloadObjectReadEvidenceV1`) to `T?` or explicit defaults.
   - Pass Phase-3 bootstrap Default-On Rule (`PERF-01`: wall time + peak RSS + off-identity) before flipping `SIMPLE_REQUIRED_INIT_CHECK="error"` and `SIMPLE_INIT_CAPABILITY_ESCAPE="on"`.
4. **AST / HIR / TLDR Table Adoption:**
   - **AST (`AstPoolSnapshotV1`):** Publish `ast:<module>` through `AsyncInitRegistryV1` + `AsyncInitWaitPortV1` and back `.spab` bytes via `canonical_cache_codec_v1` kind id `6` + `PersistentMappedFileViewV1`.
   - **HIR (`HirColumnArenaV1` & `FrozenProviderArtifactV1`):** Mark lazily computed type/effect/borrow side tables `@support_async_immutable`, freeze completed `HirColumnArenaV1` / `FPT1` tables via `frozen_provider_mmap_attach_v1` (`MAP_SHARED`).
   - **TLDR (`GenericTemplateEntryV1.open_needs` & `DirectoryTldrSourceSnapshotV2`):** Bind `open_needs` (`GenericOpenNeedsSlotV1`, `S3-F1`) to `@support_async_immutable("open_needs")` + `AsyncInitRegistryV1` wait port, and expose frozen TLDR tables over `MAP_SHARED` (`kind id 6` / `FPT1`).

---

## 5. Canonical SDN Schemas (Configs, Pins, Receipts)

### 5.1 SCV Pin & Mapped Backing Manifest (`.build-revision-pins-v1.sdn`)
```sdn
schema: "simple.scv-revision-pins/v1"
pin_cap: 16
snapshot_max_keep: 4

active_pins |revision_id, pid, acquired_epoch_s, cache_kind_id, backing_path, mapped_bytes|
    "scv-revision-v2-abc123", 41200, 1796704000, 6, "build/cache/snapshots/scv-revision-v2-abc123/hir.spab", 1048576
```

### 5.2 Async-Init & Frozen Sharing Receipt (`frozen_async_sharing_receipt_v1.sdn`)
```sdn
schema: "simple.frozen-async-sharing-receipt/v1"
compiler_epoch: 7
required_init_mode: "error"
capability_escape_enabled: true
async_init_slots_allocated: 128
async_init_cycles_rejected: 0
canonical_cache_kind_id: 6
frozen_blobs_mapped: 42
shared_mapped_bytes: 8388608
pss_savings_ratio_pct: 68
platform: "linux-x86_64"
```

---

## 6. Failure, Rollback, Portability & Quantitative Targets

### 6.1 Fail-Closed Error Matrix & Windows + POSIX Portability
- **Fail-closed diagnostics:** `E_ATTR_REQUIRED_UNINIT`, `E_ASYNC_INIT_MISSING`, `E_ASYNC_INIT_TYPE`, `E_ASYNC_INIT_UNSUPPORTED`, `E_ASYNC_INIT_STALE`, `E_ASYNC_INIT_CYCLE`, `E_ATTR_NOT_READY`, `E_INIT_CAPABILITY_ESCAPE`, `E_IMMUTABLE_WRITE`, `E_FROZEN_ALIAS`, `E_FROZEN_TAMPERED`, `E_FROZEN_SCHEMA_MISMATCH`, `E_FROZEN_TYPE_ARGS_MISMATCH`, `E_FROZEN_REVISION_STALE`. Unknown `canonical_cache_codec_v1` kind or `hash_algorithm_registry_v1` IDs fail closed.
- **POSIX (`MAP_SHARED` + `futex`/`condvar`) vs. Windows (`CreateFileMappingW` + `MapViewOfFile` + `WaitOnAddress`):** `rt_phase_cell_wait_u32_v1` / `rt_phase_cell_wake_v1` operate strictly on the inline `uint32_t` subword in `src/runtime/runtime_thread.c`; SCV GC on Windows checks both `.pin.<pid>` and active `PersistentMappedFileViewV1` handle count so mapped files are never unlinked while open.

### 6.2 Quantitative Performance, Latency, and Memory Targets
| Metric | Target (`N1-A` / `N2-A` / `N3-A`) | Verification Method |
|---|---|---|
| Synchronous compile wall-time overhead (`SIMPLE_REQUIRED_INIT_CHECK="error"`) | `<= 1.5%` median vs. `"off"` | Stage 2/3 bootstrap + `test/05_perf/compiler/data/node_storage_footprint_probe_spec.spl` + `test/05_perf/compiler/native/p5_fixtures/p5_04_large_workload.spl` |
| Synchronous compile peak RSS overhead | `<= 2.0%` vs. `"off"` | `/proc` `VmHWM` (Linux) & `PeakWorkingSet64` (Windows) |
| Published `AsyncInitWaitPortV1` read latency | `<= 50 ns` P50, `<= 250 ns` P99 | `test/01_unit/compiler/data/async_init_wait_port_v1_spec.spl` |
| Fiber wakeup latency on `publish()` | `<= 15 us` P95 | `test/05_perf/compiler/data/carbon_immutable_async_sharing_perf_spec.spl` |
| `MAP_SHARED` open + verify (10K nodes) | `<= 150 us` P95 | `test/01_unit/compiler/cache/rev02_frozen_kind6_mmap_spec.spl` |
| Multi-worker PSS savings (`N >= 4` processes) | `>= 60%` PSS reduction vs. private copies | `smaps_rollup` PSS probe (Linux) / shared working set (Windows) |
| Per-node overhead on non-async types | `0` bytes (`0` slots) | Struct size & `async_init_slot_count_v1 == 0` assertion |
| LSP startup delta with `REV-01` SCV pins | `<= 5 ms` | `simple_lsp_mcp` startup probe |
| Slim-core static closures | `<= 26` (`default_composition`), `<= 1669` (`cli/main.spl`) | `test/01_unit/compiler/driver/slim_core_closure_ratchet_spec.spl` |
