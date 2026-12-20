# Domain Research: Lock-Free Write-Once Cells, Zero-Copy Position-Independent Arenas, Multi-Revision Reclamation, and Capability Escape Analysis

**Date:** 2026-12-08
**Feature Slug:** `carbon_immutable_async_sharing`
**Research Method:** Web domain research (`search_web` only) synthesized against Simple's existing plans (`immutable_views_async_init_revisions_2026-11-13.md`, `pseudo_immutable_cache_async_build_design.md`, `node_attributes_release_bootstrap_2026-11-29.md`, and PR `#15374`).

---

## 1. Lock-Free Write-Once Cells & Fiber/Thread Waiter Integration

### Industry Precedents
- **Rust `std::sync::OnceLock` / `once_cell` / Tokio `OnceCell`:**
  - Uses a compact atomic state word (`UNINITIALIZED -> INITIALIZING -> INITIALIZED`, plus `FAILED`/`POISONED` or waiter bits) operated via `compare_exchange` (`Acquire`/`Release` memory ordering).
  - Fast-path readers execute a single `Acquire` load with zero mutex acquisition or syscalls.
  - Under contention, readers set a waiter bit and park via kernel address waits: **Linux `futex` (`FUTEX_WAIT`/`FUTEX_WAKE` on a 32-bit `uint32_t` word)**, **Windows `WaitOnAddress` / `WakeByAddressAll`**, or **C++20 `std::atomic::wait`/`notify_all`**.
- **Monad-Par `IVar` & Kuper et al. `LVars`:**
  - Single-assignment write-once variables decouple producer scheduling from consumer reads; duplicate conflicting `put` fails fast rather than resetting or mutating published state.

### Mapping to Simple's Existing `phase_cell_*_v1` / `AsyncInitRegistryV1`
1. **Single Authoritative State Machine:** Per `immutable_views_async_init_revisions_2026-11-13.md:28` and `node_attributes_release_bootstrap_2026-11-29.md:79-85`, Simple already defines `phase_cell_*_v1` (`node_lifecycle_contracts.spl`) and `AsyncInitRegistryV1` (`async_init_registry_v1.spl`). We **extend** them via a runtime wait/wake port (`AsyncInitWaitPortV1`) and numeric-ID slot indexing rather than introducing a second state machine.
2. **Inline 32-Bit Subword Futex + Separate 64-Bit Epoch:** Because `AtomicI64` (`src/lib/nogc_sync_mut/atomic.spl`) is handle-backed (`_handle: i64`), OS `futex` / `WaitOnAddress` operates on a dedicated C runtime inline `uint32_t` subword (`rt_phase_cell_wait_u32_v1` / `rt_phase_cell_wake_v1`), keeping the 64-bit `epoch` check separate.
3. **Fiber + OS Wakeup:** Cycle checking runs before waiter registration (`phase_cell_await_v1`); fiber waiters park via `fiber_step_park` / `HostTaskContext` and wake via `Waker.wake()` (`waker_signal`) / `fiber_sched_wake(sched, token)`.

---

## 2. Position-Independent Zero-Copy Shared Arenas (`MAP_SHARED` / `CreateFileMappingW`)

### Industry Precedents
- **`rkyv` + `bytecheck` + `mmap-sync` & Cap'n Proto:**
  - Use relative offsets (`u32`/`u64`) instead of absolute virtual addresses (ASLR-safe across processes).
  - Structural bounds validation (`bytecheck` pattern) runs at map/open time before indexing into sections, preventing out-of-bounds reads on truncated or tampered files.
  - **POSIX `mmap(..., PROT_READ, MAP_SHARED, fd, 0)`** and **Windows `CreateFileMappingW(PAGE_READONLY)` + `MapViewOfFile(FILE_MAP_READ)`** share physical page-cache frames across processes, driving PSS down by `~1/N`.

### Mapping to Simple's Existing `.spab` / `canonical_cache_codec_v1` / `FPT1`
1. **No Duplicate Arena Schema:** Simple already has `.spab` (`SPLARTF1`, `flat_pool_packed_v1.spl` with `0x0900` set-once bitmap and `PackedBlobView`), `canonical_cache_codec_v1.spl` (kinds 1–5; **kind id 6** reserved for `FrozenImmutable<T>` per P0 row A.11), and `FPT1` (`frozen_provider_table_v1.spl` + `frozen_provider_mmap_v1.spl` from PR `#15374`).
2. **Unified Zero-Copy Binding:** `FrozenImmutable<T>` binary payloads reuse `canonical_cache_codec_v1.spl` kind id `6` + CAS tag and `.spab` / `FPT1`/`FPT2`/`TLDRP1` sections mapped via `PersistentMappedFileViewV1` (`read_only_file_view.spl`) and `frozen_provider_mmap_attach_v1`, while `frozen_immutable_codec_v1.spl` remains the canonical SDN codec for manifests and small snapshots.

---

## 3. Multi-Revision Pinning, Durability, and Epoch Reclamation (`REV-01`)

### Industry Precedents
- **Salsa (`rust-analyzer`) & LMDB MVCC Reader Slot Table:**
  - Monotonic revision numbers + reader slot tables keyed by `(pid, revision)` guarantee that background reclamation never evicts a revision while an active reader holds a pin, and crashed reader PIDs are reaped automatically.

### Mapping to Simple's Existing SCV Pin API
- Simple already ratified `REV-01` owner option 1 (`immutable_views_async_init_revisions_2026-11-13.md:164`) in `src/lib/scv/compile_snapshot_retention_v1.spl`: `scv_compile_snapshot_lease_pin_v1` / `..._unpin_v1` (`receipts/<rev>.pin.<pid>`), `SIMPLE_SCV_PIN_MAX` (default 16), and `scv_compile_snapshot_pin_warning_v1`.
- Remaining work binds `RevisionImmutable<T>` handles, `ProviderPinLeaseV1` (`frozen_provider_table_v1.spl`), and `src/app/simple_lsp_mcp/` document sessions directly to those existing SCV pin functions without creating a disconnected lease table.

---

## 4. Definite Initialization & Capability Escape Analysis

### Industry Precedents
- **Pony Reference Capabilities (`box`, `val`, `iso`) & Swift Definite Initialization / Sendable:**
  - `Immutable<T>` maps to Pony `box` (local read-only view, not `Send`/`Share` without external sync).
  - `RevisionImmutable<T>` maps to a Salsa/LMDB revision-pinned lease handle (read-only within an active SCV/provider pin).
  - `FrozenImmutable<T>` maps to Pony `val` / `rkyv` archive (permanently immutable, unconditionally shareable across threads and processes).
  - Swift definite initialization + `@escaping` Sendable rules align directly with `required_field_init_v1.spl` + the ratified 2026-11-15 `E_INIT_CAPABILITY_ESCAPE` rule in `InitCapabilityScanV1`.
