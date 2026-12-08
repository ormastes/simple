# Domain Research: Cross-Process Physical-Memory Sharing for Compiler IR Caches

**Date:** 2026-12-08 (reconciled post-rebase onto `origin/release/1.0.0` `614996471ee`)
**Feature Slug:** `carbon_cross_process_ir_cache_sharing`
**Research Method:** Web domain search (`search_web` only) + synthesis against Simple compiler IR & existing immutable-async plans.

---

## 1. Pointer-Free, Zero-Copy Binary IR Formats

Production compilers and binary serialization systems avoid deserializing large read-only graphs into per-process heaps by treating the mapped disk image **as** the runtime data structure:

1. **Clang Serialized AST / Precompiled Modules (PCM):**
   - Clang serializes parsed ASTs and semantic tables into binary `.pcm` files and maps them read-only into concurrent compiler processes.
   - Instead of allocating heap objects and patching absolute pointers, `.pcm` tables store file-relative bit/byte offsets and lazy lookup indices. Multiple concurrent `clang` processes share the exact same OS page-cache physical pages, eliminating redundant header parsing and keeping per-process private memory near zero.
2. **Rust `.rmeta` Crate Metadata:**
   - `rustc` emits `.rmeta` files containing exported types, signatures, trait impls, and generic/inline ASTs using `LazyValue`, `LazyArray`, and `LazyTable` descriptors keyed by file-relative byte offsets.
   - Downstream crates `mmap` the `.rmeta` blob and decode only the specific declarations actually referenced by the compilation unit, avoiding whole-crate heap materialization.
3. **Cap'n Proto / FlatBuffers Relative-Offset Layouts & Zig ZIR:**
   - Pointer-free formats replace raw virtual addresses (`0x7fff...`) with position-independent relative offsets (`u32` table indices or byte offsets from a section base) and fixed-stride typed record arrays.
   - This aligns directly with Simple's existing `FPT1` (`frozen_provider_table_v1.spl` + `frozen_provider_mmap_v1.spl`), `.spab` (`SPLARTF1`, `flat_pool_packed_v1.spl` / `packed_blob_view.spl`), `REV-02` `FileAstV1` (`canonical_cache_codec_v1.spl`), and Simple's planned pseudo-immutable write-once attribute model (`doc/05_design/compiler/cache/pseudo_immutable_cache_async_build_design.md` §4 R07/R08, `doc/03_plan/compiler/data/immutable_views_async_init_revisions_2026-11-13.md`).
   - **Key design rule for Simple:** Any mutable per-consumer state (aliases, span overrides, `visited` marks, refcounts, local scopes) **must** reside in a private overlay (`ImporterBindingOverlayV1`) outside the mapped read-only region; otherwise writes either trap (`PROT_READ` SIGSEGV) or trigger copy-on-write page duplication.

---

## 2. OS Page Sharing & Memory Accounting (`/proc/<pid>/smaps_rollup` vs cgroup v2)

Measuring cross-process IR sharing accurately requires distinguishing virtual RSS from proportional physical usage and kernel cgroup charges:

1. **`/proc/<pid>/smaps_rollup` Metrics:**
   - **`Pss` (Proportional Set Size):** Sums private pages plus `shared_pages / sharing_process_count`. Summing `Pss` across all active compiler worker PIDs gives the true deduplicated RAM footprint of the process tree without double-counting shared pages.
   - **`Shared_Clean`:** Unmodified file-backed pages (`mmap(..., PROT_READ, MAP_SHARED)`) or shared ELF text pages mapped across `>= 2` processes. The kernel can reclaim clean file-backed pages without swap writeback.
   - **`Private_Dirty`:** Unshared modified anonymous/heap/stack pages (`[heap]`, `[anon]`, COW-dirtied pages). This is the primary driver of OOM pressure across parallel workers.
   - Using `smaps_rollup` instead of full `/proc/<pid>/smaps` avoids quadratic VMA-walk overhead in the kernel during 1s worker polling (`native_mir_fork_v1.spl` and `test/05_perf/compiler/memory/check_carbon_memory_improvement.shs` already read `/proc/<pid>/smaps_rollup`).
2. **cgroup v2 Accounting (`memory.current`, `memory.peak`, `memory.stat`):**
   - cgroup v2 charges **both** anonymous heap (`anon`) and file page cache (`file`, including `MAP_SHARED` IR caches faulted in by processes inside the cgroup) plus kernel slab (`slab`) to `memory.current` and `memory.peak`.
   - Crucially, a page shared across 8 workers inside the same cgroup is charged **once** in `memory.current` (matching `sum_pss`), whereas `sum_rss` overcounts it 8×.
   - When `memory.current` approaches `memory.max`, the kernel reclaims `Shared_Clean` file pages first; high `Private_Dirty` cannot be dropped without swap and triggers the cgroup OOM killer (`exit 137`).

---

## 3. POSIX `fork()` Copy-on-Write vs Windows `CreateFileMappingW` + Persistent Workers

Cross-platform compiler execution cannot rely solely on `fork()`:

1. **POSIX (`fork()` + COW):**
   - **Mechanism:** One root worker completes frontend/HIR/MIR-setup initialization, enters a verified single-threaded state (`fork_shared_heap_thread_count() == 1` in `runtime_fork.c`), and forks workers that inherit read-only/COW page tables instantaneously without re-parsing or pointer relocation.
   - **Known Hazard ("CoW Trap"):** In runtimes with refcounting, hash-table resizing, lazy caches, or allocator metadata embedded alongside objects, reading or mutating inherited structures dirties shared 4 KiB pages across all children. Mitigations verified in the literature and Simple's design:
     - Freeze immortal/provider registries before `fork()` (`spl_immortal_registry_freeze_for_fork_child_v1`).
     - Place shared IR/TLDR/AST tables in `PROT_READ, MAP_SHARED` file mappings *before* or *across* fork so even post-fork reads fault into `Shared_Clean` rather than `[heap]` COW pages.
     - Bound per-child `Private_Dirty` (`SIMPLE_MIR_FORK_CHILD_KB`) and retire/reclaim MIR batches (`SIMPLE_BATCH_MIR_RECLAIM=1`) so children stay small and short-lived.
2. **Windows (`CreateFileMappingW` + `MapViewOfFile` + Persistent Worker Pool):**
   - **Why `fork()` fails on Windows:** Win32 has no native POSIX `fork()`; `CreateProcessW` builds a fresh PEB/handle table from scratch, and Simple's `rt_fork_shared_heap_v1` explicitly returns `-3` on `_WIN32`.
   - **Equivalent Windows Architecture:**
     1. Pre-spawn a bounded persistent pool of `N` worker processes (`CreateProcessW`) once per build/daemon session, avoiding per-module process creation overhead.
     2. Coordinator publishes immutable, pointer-free IR slabs (`FPT2`, `TLDRP1`, `.spab`) to disk (or named pagefile-backed sections where transient) and opens `CreateFileMappingW(..., PAGE_READONLY, ...)` + `MapViewOfFile(..., FILE_MAP_READ, ...)`.
     3. Each persistent worker maps the exact same `PAGE_READONLY` file-mapping objects into its address space (Windows Memory Manager backs identical file sections with shared physical pages across processes, reflected in shared working set).
     4. Workers accept `(unit_id, module_batch, slab_generation)` work items over stdin/named-pipe SDN messages, emit `.o` artifacts, flush per-batch `BuildSession` / `rt_rc_release` state, and remain alive for the next batch—closing/unmapping retired generations (`UnmapViewOfFile` + `CloseHandle`) only when `pin_count == 0` so file handles do not leak or block Windows file deletion/GC.

---

## 4. Design Principles Derived for Simple

1. **Extend existing landed PR #15374 & immutable-async primitives:** Build on `frozen_provider_mmap_v1.spl` / `frozen_provider_mmap_live_port_v1.spl`, `REV-02` `FileAstV1` (`canonical_cache_codec_v1.spl`), `TldrTableV1`, `phase_cell_*_v1`, and `memory_qualification_receipt_v1.spl` rather than inventing parallel modules.
2. **Zero-copy in-place queries on `PersistentMappedFileViewV1`:** Eliminate exclusive lock-per-u32 and slice-copy allocations in hot symbol/type/AST lookups; decode only the specific declaration or span actually requested by a consumer.
3. **Dual-platform parity without semantic divergence:** Identical binary cache artifacts (`FPT2`/`TLDRP1`/`.spab`) serve both POSIX `fork()`-COW MIR workers and Windows persistent `CreateFileMappingW` worker pools.
4. **Measurement-first qualification:** Verify improvements via `/proc/<pid>/smaps_rollup` (`sum_pss`, `Shared_Clean`, `Private_Dirty`) and cgroup v2 `memory.peak` in `carbon_memory_qualification_gate.shs` and `check_carbon_memory_improvement.shs` rather than `RSS` alone.
