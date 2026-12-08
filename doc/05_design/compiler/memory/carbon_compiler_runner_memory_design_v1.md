# Simple Compiler and Runner Memory Design (Carbon-Integrated v1)

**Final implementation plan · December 7, 2026**  
**Scope:** native compiler, build and test runners, shared frontend consumers, object handoff and LTO.  
**Baseline:** `ormastes/simple` `release/1.0.0` at `6378f30a7999` (integrated with Carbon Architecture v1 and Build Session Memory Model v1).  
Proposed policies and qualification thresholds below are engineering choices. Unless explicitly attributed to an observed run, they have not yet been benchmarked across the full integrated compiler/bootstrap matrix.

Related specs & designs:
- [simple_performance_and_resource_qualification_carbon_architecture_v1.md](../perf/simple_performance_and_resource_qualification_carbon_architecture_v1.md) — Carbon 7-component architecture
- [build_session_memory_model_v1.md](build_session_memory_model_v1.md) — BSM T0/T1/T2/RC & I1–I8 invariants
- [bootstrap_build_memory_profile_report_2026-12-07.md](../../../01_research/local/bootstrap_build_memory_profile_report_2026-12-07.md) — December 7 profiling evidence & standalone A/B/C/D probe
- [native_staged_codegen.spl](../../../../src/compiler/80.driver/driver_build/native_staged_codegen.spl) — Staged native codegen state machine
- [fiber_scheduler.spl](../../../../src/lib/common/task_runner/fiber_scheduler.spl) — Carbon `FiberSchedV1` 7-lane byte-bounded scheduler

---

## 1. Decisions and Evidence

1. **Reclaim the compiler's batch before the final link.** Each active module or batch owns its writable HIR/MIR and backend scratch. When emission and the last receipt reader finish, keep only compact results and the output handle. Free the underlying allocations.
2. **Freeze once where readers overlap.** Export one provider table for TLDR and imported HIR. Fibers borrow a read-only view. Processes map the same immutable file generation. Keep the importer’s binding context in a private overlay. Extend this to syntax, AOP and test discovery where reuse justifies the cost.
3. **Choose the object destination before emission.** Give a small local link an owned buffer when capacity and the provider allow. For a large link or an external linker, stream once to an immutable, seekable file and pass a handle. A cached object can go straight to the linker by reference. Use input working set and headroom to choose the route; final executable size is unknown and often misleading.
4. **Keep one physical backing per payload where possible.** Release dead scratch immediately. A one-build spill expires after its last reader. Retain incremental artifacts on storage under a byte budget. Count temporary staging, backend caches and actual disk writes when judging success.

| December 7 evidence | Design consequence |
|---|---|
| Stage 2 compiled the 260-module test-runner application. The build cgroup peaked at 9,922.7 MiB. Compiler RSS rose from 1,625.3 to 8,659.4 MiB across MIR/codegen, before final linking. The 229 object files occupied 14 MiB on storage. The link then failed on a missing runtime symbol. | Instrument and fix allocation lifetimes first. Object spooling by itself cannot explain or fix this peak. Full bootstrap peak and resident build/test runner costs still need measurement. |
| 109,371 imported symbol rows represented 6,730 provider declarations. In a four-worker standalone C probe on this corpus, total PSS was 1,570.4 MiB with replicas, 100.2 MiB with one decoded provider per worker, 3.46 MiB with private packed tables, and 0.99 MiB with shared mappings. | Remove importer replicas first, pack the representation next, then share the mapping. The report's 300–450 MiB saving per comparable compiler worker is an estimate. Integrated TLDR-only and whole-build savings are unknown. |
| One compiler sample had 57.4 MiB of executable pages resident, of which 47.7 MiB were already shared clean. The native staged codegen source documents an eight-module default and a probe where removing promoted MIR references reclaimed none of 2,001 allocations. | Keep workers on one installed compiler image. Focus on private dirty heap and unnecessary simultaneous live data. Eight-module batching controls scheduling; ownership must also bound memory. |

---

## 2. Carbon Architecture Integration

This memory design binds directly into Carbon's existing resource, scheduling, packaging, and qualification components:

| Carbon Component | Memory Design Integration | In-Tree Anchor |
|---|---|---|
| **Component 2 — Residual Live-Byte Accounting** | `BatchMemoryCountersV1` tracks per-batch `live_mir_modules`, `live_mir_bytes_est`, `reclaimed_mir_bytes_est`, `outstanding_object_bytes`, `spooled_object_bytes`, and `cache_hit_zero_copy_count` alongside `rt_heap_graph_bytes` / `rt_rc_share` / `rt_rc_release` and BSM T1 `BuildSession`. | [batch_memory_reclaim_v1.spl](../../../../src/compiler/80.driver/driver_build/batch_memory_reclaim_v1.spl), [build_session.spl](../../../../src/compiler/80.driver/session/build_session.spl) |
| **Component 3 — `FiberSchedV1` 7-Lane Backpressure & `StaticUnits`** | Object handoff queue high/low byte watermarks drive `FiberSchedV1` (`max_queued_bytes`, `queued_bytes`, `peak_queued_bytes`, `backpressure_pauses`), pausing prefetch lanes (`IO_FILE=0`, `NET=5`) while draining `CPU_LOWER=3` and `IO_WRITE=6` with no-deadlock progress. Prebuilt library packs (`StaticUnits`) reuse pinned descriptors without re-staging. | [fiber_scheduler.spl](../../../../src/lib/common/task_runner/fiber_scheduler.spl), [object_handoff_descriptor_v1.spl](../../../../src/compiler/80.driver/driver_build/object_handoff_descriptor_v1.spl), [library_unit_static_v1.spl](../../../../src/compiler/80.driver/driver_build/library_unit_static_v1.spl) |
| **Component 3 — SMF Loader & File View Sharing** | `FrozenProviderStoreV1` publishes generation-pinned immutable provider tables with `file_publish_noreplace_raw` and bounded range reads (`file_view_buffered.spl`), coordinated per build ID by `BuildRunnerSharedMemorySessionV1`. | [frozen_provider_table_v1.spl](../../../../src/compiler/20.hir/frozen_provider_table_v1.spl), [shared_memory_session_v1.spl](../../../../src/app/buildrunner/shared_memory_session_v1.spl), [file_view_buffered.spl](../../../../src/lib/nogc_sync_mut/io/file_view_buffered.spl) |
| **Component 6 — `peer-qualification-v2` SDN Receipts** | Rollout gates, batch reclamation counters, deduplication metrics, and handoff/storage deltas emit SDN by default (JSON only for explicit external interop). | [peer_receipt.spl](../../../../src/lib/common/spec/evidence/format/peer_receipt.spl) |

```mermaid
flowchart LR
    B["Batch Lowering (T0/RC Claim)"] --> E["Codegen + Initializer Capture + SMF Parts"]
    E --> D["BatchMemoryCountersV1 & rt_rc_release Sweep"]
    E --> Q["ObjectHandoffQueueV1 + Carbon FiberSchedV1 Watermarks"]
    P["FrozenProviderStoreV1 (Sealed FPT1 Generations)"] --> I["ImporterBindingOverlayV1 (Aliases / Spans)"]
    Q --> W["ObjectWindowSessionV1 (Indexed Header + Bounded Slice Reads)"]
    W --> L["Configured Linker (Simple / LLD / Mold)"]
```

---

## 3. Pseudo-Immutable Nodes: One Writer, Many Readers

“Pseudo-immutable” means that a node is mutable while privately constructed and transitively immutable once published. A later logical edit produces a new revision. This representation and ownership contract integrates with Simple's BSM tiers (`T0` module scope, `T1` build session, `RC` refcounted DAGs) without requiring a language-wide type-system change.

| Operation | Contract |
|---|---|
| **Build** | A task owns its builder, pools, strings and temporary maps. Ownership follows the task across fiber yields. Simple's flat AST currently uses module-global pools reset per file; move them behind an explicit parse-session owner before admitting overlapping parser tasks. |
| **Seal** | Consume the builder or encode into a fresh frozen region (`FPT1`). End all writable aliases, validate outgoing references, bounds, node kinds, section lengths and UTF-8 byte spans. All outgoing edges point into this generation or to explicitly pinned immutable dependencies. Cyclic IR uses validated IDs inside a closed region. |
| **Name** | Use a typed reference `(artifact_id, generation, table_kind, ordinal)` at boundaries. Inside a validated mapping, use compact local indexes or relative offsets. Record format/version, byte order, offset width and section lengths. An offset outside its validated extent is a cache miss or admission error. |
| **Publish** | Write immutable bytes to a temp artifact, validate and atomically publish (`file_publish_noreplace_raw`) without replacing a live generation. For same-process-only data, publish the completed view with synchronization. One producer per semantic key is preferred; concurrent equivalent publishers converge safely on identical content digests. |
| **Borrow** | Pin one artifact or small segment per task/phase (`ProviderPinLeaseV1`). Fibers borrow spans across yields under the pin. Processes independently map the same backing read-only through the host abstraction. Validate against the pinned backing once at admission and use validated table bounds for hot reads. |
| **Rewrite** | Build a new function, node segment or overlay (`ImporterBindingOverlayV1`). Keep visit marks, lazy hashes, per-pass memoization, local scope, diagnostics and reference counts outside mapped pages. Preserve source-revision identity for spans and macro hygiene. |
| **Retire** | Release a pin after the last reader. Evict only unpinned cache data (`pin_count == 0`); a worker crash relinquishes its lease through the owning supervisor or OS-backed handle. Use generations and `process_instance_id` to prevent stale pin reuse. Bound old revisions held by an editor. |

**Example.** Both workers import `io.read`. Each maps one declaration row for the same provider revision. The first importer binds it under `fast_io.read`, the other under `io.read`. Only the binding records in `ImporterBindingOverlayV1` differ. An LSP edit publishes a private overlay or new provider generation (`gen + 1`). A worker finishing the previous build keeps its generation pin and resolves its original row cleanly, while the runner passes the new generation without materializing any extra HIR.

**Cost control.** Small tasks seal an arena in memory and borrow it directly; external persistence activates when multiple processes, durability, or measurable reuse require it. Avoid compile-time graph walks per node, per-node atomic reference counts, and text-to-dictionary decode on each hit. For existing unsupported features or older cache formats, retain the verified decode/reparse path under identical semantic checks ([flat_pool_codec.spl](../../../../src/compiler/10.frontend/core/flat_pool_codec.spl), [frontend_shared_parse_cas_v1.spl](../../../../src/compiler/10.frontend/frontend_shared_parse_cas_v1.spl)).

---

## 4. What to Share, Retain or Discard

| Artifact | Share between processes | Private owner and retirement |
|---|---|---|
| **SCV, build graph, alias and dependency indexes** | Immutable snapshot and selected edges. Key reverse edges and SCC membership by the graph generation. Project to the closure before decoding. | Parent owns claims, retries, current indegrees and cancellation. Retire traversal scratch after index publication. |
| **TLDR and HIR export surface** | Store names, signatures, exported types, layout/ABI and body references once (`FrozenProviderArtifactV1`). Use the same provider view for TLDR queries and HIR lookup. Keep target-specific layouts in variant-qualified sections. | Importer owns alias, visibility/shadowing, substitutions and use-site spans (`ImporterBindingOverlayV1`). Ordinary imports load **zero** provider bodies when complete interface witnesses validate. |
| **Source, tokens and AST** | Map frozen source for the exact revision; share indexed syntax for identical parser/preprocessing inputs when active readers overlap. | Task owns parser cursor, node builder and recovery state. Release syntax after HIR unless another consumer or a measured cache policy needs it. |
| **Macro, inline, generic, and compile-time evaluation** | Publish an exact expansion or qualified body reference. Load only the body an identified downstream operation needs (`frozen_provider_load_inline_body_v1`). Track expander, hygiene, target/config, generated inputs, and observed dependencies. | Keep expansion and solver state private. A changed inline body invalidates consumers that used it; an ordinary caller reuses its native object if its interface dependencies validate. |
| **AOP, HIR and MIR** | Share immutable join-point facts, selector matches and advice templates. Optionally retain a frozen woven function with complete keys. | Each target owns advice substitution, CFG rewrites, SSA edits and debug mappings. End the mutation arena / batch RC root when verified results transfer ownership. |
| **Build and test runners** | Share frozen graph, test inventory, case IDs, build artifacts and immutable fixture templates. Pass refs and assigned IDs. Pin compiled test images once per generation. | Parent owns scheduler and attempt ledger ([aggregate_task_ledger.spl](../../../../src/lib/nogc_sync_mut/test_runner/aggregate_task_ledger.spl)). Test processes own mutable fixtures, globals, coverage counters and output. |
| **Compiler, runtime, backend and linker binaries** | Workers share clean pages of the same installed executable, including static images. Across distinct tools, a versioned common library helps if code overlaps. Load required backend only. | Writable globals, allocator state, backend contexts, stacks and patched pages stay local. Scheduler-only processes avoid loading compiler images solely for sharing. |
| **Objects, archives, debug information and LTO inputs** | Share validated file ranges, object identities and read-only debug metadata (`ObjectHandoffDescriptorV1`). Cache prebuilt libraries once (`StaticUnits`). | Link owns global resolution, layout, relocation state, and writable output. Mutable public outputs are isolated from immutable cache blobs. |

### AOP Invalidation and MIR Lifetime

- **Selector match** ([aop_match_cache_driver_v1.spl](../../../../src/compiler/80.driver/cache/aop_match_cache_driver_v1.spl)): depends on normalized selector, aspect configuration, target guards, joint source/generated facts and their completeness witness (`directory_facts_key_v1`). An empty match is reusable ONLY while the search universe witness remains unchanged; preserve conservative full-module fallback when incomplete.
- **Advice template & woven MIR**: advice template depends on advice body, captured values/types, target ABI and lowering version; woven MIR additionally depends on target base MIR, concrete join point, ordered advice, substitutions, observable debug/trace mode and pass pipeline. Keep each active rewrite private and verify output before sharing.
- **Pipeline ordering**: preserve HIR forward-weaving and MIR pass order before object/bitcode emission; runtime attachment uses explicit entry points and generation-pinned site metadata.
- **Batch MIR retirement**: a batch can retire ONLY after its final consumer finishes: `verify_lowered_mir_v1`, `borrow_check`, `process_async`, `optimize_mir_level`, `weave_aop`, `apply_debug_trace`, `compile_to_native` (codegen + `driver_capture_initializer_object_v1`), `smf_record_module_parts_v1`, and `shard_publish_flushed_batch_v1`. Evict dict/alias references first, then release batch RC roots (`rt_rc_release`) / scopes (`BuildSession`) and audit escapes ([initializer_object_capture_v1.spl](../../../../src/compiler/80.driver/cache/initializer_object_capture_v1.spl)).
- Track `live_mir_modules`, `live_mir_bytes_est`, `reclaimed_mir_bytes_est`, `outstanding_object_bytes`, and OS RSS after each batch.

---

## 5. Linker Handoff and Large-Build Offload

```mermaid
flowchart TD
    A["Unit ready for emission"] --> B{"Valid stored artifact?"}
    B -->|Yes| F["Pin existing file or range"]
    B -->|No| C{"Small input fits and linker accepts buffer?"}
    C -->|Yes| M["Transfer independent owned buffer"]
    C -->|No| S["Stream to seekable storage once"]
    S --> F
    M --> L["Linker indexes ordered inputs"]
    F --> L
    L --> G["Resolve symbols and assign layout"]
    G --> O["Read needed sections and write output"]
```

**Descriptor (`ObjectHandoffDescriptorV1`).** Carries input kind (`native`, `bitcode`, `archive`, `script`, `debug`), `target_abi`, `logical_name`, `size_bytes`, `content_digest`, `logical_position`, `group_id`, backing kind (`PinnedFileRange`, `OwnedBuffer`, `SpoolFile`), `file_path`, `(range_offset, range_length)`, `is_cache_hit`, and `pin_lease_id`. Preserves repeated archive occurrences and exact link recipe ordering independently of worker completion order.

| Situation | Default Route |
|---|---|
| **Exact hit or prebuilt object** | Pass existing backing directly (`PinnedFileRange`, `payload_writes_on_hit == 0`). Zero decode, copy, or restaging. |
| **New small object; buffer-capable in-process provider** | Reserve bytes under `high_watermark_bytes`, emit into independent storage, transfer ownership. |
| **Large object, large queue, high watermark exceeded, parallel/restartable build** | Select file-first storage sink before emission. Hash finalized bytes; stage on CAS volume and atomically `file_publish_noreplace_raw` (converging on hits). |
| **Path-only or external linker (`lld`/`mold`/system)** | Provide ordered pinned paths (`object_handoff_linker_input_paths_v1`) preserving relative lookup, duplicate archive order, and all `NativeLinkConfig` flags ([linker_configured_dispatch.md](../linker/linker_configured_dispatch.md)). |

**One-object linker window (`ObjectWindowSessionV1`).** First index headers/symbols from pinned descriptors and recycle input scratch buffers immediately (`live_window_bytes == 0`). Late symbol definitions, ICF, relaxation, linker scripts, and archive rescans re-read only required byte slices via bounded reads on the pinned range.

**Carbon Backpressure.** `ObjectHandoffQueueV1` couples `high_watermark_bytes` / `low_watermark_bytes` hysteresis directly to `FiberSchedV1` (`max_queued_bytes`, `queued_bytes`, `backpressure_pauses`), pausing prefetch lanes (`IO_FILE`, `NET`) while keeping `IO_WRITE` and `CPU_LOWER` draining and reserving emergency capacity for at least one unit to guarantee deadlock-free progress. Under `disk_free_reserve_bytes` exhaustion or cancellation, cleanup removes staging directories and returns recoverable failure without publishing partial artifacts or leaking pins.

### LTO and Linker Selection

| Mode | Handoff and memory boundary |
|---|---|
| **Native LLVM or Cranelift, no LTO** | Emit native objects; read incrementally and finalize layout after complete input; use file route by default and buffer route only for qualified embedded links. |
| **LLVM ThinLTO** | Emit compatible bitcode + summaries; release Simple IR after emission/receipts; thin link resolves summaries while bounded backends read selected imports (backend caches and jobs included in build budget). |
| **LLVM Full LTO** | Publish bitcode and retire producer; bound concurrent compiler jobs against global LTO optimizer peak. |

---

## 6. Storage and Latency Controls

- **Zero duplicate copies across spool/CAS/linker:** `SmfObjectSpoolV1` adapts directly to `ObjectHandoffDescriptorV1` (`object_handoff_from_smf_spool_v1`) so cached/spooled paths reuse the same physical backing.
- **No content-hash-as-semantic-hit shortcut:** Action admission remains governed by full semantic/compiler/target action keys; `binary_object_cas.spl` provides verified content publication/deduplication underneath.
- **No tmpfs fallback for disk spill:** Measure anonymous vs reclaimable page-cache split explicitly; never mask RAM pressure by spilling to tmpfs.
- **Incremental cleanup outside Hello critical path:** Evict only unpinned entries (`pin_count == 0`); never revoke an active pin lease; never hardlink writable user outputs to immutable CAS blobs.

---

## 7. Rollout, Qualification Gates & Acceptance Matrix

| Order | Implementation & Owner | First-Cut Status (2026-12-07) | Exit Evidence |
|---|---|---|---|
| **1. Baseline & Counters** | `BatchMemoryCountersV1` in `batch_memory_reclaim_v1.spl` + `NativeStagedCodegenStateV1` | **Implemented (Cut 1)** | SDN counters + live/reclaimed MIR tracking per staged batch. |
| **2. Batch Reclamation** | Claim + post-consumer `rt_rc_release` in `driver_pipeline_lowering.spl` / `driver_aot_pipeline.spl` (opt-in `SIMPLE_BATCH_MIR_RECLAIM=1`) | **Implemented (Cut 1)** | Live MIR drops to 0 on flush; fail-closed on unshared graphs; native verified. |
| **3. Frozen Provider** | `FrozenProviderStoreV1` + `FPT1` validated codec + `ImporterBindingOverlayV1` | **Implemented (Cut 2)** | Concurrent worker aliasing (`fast_io.read` vs `io.read`), gen-pinning, zero ordinary body loads. |
| **4. File-First Object Handoff & Window** | `ObjectHandoffQueueV1` + `FiberSchedV1` backpressure + `ObjectWindowSessionV1` | **Implemented (Cut 3)** | Zero-write cache hits, deterministic logical order, watermark spill, disk-full/cancel recovery. |
| **5. Parse-Session Owner, Driver HIR Bridge & Persistent RO `MAP_SHARED`** | `ParseSessionRegistryV1` (`parse_session_owner_v1.spl`), `driver_frozen_provider_bridge_v1.spl`, and `rt_file_view_map_ro_*_v1` C/Rust twins (`PersistentMappedFileViewV1` in `read_only_file_view.spl`) | **Implemented (Phases 3–4, PR #15344)** | Task pool isolation (`blocked_foreign_resets`), `HirModule` → `FPT1` dedup (`replicated_rows_avoided`), C `fork()` `MAP_SHARED` `PASS`, zero new single-lane `rt_*`. |
| **6. Linker Bridge, TestRunner Inventory, FPT1 Mmap, LTO & `peer-qualification-v2` Gate** | `object_handoff_link_bridge_v1.spl`, `shared_memory_inventory_v1.spl`, `frozen_provider_mmap_v1.spl`, `lto_bitcode_handoff_v1.spl`, `memory_qualification_receipt_v1.spl`, `carbon_memory_qualification_gate.shs` | **Implemented (Phases 2, 5–6 Cut)** | Embedded/external link plans, worker inventory pinning, fail-closed `FPT1` mmap, LTO MIR-retirement & concurrency bounds, `peer-qualification-v2` SDN + `--selftest` gate. |
| **7. Live Stage-3 Bootstrap & Hardware Matrix Qualification** | Full Stage-3 bootstrap run (`SIMPLE_BATCH_MIR_RECLAIM=1` + `SIMPLE_BUILD_SESSION_END=1`) and live ThinLTO / `peer-qualification-v2` matrix against matched C runtime | **Runtime Qualification Pending** | Paired p50/p95 latency (≤5% non-regression), 9.69 GiB closure target ≤6 GiB, zero steady-state cache growth on matched host runtime. |

### Initial Target Qualification Thresholds (Calibrated on Control Host)
- **Correctness (absolute):** Identical diagnostics, test outcomes, and runnable outputs; corrupt/truncated data yields explicit error or rebuild.
- **Latency/throughput:** Paired `peer-qualification-v2` SDN comparison, initial `≤5%` non-regression margin on representative cohorts.
- **Memory:** Peak cgroup charge, summed same-time PSS, `Private_Dirty`, post-batch live MIR, and incremental second-worker PSS; initial engineering target `≤6 GiB` on the previously profiled `9.69 GiB` 260-module closure after matching runtime link fix.
- **Storage:** Zero steady-state physical block growth on repeatable edit sequences and zero new payload writes on exact object hits.

### Six SSpec Acceptance Scenarios (`carbon_memory_acceptance_spec.spl`)
1. **Paused reader:** Worker A pins gen 17 -> Worker B publishes gen 18 + eviction runs while A yields -> A still resolves gen 17, new reader resolves gen 18 -> A retires -> eviction reclaims gen 17.
2. **Ordinary vs inline use:** Ordinary caller + inline consumer; only inline body changes -> inline consumer invalidates, ordinary caller avoids body loading (`inline_body_loads == 0`) and reuses its object, link uses current provider.
3. **AOP negative match:** Cached empty `PointcutMatchCacheV1` shard -> generated module adds matching join point -> directory witness changes -> stale empty match misses and weaver emits expected order.
4. **One-object linker window:** Late symbol definition and archive rescan -> transient buffer recycled after indexing (`live_window_bytes == 0`) -> pinned range serves exact slice reads matching baseline oracle.
5. **Disk pressure and retry:** Two workers produce the same object near disk reserve -> one cancels mid-publish -> survivor links verified artifact or fails recoverably with 0 partial blobs, 0 duplicate blobs, 0 leaked pins.
6. **Sustained builds:** Repeated generations with simulated runner + LSP alive -> pins and temporary storage return to baseline after final reader exit; retained bytes remain bounded.
