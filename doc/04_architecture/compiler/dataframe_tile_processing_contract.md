# Shared execution for typed DataFrame and Tile DSL

**Date:** 2026-11-29  
**Evidence baseline:** release/1.0.0 at `f9adb8aa36d`  
**Status:** Proposed contracts and qualification plan

The [typed DataFrame design](../../01_research/compiler/collection_planner/simple_typed_dataframe_collections_query_optimizer_2026-09-16.md) and [Tile DSL design](../../05_design/compiler/simple_tile_dsl_2026-11-29.md) share the proposed **Processing Execution V1** contract. Both retain their semantics and planners. The [implementation and acceptance plan](../../03_plan/dataframe_tile_processing_delivery.md) traces the shared and domain requirements.

## Existing ownership

- The CollectionPlan owner in `src/compiler/35.semantics/perf/collection_plan.spl` carries compiler expressions, symbols and effect facts. Its verified physical stages lower to executable operation descriptors. Irreducible user callbacks run on an admitted host segment with their original effects and order.
- `src/lib/common/processing/processing_ir.spl` has fill and rectangle descriptors and a CPU reference. Extend its owner with versioned tile regions and retain the legacy route. `backend_contract.spl` distinguishes emitted artifacts, compiled artifacts and device readback. The GPU bridge's processing device port validates bounded fill receipts. Both establish migration seams.
- Portable contracts belong under `std.common.contracts.sosix`. SOSIX operation registration, completion records and queues keep their authority. The canonical `operation_v1.spl`, `completion_v1.spl` and `wait_v1.spl` owners supply operation IDs, terminal records and notification-driven waits. Existing environment admission and provider-generation contracts keep device binding and retirement. Standalone hosts can realize the same typed lifecycle through an adapter to their existing provider; hosted SOSIX remains the reference outcome and lifetime model.
- Collection storage/layout owners choose AoS, SoA, AoSoA and indexes. Tile IR owns logical tile views, cooperative participation, masks and device-local pending values. The shared interface carries validated descriptors, dependencies and resource leases.

## Processing Execution V1

These names describe proposed contracts. Resolve existing SOSIX identities before adding a codec or wire type.

| ID | Required behavior |
|---|---|
| PX-01 | Prepare a bounded, normalized stage graph with semantic ID and version, typed input/output descriptors, effect and numeric contract digests, required capabilities, completion/publication policy and a validated artifact or host operation binding. No compiler pointers, raw provider handles or opaque executable text cross the boundary. |
| PX-02 | Prepare against an admitted environment, device/API, provider and generation. A prepared plan records the normalized profile, producer chain, absent capabilities, graph placements, transfer edges and whether each stage is native, emulated or host. Preparation stays outside warm dispatch. |
| PX-03 | Acquire input read leases, output write leases and workspace before acceptance. Descriptors carry allocation identity/generation, extent and range, device association and access mode. Check integer overflow, overlapping strided footprints, validity and readiness before issuing work. Reserve credits for completion delivery and bounded resources before accepting. |
| PX-04 | Submit with correlation identity and generation. Return a definitive pre-accept rejection or a `ProcessingTicket` with an authoritative completion route. If acceptance is uncertain, reconcile the same submission identity and retain all affected resources. Duplicate submissions and completions must be idempotent at the runtime authority. |
| PX-05 | `ProcessingCompletion` wraps a terminal SOSIX completion and reports success, failure, cancellation or operation timeout and known output validity separately from resource retirement. Pending or unknown acceptance/execution belongs to `ProcessingObservation`, never a synthesized terminal record. A caller wait timeout can return a pending observation without expiring the operation. The submission authority retains generation, artifact and live buffer pins until definitive retirement. Prepared plans own binding pins until closed and stop admitting new work during drain. |
| PX-06 | Use explicit dependency and visibility edges for host/device boundaries. Producer completion alone does not import foreign memory or make different device queues coherent. Complete an admitted copy or perform a checked import and acquire before downstream reads. In-kernel pending values have their own scoped state and cannot be used as host tickets. |
| PX-07 | Profile switching selects or prepares a new generation for new work. Existing tickets complete under the old generation; its artifacts, allocations and callbacks remain live until retirement. An explicitly strict placement rejects an unsupported operation before any stage runs. |
| PX-08 | A versioned optional performance extension must preserve values, effects, order, failure/publication guarantees and user-declared required constraints. Re-running the same admitted correctness corpus with extensions disabled must preserve the contract. |
| PX-09 | Authority records include operation/workload ID, artifact, producer chain, actual provider/device, stage placements, native/emulated/host classification, fallback reason, and terminal and retirement evidence. Qualification adds oracle comparison, case manifest, driver and toolchain versions. |
| PX-10 | Cache semantic digests independently from concrete lowering keys and runtime bindings. Keys cover operation/schema versions, effects, numeric policy and specialization; concrete keys add target, toolchain, capabilities and layout. Session binding additionally keys actual device and generations. Check canonical identities, bound cache/search/resource budgets and publish artifacts atomically. |

### Definitions and state transitions

`PreparedProcessingPlan` is immutable. It binds an operation or a bounded graph, its semantic envelope and actual executable stages. Two frontends can pass compatible physical buffers across a validated edge. A typed DataFrame result retains schema, null masks, ordering and lifetime. A tile view exposes only admissible shape, dtype, memory and ownership facts. A bridge may cost a conversion, a transpose, a mask-aware gather, or a copy; it must remain observable in the plan.

1. Resolve existing SDN profile selection. Intersect semantic and source constraints with deployment requirements. Use preferences to rank legal plans. An unsatisfiable intersection reports each origin.
2. Prepare graph and placements between admitted stages. A complete portable route can explicitly use host segments for semantic coverage. Strict native rejects a whole request whose required scope cannot run natively before any graph node is accepted. No unqualified target may masquerade as a native operation.
3. Validate values and leases, reserve capacity, then submit. A request accepted before cancellation retains all leases until the completion authority proves they are no longer used. An expired operation can have a terminal timeout while its native work still holds resources. A lost reply or device loss can leave an unknown observation until the authority reconciles execution and output validity.
4. On success, perform the required visibility transition and publish outputs. Failure of private staging discards unpublished output only after retirement. Caller-owned in-place output may be partial and must be invalidated or quarantined according to its contract. In a graph, completed side effects cannot be replayed by restarting the graph. A separate retry requires authoritative proof that the relevant unit had no effects and explicit retry policy.
5. Retire confirmed work and release credits, leases and pins. Switching profiles requires a plan prepared against the new generation. If existing working data must move, drain its dependencies, export and transfer or import it, then atomically publish the new binding. A failed migration keeps the previous admitted binding and reports its transfer cost or failure. Rebinding, draining, or retiring one provider generation does not advance an older ticket.

Use a canonical copy route when a foreign buffer cannot be imported. A zero-copy specialization requires matching allocation extent, layout, address space, device and lifetime, compatible synchronization/visibility primitives and a single release authority. Otherwise return a pre-submission rejection when a hard requirement forbids copying. The same logic applies to Arrow batches and device buffers. [Arrow C Device interface](https://arrow.apache.org/docs/18.0/format/CDeviceDataInterface.html), [Vulkan external memory and synchronization](https://docs.vulkan.org/guide/latest/extensions/external.html), [CUDA stream-ordered allocator](https://docs.nvidia.com/cuda/cuda-programming-guide/04-special-topics/stream-ordered-memory-allocation.html)

### Additional interfaces for efficiency

| Owner | Candidate extension | Required base behavior with the extension disabled |
|---|---|---|
| Shared provider | Batch submit, persistent prepared queue, command or graph capture, pinned transfer pools, compatible external memory/event import, sampled device counters | Individual submission, ordinary synchronization and transfer, normal ticket and retirement evidence. A failed optional probe can return an ordinary plan before acceptance. |
| DataFrame | Scan projection and conservative statistics pruning, hash/index reuse, dictionary encoding, fused column kernels, join/group acceleration | Canonical scan with residual predicates and typed operators, including stable ordering, exact duplicate semantics and null behavior. |
| Tile DSL | Matmul library/atom selection, inferred copy/compute overlap, fused epilogues, register/occupancy tuning | An admitted portable implementation of the declared operation and required schedule constraints. Source-exposed asynchronous operations, specified logical slot count, memory scope and numeric permissions are semantic requirements. |

Version extensions separately, advertise individual capabilities, and bind them at prepare time. Partitioning, tuning, and profile evidence affect only legal plan selection. Exact native placement, exact source layout, lifetime and numerical contracts require proof or rejection even when every optional performance extension is disabled.

## What qualifies as a usable selectable backend

Each advertised profile has a clean supported install/build route, a pinned toolchain or supported runtime package, stable SDN binding, supported operation/dtype/capability manifest, an end-to-end executable success path, clear unsupported-case diagnostics, and lifecycle and parity evidence. Profile switches use the original source and documented configuration. Reference, optimized host, portable hybrid, strict native and external connector routes state their actual scopes. Provider compile-only output may be published as such. A route earns native qualification only with independent output validation following genuine device execution and without a hidden host fallback.

The backend coverage ledger names **every** operation family with a complete portable path and explicit native capability dispositions. A hybrid profile can use admitted CPU stages for capabilities outside a backend's native subset; transfers, copy costs and observed execution origin remain visible. No single accelerator is required to implement external I/O, dynamic schemas, effectful host callbacks, or hardware capabilities physically absent from that provider. Enabling another backend never changes the language-level contract.

## Research implications

CUDA streams and events establish submission order and completion in their documented scope. Vulkan queue completion and queue-family ownership transfers require explicit synchronization rules. Arrow device exports can carry a sync event and a producer release callback. Together these support a shared lease and dependency model with provider-specific realizations. They do not support treating arbitrary stream, semaphore, or memory handles as interchangeable. [CUDA asynchronous execution](https://docs.nvidia.com/cuda/cuda-programming-guide/02-basics/asynchronous-execution.html), [Vulkan synchronization](https://docs.vulkan.org/spec/latest/chapters/synchronization.html), [Arrow C Device interface](https://arrow.apache.org/docs/18.0/format/CDeviceDataInterface.html)
