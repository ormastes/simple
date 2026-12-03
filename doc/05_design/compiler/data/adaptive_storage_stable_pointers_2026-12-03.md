# Adaptive storage and stable pointers in Simple

**Architecture, migration, performance and SSpec acceptance plan**  
**Target** `ormastes/simple` · `release/1.0.0` · 2026-12-03  
**Design status** Proposed for implementation. Source inventory and historical measurements are pinned to [782bad6dd40c](https://github.com/ormastes/simple/tree/782bad6dd40c). The branch also advanced to [db894161b673](https://github.com/ormastes/simple/commit/db894161b6737ea123caf67b56e9af39b40d7a91) during preparation. Rebaseline the build, linker and script engine against the landing revision. Acceptance cases, budgets and rollout criteria below describe work to qualify.

**Reading guide.** [Identity and backings](#3-identity-authority-and-storage-architecture) · [Tags and configuration](#4-source-tags-sdn-and-explainable-selection) · [Safe switching](#5-switching-and-transaction-boundaries) · [Engine and loader migration](#6-compiler-interpreter-jit-and-loader-migration) · [Consumer rollout](#7-adoption-by-consumer) · [Dynamic Spy](#8-dynamic-spy-and-profile-guided-selection) · [Performance gates](#9-performance-qualification-and-promotion) · [SSpec acceptance](#10-modern-sspec-release-acceptance) · [Delivery milestones](#11-delivery-sequence-release-gates-and-recovery)

## 1. Decision and release boundary

Give users one typed field and handle API across three physical backings: an embedded owner field, an indexed array, and a sparse hash. Let a source tag or SDN rule select the implementation per site. Compose that choice with the existing collection algorithm, pool-identity rules and layout policy. Use the existing Spy session and `.sprof` pipeline for evidence. A compiler profile can pick a cheaper backing; the owner and type system determine which candidates preserve the contract.

**Ship the static path first.** The first deliverable is one real AST family and one real container site whose choices can be changed by tag or config, exercised by an interpreter and a native build, and explained from the emitted artifact. Add next-snapshot selection for compiler trees, then live backing replacement for an exclusive mutable owner. Shared publication has its own correctness and latency gate. A build that never opts in must keep its current cost profile.

| Question | Decision |
|---|---|
| What does a handle identify? | A logical object or attribute in an owner namespace. Address, array slot and hash bucket are implementation details unless the owner's lifetime contract explicitly fixes the slot. |
| What can a user pin? | The handle representation at an owner/creation site, attribute placement at a field/group, and collection algorithm at a container site. Each can also delegate to config or an eligible `auto` choice. |
| What can change while handles are in circulation? | The backing root and its physical epoch at a qualified boundary. A different handle encoding requires a new compiled ABI, separately typed instance boundary or freshly issued handles in a new revision. |
| What does dynamic Spy control? | The bounded capture window at prepared sites. Capture, automatic selection and permission to migrate are three independent controls. |
| What proves success? | The selected path actually executes, independent oracles verify identity and values, and confidence-bounded end-to-end measurements meet the consumer's budgets. |

## 2. Release inventory and reuse boundaries

| Release evidence | Reuse and remaining work |
|---|---|
| The [pointer layout report](https://github.com/ormastes/simple/blob/782bad6dd40c/doc/05_design/compiler/data/pointer_layout_stable_handle_design.md) and [attribute store](https://github.com/ormastes/simple/blob/782bad6dd40c/src/compiler/00.common/data/attribute_schema_v1.spl) distinguish four constructible placements from two rejected pointer tokens. | Preserve `direct`, `column`, `array_index`, `sparse_hash`. Give `array_ptr` and `hash_ptr` a versioned logical-handle meaning and advertise them only after the selected store passes admission. |
| The [memory design](https://github.com/ormastes/simple/blob/782bad6dd40c/doc/05_design/language/misc/memory.md) describes pool-managed `+T`. [GenArena](https://github.com/ormastes/simple/blob/782bad6dd40c/src/lib/nogc_sync_mut/mem/gen_arena.spl) implements generic slot allocation, checked access and recycling. | Reuse its slot/generation algorithm. Its handle carries two i64 fields, lacks arena identity and its failure path mutates diagnostics. Provide a read-only frozen lookup and define an exhaustion policy before treating it as a cross-owner handle. The global i64 handle pool remains a distinct, narrower API. |
| [Structural EntityRef](https://github.com/ormastes/simple/blob/782bad6dd40c/src/lib/common/structural/identity/entity_id.spl) has a frozen two-u32 wire representation, object slot plus local index. [AST lifetime ownership](https://github.com/ormastes/simple/blob/782bad6dd40c/doc/05_design/compiler/node_lifetime_owner_v1.md) checks owner/incarnation/index on ready handles. | Reuse the structural reference within its snapshot lease. Delegate ready-node validation to the current AST owner. Attribute-slot retirement can require an additional generation even when the containing node is still alive. |
| The [node view pilot config](https://github.com/ormastes/simple/blob/782bad6dd40c/config/data_policy/compiler_ast_binary_expr.sdn) documents source tags, generated views and SDN rules. The [collection config](https://github.com/ormastes/simple/blob/782bad6dd40c/config/data_policy/compiler_collections_v1.sdn) addresses collection creation sites. | Use the shared resolver and retain independent capability rows for the source generator, real compiler pipeline, interpreter and loader. Generator acceptance alone qualifies only that route. |
| The [collection policy](https://github.com/ormastes/simple/blob/782bad6dd40c/src/compiler/35.semantics/perf/resolved_collection_policy.spl) carries allowed representations, hard constraints, a layout policy reference, provenance, mode and digest. The [node architecture](https://github.com/ormastes/simple/blob/782bad6dd40c/doc/05_design/compiler/node_attributes_master_arch_design_plan_2026-11-29.md) defines static selection and optional migration. | Add a versioned pointer-policy component and compose compatible choices. Keep collection algorithms and attribute placement under their current owners. |
| The [release status](https://github.com/ormastes/simple/blob/782bad6dd40c/doc/03_plan/compiler/container/container_attr_profile_collection_status_2026-11-29.md) records the Cranelift i64 fix in PR #13812, with the older full P5 probe awaiting a rerun there. | Treat the historical erased-generic failure as a regression fixture. New handle-backed i64, text, enum, record and optional payloads need actual engine qualification. |

## 3. Identity, authority and storage architecture

One pool or tree owner supplies allocate, validate, read, write, retire and snapshot operations. A private descriptor selects storage, carries the owner's incarnation, and publishes its current root. A node schema supplies field identity, exact types, requiredness, mutability and observable evaluation order. Resolve the physical plan once per eligible owner/site. Keep ordinary static arrays and embedded fields on specialized paths.

| Reference crossing the boundary | Smallest admissible representation | Required proof or runtime check |
|---|---|---|
| Loop-local index with owner already in scope | Local index, width set by capacity | Bounds and unchanged slot meaning throughout use. Append-only storage or a scoped borrow can establish this. |
| Copied reference to a recyclable local slot | Index + generation | Correct owner established by type/receiver or checked token; slot live and generation matches. Exhaustion permanently retires the slot or rotates a fresh, non-colliding owner. |
| Cross-group reference inside an immutable revision | Group/object slot + local ID | Checked descriptor and valid snapshot lease. Each lookup uses the intended snapshot. |
| Cross-group reference into a mutable, reusable pool | Owner token/incarnation + local ID + slot generation, with context-carried fields where proved | Wrong pool, retired pool, recycled slot and unauthorized writes are distinct rejection cases. A public tuple alone grants no write permission. |
| Persisted or transferred identity | Versioned artifact/schema + local identity | Resolve against compatible bytes and mint a fresh process-local capability. |
| Interior address needed by FFI, GPU or DMA | Scoped physical projection | Address space, alignment, range, pin, authority, completion fence and release. The pin blocks incompatible relocation. |

**Keep three versions distinct.** A *slot generation* changes on reuse. An *owner incarnation* changes when a pool is replaced/reset. A *representation epoch* changes on a physical conversion. Rehashing a live object leaves its identity intact. Recycling its slot must make the old handle fail even if the backing stays the same. A `RevisionImmutable<T>` reader retains the root for its leased revision. `FrozenImmutable<T>` readers keep the sealed artifact and a new physical layout creates a fresh artifact. A live read-only view follows the current published root under the owner’s synchronization rules.

**Sizing.** Pick field widths from enforced bounds for objects, slots and reuse lifetime. Report encoded bytes separately from in-memory stride, alignment, pool tables, occupancy bits and free lists. Store common group/epoch information once in a traversal or lease when the checker can prove the scope. Under equality or hashing of handle values, define stable identity and hash behavior across backing changes. Never allow a mutable representation epoch to invalidate keys already inserted in a map.



```mermaid
flowchart TD
    Tags["SPL tags and SDN rules"] --> Resolve["Resolve eligible site plans"]
    Profile["Admitted .sprof evidence"] --> Resolve
    Contracts["Owner, schema and ABI"] --> Resolve
    Resolve --> Static["Static specialization"]
    Resolve --> Adaptive["Adaptive owner descriptor"]
    Static --> Engines["Interpreter, JIT and AOT"]
    Adaptive --> Engines
    Static --> Loader["Artifact and loader admission"]
    Adaptive --> Loader
    Engines --> Spy["Prepared Spy data sites"]
    Spy --> Profile
```

The loader admits the artifact against the contract used by its producer. The control path can install a new physical root after owner admission. A static hot loop goes directly through its selected implementation.

### 3.1 Backings for node fields and container elements

| Backing | On the read path | Suitability and preservation rules |
|---|---|---|
| Embedded (`direct`) | Project the owner's field. A handle to the field resolves owner + node + field. | Useful for small hot required data. An externally observed record offset binds the ABI. For a live switch the owner must already support an indirect root or versioned record layout. |
| Dense array (`column`) | Validate domain, index by node/family ID, test presence when applicable. | Efficient for scans. Charge empty capacity for sparse attributes. Family-local IDs require validation against the family. |
| Compact array (`array_index`, proposed handle-backed `array_ptr`) | Resolve the node's slot or checked handle to the pool, then load. | Preserve the current inexpensive private index. Copies that can survive retirement require a generation or a proof excluding reuse. Growth can move the buffer. |
| Sparse hash (`sparse_hash`, proposed handle-backed `hash_ptr`) | Either look up a stable logical key or resolve a cached pool handle. A key → handle map can serve initial lookup while values live in a slab. | Count hash lookups in the first path; only the cached-handle path can bypass a later probe. Rehash, deletion and reinsertion never give an old copied handle a new occupant. |
| Attribute group | Resolve group + logical row once, then project a checked field ordinal. Use interleaved rows or parallel columns as selected. | Preserve per-field presence and read/write authority. Group identity belongs to the storage owner. Avoid repeating a full external handle for each field. |

A field containing a pointer has **two** independent choices. For example, a node can store its `+Child` handle inline while the child pool uses a hash index over stable slots. Moving the field's storage to a side column need not alter the child pool. Changing the child pool never converts a missing optional field into a present field. Public schema and field access stay typed for every eligible combination.

## 4. Source tags, SDN and explainable selection

Keep `@attr_storage` for field placement and `@collection_algorithm` for indexing. Add `@pointer_impl` for the handle representation of a declared owner or a handle-bearing site whose consumers support the chosen ABI. Apply a class-level default to eligible members and allow a field/creation-site pin. Choose one backing for an allocation domain; creators, copies, APIs and consumers must all agree. A field policy cannot silently re-encode a handle allocated by another owner.

**Illustrative future SPL and SDN.** The pointer annotation and the pointer/config keys below are proposals. Existing placement tokens keep their existing meanings. Add a feature/schema version accepted by readers before distributing a config containing the new keys.

```simple
@node_tree("compiler.ast")
class ExprView:
    @attr_storage("direct")
    kind: ExprKind

    @attr_storage("auto")
    left: +Expr

# The child pool governs the handles its allocator issues.
@pointer_impl("auto")
class ExprPool:
    ...
```

```sdn
data_policy:
    rules:
        child_field:
            site: "compiler.ast.ExprView.left"
            layout: "column"
            pin: true
        expression_handles:
            type: "compiler.ast.ExprPool"
            pointer_impl: "group_generational"
            application: "new_snapshot"
            pin: true
```

Use the release vocabulary in diagnostics and examples. “Embedded” selects `direct`. An array requires a choice between dense node-ID addressing (`column`) and a compact slot (`array_index`). A sparse node-keyed mapping selects `sparse_hash`. The proposed `array_ptr` and `hash_ptr` additionally expose a copied, checked logical reference. Treat bare “array” and “hash” as user-facing families only if a versioned rule explicitly defines their eligible candidates. AoS/SoA concerns row layout; reuse the existing structural layout owner for that dimension. [Layout vocabulary](https://github.com/ormastes/simple/blob/782bad6dd40c/src/lib/common/structural/storage_layout/storage_layout_contracts.spl)

A pointer source pin and the equivalent SDN pin must resolve to the same executable policy digest. Preserve both sources in diagnostic provenance. Safety/ABI restrictions intersect first. Explicit pins must agree. Among applicable hints use site, type, module, project order. A bare `auto` allows an admitted profile to rank the remaining candidates. In the absence of a usable profile, use the versioned deterministic default. Handle external configuration through omitted choices or `auto`; a separate magic “config pointer” representation adds no value.

**Composition and validation.** Enumerate only implementations registered for the concrete type, shape, target, backend and owner. Connect pointer, placement, layout and collection plans by digest. Score complete combinations, including the cost of key hashing, descriptor lookups, generations and empty slots. An ordered-map contract still requires ordered iteration. A conflicting source/build pin, impossible pinned combination or unsupported requested live mode yields a diagnostic with the two sites and eligible repairs. Preserve the legacy AST switch's documented fallback in compatibility mode and record it. Qualification requires a receipt that proves the requested plan executed.

**Example decision.** A sparse mutable attribute with external copies might use a generational pool plus key → slot index, even if direct array lookup is cheaper per visit. A carelessly scored local-index candidate omits the cost of wrong-pool and stale-slot errors by assuming away their required checks. Reject that candidate before benchmarking. Conversely, a fixed owner and an append-only construction phase can justify a local index without per-node group metadata.

Expose through the existing explain/diagnostic path the logical site, owner constraints, source or config provenance, eligible/rejected candidates, selected plan/epoch, application mode, target and evidence coverage. Include semantic schema digest, physical plan digest, instrumentation digest and consumed-profile digest separately in the affected cache keys. Identical placement changes should preserve canonical logical serialization when its version permits it.

## 5. Switching and transaction boundaries

| Existing application mode | Eligible pointer/tree change | First use |
|---|---|---|
| `report_only` | Compute and explain selection; collect candidate timing offline. | Initial deployments, fixed firmware, unknown workload. |
| `next_build` | Specialize internal handle width, lookup and record layout in a newly compiled, ABI-compatible artifact set. | Hot compiler and target loops. |
| `next_instance` | Give future owners a chosen backing. Different internal encodings can coexist only behind a compatible facade or separately typed boundary. | Containers, request/session arenas. |
| `new_snapshot` | Construct and publish a new version. Keep leased old revisions readable. Validate/reissue handles across revisions as required by the API. | AST/HIR/MIR, editor, GUI frame or web document snapshots. |
| `exclusive_live` | Rebuild one owner’s backing under exclusive mutation authority, preserving handle identity. External aliases require compatible resolver semantics even if the container itself is uniquely owned. | Private mutable pools after static/instance results qualify. |
| `shared_safe_point` | Atomically replace the root with epoch-aware readers, bounded reclamation and a defined write protocol. | Later opt-in per owner/provider, with independent concurrency and latency qualification. |

**Migration protocol.** Snapshot the expected root, epoch, semantic revision and authority. Reject incompatible leases, address pins, pending initializers and unsupported move/drop behavior. Reserve space for old root, candidate, temporary index and retained readers. Quiesce writers or qualify a replayable write log. Build the candidate off to the side. Validate logical IDs, values, presence, key equality/order, topology and external references. Publish the new root, plan and physical epoch together against the expected state. Emit one transition receipt. Retire the old root when its leases and callbacks drain.

A pre-publication allocation, validation or cancellation failure leaves the old root serving reads and writes. After publication, recovery must retain newer writes through a further validated transition. For move-only elements, reserve all fallible work before a final infallible move or provide a reversible transfer. A raw observer, open GPU command buffer, FFI borrow, exported map iterator or queued callback can carry an address across the transition. Each owner declares how it fences, delays or refuses that case.

For node trees, define preorder, child order, sharing and cycle policy explicitly. Preserve parent/child relations and identity through compaction, including shared DAG subtrees. Use owner setters for effectful updates. A pure layout conversion must never call user setters, fire logical change notifications per copied field, or replay event handlers. Keep construction obligations, locks, futures, waiter lists and scheduler state in stable owner sidecars with a single authority. A physical conversion bumps only the physical epoch unless a real semantic edit occurs.

## 6. Compiler, interpreter, JIT and loader migration

The first vertical slice is a real binary-expression attribute read and write. Build the same input through the present direct owner, then through the selected backing. Preserve the canonical logical AST/HIR output and the observable result of the compiled program. A physical optimization may legitimately change lowered MIR or machine code. For those artifacts compare logical operation counts, evaluation order, outputs and error behavior, and inspect the expected physical change independently.

| Boundary | Change to implement | Performance and qualification gate |
|---|---|---|
| Frontend and HIR | Normalize a field tag and equivalent SDN row to a typed site. Reuse the AST owner's incarnation and existing accessors. Bind field type, readiness, mutation authority and source span once. Keep a logical read, write or read-modify-write identifiable through lowering. | The default build preserves its canonical AST/semantic fingerprint. Nested assignment updates its real owner. A getter, RHS or index with observable effects executes once. |
| Semantic checks and MIR | Resolve the eligible plans once in the driver context, freeze before worker fan-out. Materialize a checked logical place with its owner, local ID and required generation or snapshot lease. Lower dense scans to base-plus-stride, sparse lookup to the established collection path, and managed resolution to the selected owner operation. | Hoist a base/epoch check over a loop only with a valid mutation/alias proof. Reacquire after an invalidating call, await, retire or swap. Inspect emitted MIR and machine code for a representative static loop; count policy lookups, helper calls, checks and allocations. |
| Interpreter and bootstrap | Route normal field reads, writes, nested assignment and container element access through the same semantics in the core evaluator and MIR interpreter. Keep an owner-qualified logical address in evaluator values. Rebuild bootstrap stages with old artifacts readable according to their documented version contracts. | Differential fixture exercises missing attributes, valid zero values, stale and wrong-owner handles, copied handles, assignment ordering and snapshot reads. Record actual seed, stage, evaluator, backend and executable digest. |
| JIT | Specialize a hot site for admitted layout, schema, target and physical-plan generation. Guard specialized entries that consume a mutable resolver. At invalidation, divert new entries to the checked generic path and recompile within the code-generation budget. Active old frames require valid old leases or a qualified deoptimization with a precise restart point before any repeated effect. | Tier promotion requires verified typed MIR. Charge compilation, guard misses and retained code to the benchmark. An execution receipt supplies the actual engine/provider and any fallback reason. |
| Native AOT and plugins | Feed verified physical bindings into each enabled backend and the host-static or dynamically loaded provider. Use the native projection path for supported address recipes. Hold exposed record widths, alignment, calling convention and descriptor versions to the declared binary interface. | Execute the real emitted binary on the target or documented runner. Validate producer and consumer built separately. Record unsupported lanes explicitly, including the responsible lowering or provider. |

Implementation anchors in the release tree include the AST storage switch, HIR attribute sites, core evaluator, MIR projection lowering, native projection test and JIT witness. [AST switch](https://github.com/ormastes/simple/blob/782bad6dd40c/src/compiler/10.frontend/core/_AstExpr/expr_attr_switch.spl) · [HIR access sites](https://github.com/ormastes/simple/blob/782bad6dd40c/src/compiler/20.hir/hir_lowering/attr_access_sites.spl) · [Core evaluator](https://github.com/ormastes/simple/blob/782bad6dd40c/src/compiler/10.frontend/core/interpreter/eval_access.spl) · [MIR interpreter](https://github.com/ormastes/simple/blob/782bad6dd40c/src/compiler/95.interp/mir_interpreter.spl) · [Projection lowering](https://github.com/ormastes/simple/blob/782bad6dd40c/src/compiler/60.mir_opt/mir_opt/storage_projection_lowering.spl) · [Native projection spec](https://github.com/ormastes/simple/blob/782bad6dd40c/test/01_unit/compiler/backend/native/storage_layout_native_projection_spec.spl) · [JIT witness](https://github.com/ormastes/simple/blob/782bad6dd40c/src/compiler/95.interp/execution/jit_cache_witness_v1.spl)

### 6.1 Artifact identity and loader admission

1. Partition identities by dependency. Semantic HIR keys consume schema, ownership and observable policy. Specialized MIR, native objects and JIT entries also consume the resolved physical-plan digest, codec/provider versions, target and ABI. Instrumented objects consume the Spy instrumentation digest. Record the admitted profile digest and provenance for a decision. Key an artifact on any consumed profile facts that can change its bytes. A session start/stop alone leaves the compiled identity intact.
2. Version the physical-plan reference in a compatible manifest extension. Keep the frozen V1 wire encoding for existing producers and readers. Record internal plan identity for code that hardcodes offsets and public layout ABI for interfaces that pass inline records or handles. Readers of legacy artifacts may use the original representation under the original admission rules. Reject unknown required capabilities or a missing required plan before activation. Key the fast path on validated identities and decode its descriptor once.
3. On mmap/cache restore, verify manifest and segment bounds, element width/alignment, target, endian/codec, IDs and schema. Use the snapshot's durable identity to rebind local references and mint fresh process-local capabilities. A raw address, a stale AST incarnation or a serialized mutation token cannot establish authority in the new process.
4. For a compatible SMF code replacement, reuse the pinned manifest admission path. Pin readers, stage the candidate and publish a single generation transition. A consumer with a baked-in field offset requires matching layout ABI or coordinated rebuild. The existing loader already refuses incompatible replacement. A pointer-plan rollout that changes exported encoding requires a new versioned boundary or parallel process/image with explicit conversion.
5. Keep code generations and data epochs distinct. Bind dependent JIT sites, images, callbacks, pinned snapshots and Spy maps to the generations they actually use. Drain or retire each with its owner. Refuse another live conversion if budgets cannot cover existing readers, old/new roots and code maps. An idle-symbol timeout supplies a reclamation candidate; only a lifetime owner can authorize unmapping.
6. Before publication, allocation, cancellation or validation failure releases staged resources and the original owner continues serving. The existing loader tests a generation-checked rollback of a failed image load. A published data root that already accepted writes needs a new transactional conversion, replay of those writes, or continued service from the new root. Repointing it to an earlier snapshot would lose committed work.

Reuse the release cache digest, pinned interpreter archive path, SMF unit identity, hot-swap reader/publisher and mapping lifetime machinery. Pointer plan metadata, JIT guards and engine-wide consumers in this section are proposed integration work. [Cache identity](https://github.com/ormastes/simple/blob/782bad6dd40c/src/compiler/00.common/cache_contract/data_policy_cache_identity_v1.spl) · [Interpreter package load](https://github.com/ormastes/simple/blob/782bad6dd40c/src/compiler/95.interp/load_facade/interpreter_load_facade_v1.spl) · [Unit identity](https://github.com/ormastes/simple/blob/782bad6dd40c/src/compiler/80.driver/unit_identity.spl) · [SMF hot swap](https://github.com/ormastes/simple/blob/782bad6dd40c/src/compiler/99.loader/hot_swap_pin.spl) · [Failed-load rollback spec](https://github.com/ormastes/simple/blob/782bad6dd40c/test/01_unit/compiler/loader/hot_swap_rollback_spec.spl) · [Generation sweeper](https://github.com/ormastes/simple/blob/782bad6dd40c/src/compiler/99.loader/loader/generation_sweeper.spl)

### Compiler tree rollout in dependency order

| Stage and first site | Migration and optimization | Oracle before widening |
|---|---|---|
| Parser/AST binary expressions | Migrate span, operator and children behind existing owner accessors. Pilot required fields and one sparse optional analysis value. Construct through the mutable builder, then publish checked ready handles. Preserve family typing, diagnostics and single-evaluation semantics. | Same parsed structure and fingerprint with tags/config off and on. Reset and restore invalidate the previous ready handles. Cold and warm runs measure parse time, peak memory and allocations separately. |
| HIR per module | Start with source spans, flags or a phase-local side table. Use interned file IDs and compact columns where a scan reads the same fields. Release temporary bridge objects as soon as the owning phase allows. | Identical type results, diagnostics, spans and canonical HIR codec. Capture per-module high-water memory across real parallel workers. |
| MIR per function/pass | Pilot analysis metadata or an extern-symbol lookup. Keep logical typed places visible until specialization. Use dense block-local numbering in sealed pass scopes, and ordered or hashed storage only where traversal semantics allow it. | Reproduce the frozen P5 outputs where byte equality applies. Verify IR shape, backend witness and executed result on paths where an intentional physical lowering differs. |
| Incremental build, LSP and loader | Carry the resolved policy through compilation context and artifacts. Bind edits to a fresh tree revision. Cache canonical logical snapshots independently of backend-specific offsets. | Two concurrent builds with different SDN/profile inputs cannot share physical artifacts incorrectly. A source-only edit invalidates dependent semantics. A pure layout change rebuilds the physical dependents and retains eligible logical cache hits. |

**Optimization priorities.** Avoid per-field resolver dispatch in static compositions. Fuse loops over dense family columns, hoist an owner/epoch guard over a checked batch and use the current root once per batch. Keep masks for optional fields separate from valid zero values. Amortize hash/probe work with cached logical handles only where repeated reads justify the additional handle cells. Pool compact integer IDs where enforced capacity allows it. Use chunked storage or an immutable side index when growth and snapshot copying dominate; benchmark the extra directory load and retained chunks. Fetch data lazily only when cold-start cost improves in the actual driver and all failure/ordering obligations survive.

**Build cost and footprint.** Keep SPY, profile readers, cold converters and target-specific backends outside the static-off compiler/loader closure when possible. Instantiate only combinations selected in the build, share cold fallback or validation helpers per representation family, and cap JIT specialization by site. Report empty-main, hello-world, and small multi-file cold/warm builds: compiler start-to-first-action, compile/link/load time, output bytes, mapped versus resident bytes, dynamic library count and initializer calls. Recheck the warm incremental path separately from full bootstrap. A faster dereference that grows the common binary or slows startup must satisfy the same product gate.

## 7. Adoption by consumer

Admit each site independently. Ship the first working vertical slice through real source, compiled and interpreted execution, profile capture and replay. Each subsequent consumer has a different unit of ownership and a different observable result.

| Consumer and current owner | First proposed change and application boundary | Acceptance fixture and performance evidence |
|---|---|---|
| **GUI scene and window manager.** `UiSceneColumnArenaV2` already preallocates front/back words and leases bounded partitions for direct writes. [Arena](https://github.com/ormastes/simple/blob/782bad6dd40c/src/lib/nogc_sync_mut/ui/ui_scene_column_arena_v2.spl) · [existing SSpec](https://github.com/ormastes/simple/blob/782bad6dd40c/test/01_unit/lib/nogc_sync_mut/ui/ui_scene_column_arena_v2_spec.spl) | Begin with optional per-widget metadata or hit-test side indexes behind an owner. Keep the public DrawIR layout versioned. Admit a new backing at the next completed frame or scene generation. A render or input reader holds its generation until completion. Exercise the same-holder write path under the interpreter. | Animate a scrolling tree while a reader holds the front frame, mutate a deep subtree, remove and reuse a widget, then present. Assert exact command order, hit target and dirty spans, compare deterministic software pixels and check stale widget rejection. Use frame p50/p95/p99, input-to-present time, bytes uploaded and peak simultaneous front/back/retired bytes. The existing direct writer's `commit_copy_bytes` must stay zero. |
| **Browser DOM, layout and script bindings.** The script bridge resolves page-object routes against a DOM root and identity index. The GPU-web ingestion path separately owns a frozen column schema and CPU builder oracle. [JS DOM bridge](https://github.com/ormastes/simple/blob/782bad6dd40c/src/lib/gc_async_mut/gpu/browser_engine/js/dom_bridge.spl) · [DOM arena](https://github.com/ormastes/simple/blob/782bad6dd40c/src/lib/gc_async_mut/gpu/browser_engine/gpu_web/dom/dom_arena_types.spl) · [DOM SSpec](https://github.com/ormastes/simple/blob/782bad6dd40c/test/01_unit/lib/gpu_web/ingest/dom_arena_spec.spl) | Pilot a sparse optional attribute table on a new document snapshot. Keep script-visible object identity and listener registrations anchored to the document owner. Translate into the GPU schema at its existing publish boundary. JS, SimpleScript and WASM adapters each need their own qualified handle table where exposed to guests. Retain an already observable detached object according to its bridge contract; a recycled ID may never redirect it to a different DOM object. | Parse identical UTF-8 input, detach/reparent nodes, dispatch listeners and navigate. Compare canonical DOM and attribute order, script-observable reads/writes, style/layout output and target delivery against the baseline. For every enabled bridge, exercise a retained handle across a snapshot and teardown. Measure parse-to-first-layout, per-frame style/layout cost, guest↔host lookup cost, retained bytes after repeated navigations and CPU/GPU upload bytes. Attribute format parity and actual GPU execution have separate receipts. |
| **Embedded NVMe.** The task pool already stamps handles with generation. Its local validator assumes the pool context, so cross-pool access needs a checked owner. The RV32 four-core path supplies a bounded index-message workload. [Task pool](https://github.com/ormastes/simple/blob/782bad6dd40c/examples/09_embedded/simpleos_nvme_fw/fw/fw_pool.spl) · [pool checks](https://github.com/ormastes/simple/blob/782bad6dd40c/examples/09_embedded/simpleos_nvme_fw/fw/task_pool_fail_closed_check.spl) · [four-core host oracle](https://github.com/ormastes/simple/blob/782bad6dd40c/examples/09_embedded/simpleos_nvme_fw/fw_rv32/ipc_fourcore_check.spl) | Pin a bounded pool, encode private intra-pool indices compactly, validate pool/slot/generation at cross-pool boundaries. Use `next_build` for encoding changes. Keep queue widths, DMA buffers, register addresses, completion ownership and memory barriers under their existing device contracts. Use preallocated per-core Spy buffers when supported. | Saturate queues/pools, inject stale completions after slot reuse, hold DMA completion, then reset. Assert the same host completion data/status and ordering, exact-once release, bounded exhaustion and zero post-init allocations for the fixed-pool path. Record cycles per command, peak SRAM, worst observed service time, and p99 latency under the same I/O mix; report QEMU and board results separately. |
| **BuildRunner and other services.** BuildRunner binds an immutable manifest context to the task journal, with attempt and logical identity tracked separately. [Task database](https://github.com/ormastes/simple/blob/782bad6dd40c/src/app/buildrunner/task_database.spl) · [session SSpec](https://github.com/ormastes/simple/blob/782bad6dd40c/test/01_unit/app/buildrunner/database_session_owner_spec.spl) | Pilot a per-run, owner-private task lookup index. Select its implementation on creation. Durable journal keys and remote task/result identity continue to use the established codec. Other projects can register a site with its owner, allowed representations, epoch boundary, semantic oracle, workload and budgets. | Submit the same graph under each layout, retry one task, reorder completions, inject a previous-attempt result and restart from the journal. Compare admission, terminal states and reproducible output digests. Track lookup cost, submit-to-admit latency, peak RSS and journal size across graph sizes. |

## 8. Dynamic Spy and profile-guided selection

Reuse the adaptive collection control plane and the existing `.sprof` pipeline. A source or SDN pin fixes an eligible implementation. For `auto`, the planner ranks eligible combinations at a named site. Persist the selected layout, pointer encoding, collection algorithm, application mode, decision provenance, policy digest and consumed-profile digest. Source and SDN pins with equivalent semantics produce identical canonical digests. The loader and compiler use the physical plan as a cache dependency. [Collection policy record](https://github.com/ormastes/simple/blob/782bad6dd40c/src/compiler/35.semantics/perf/resolved_collection_policy.spl) · [Existing replay and feedback guide](https://github.com/ormastes/simple/blob/782bad6dd40c/doc/07_guide/language/profile_switchable_container_feedback.md)

**Control contract.** The release trace host derives the adaptive container flag from `simple.trace/observer-v1`. Dynamic starts disabled and becomes active after successful start. The control owner updates participants after start and request-stop. The absent-extension legacy mode preserves prior container profiling. Malformed configuration disables tracing. Wire opt-in pointer owners into the same lifecycle, including owners created during a session. Static-off binaries should omit pointer observation dependencies. Prepared/inactive binaries may have a guard and cold metadata. A failed start, a second stop or an unsupported backend must yield an accurate session result. [XRay trace host](https://github.com/ormastes/simple/blob/782bad6dd40c/src/lib/nogc_sync_mut/trace/xray_data_profiling_v1.spl) · [Adaptive map](https://github.com/ormastes/simple/blob/782bad6dd40c/src/lib/nogc_sync_mut/src/collections/adaptive_map.spl)

| Proposed data | Where and why |
|---|---|
| Logical node reads, writes and occupancy | Aggregate at typed field sites. Count one logical access even if its lowering probes a hash and loads an array. Use occupancy and co-access to compare embedded, dense, grouped and sparse placements. |
| Handle resolution, same/cross-group accesses, validation failures and slot reuse | Aggregate by pointer creation/access site, target and epoch. These observations price checks and table accesses. The type/lifetime contract determines which checks apply. |
| Lookup/scan mix, probes, resize, alloc/free, retained and copied bytes | Join existing collection observations with the arena identity. Cost the complete resolver-plus-container path. Use dedicated counters for cache/TLB misses when supported. |
| Transition time, temporary peak bytes, blocked pins and deferred reclamation | Emit one transition outcome per owner request. Distinguish an observed absence of transitions from disabled or lost capture. |

Use bounded numeric per-worker samples. Keep keys, payloads and raw addresses out of the profile. Extend framed records and the cold codec with a versioned pointer family. Preserve the V1 64-byte layout, event ordinals and metric states. Identify captures by module instance and generation, site, schema, target/backend, workload, trace session and representation epoch. Keep compiler-host evidence separate from guest/application data. Count loss and saturation explicitly. An incomplete, stale or incompatible profile falls back to the permitted default with a reason. The Spy callback only records observations. Evaluate switch requests on the owner control path at the selected application boundary. [Wire contract](https://github.com/ormastes/simple/blob/782bad6dd40c/src/lib/common/trace/data/data_observation_contracts.spl) · [Data codec](https://github.com/ormastes/simple/blob/782bad6dd40c/src/lib/common/trace/data/data_sprof_v1.spl)

**Qualification sequence.** Start with a pinned implementation and record a known mix of operations before, during and after a Spy window. Check exact counts for deterministic unsampled fixtures. Force buffer loss and verify `Dropped` survives drain/export/import. Replay on the same admitted site and check the selected plan, receipt and emitted operations. Change schema, target or site in independent negative runs. Stop and reload a module with a distinct generation, then prove that old events cannot tune the new instance. Run two concurrent compiler sessions with different profiles and compare the resulting receipts to their isolated controls. Record a separate decision when an observed candidate is eligible yet fails its timing or peak-memory budget. [Control spec](https://github.com/ormastes/simple/blob/782bad6dd40c/test/01_unit/lib/nogc_sync_mut/trace/xray_data_profiling_v1_spec.spl) · [Profile reader spec](https://github.com/ormastes/simple/blob/782bad6dd40c/test/01_unit/app/optimize/sprof_data_observation_spec.spl)

**Dynamic provider and module reload.** At module load, register the site's cold map (module instance, executable digest, code generation, logical site and provider capabilities). A prepared module loaded mid-session adopts the active capture generation only after map registration succeeds. On stop/hot unload, disable new production, drain in-flight records under their original map, then retire the registration when the last consumer releases it. Reuse of a numeric site ID in a replacement module must resolve to its new map. For a static-off image, report data-site capability unavailable. Plan selection, validation and ordinary operations continue with the admitted configuration.

## 9. Performance qualification and promotion

### Release evidence used for calibration

| Recorded experiment | What it establishes |
|---|---|
| Native collection point operations | Existing measurements report 16–29 ns/op for builtin Dict, 742–1,207 ns/op for adaptive hash, 1,405–15,082 ns/op for linear and 1,072–2,053 ns/op for ordered on that harness. Four policies produced identical 4,589 MIR bytes. Reuse the builtin control at every proposed hot site. [Status record](https://github.com/ormastes/simple/blob/782bad6dd40c/doc/03_plan/compiler/container/container_attr_profile_collection_status_2026-11-29.md) |
| Windows P5 layout fixture | Four fixtures and six active configurations produced 274,399 byte-identical baseline HIR+MIR bytes. The status record separately credits PR 13812 for passing Cranelift checks on the four existing placements. The older P5 i64 row requires a fresh run. [Fixture report](https://github.com/ormastes/simple/blob/782bad6dd40c/doc/05_design/compiler/data/node_tree_storage.md#14-windows-native-lane-measurements-s1-s2-s3--p5-2026-12-02) |
| Earlier interpreter AST census | In six modules, `extra` populated 101 of 24,936 expressions. Separate alternating parse trials had substantial wall-time drift and approximately equal 231 MB peaks. This motivates a sparse candidate and a quieter paired experiment. [Node measurements](https://github.com/ormastes/simple/blob/782bad6dd40c/doc/05_design/compiler/data/node_tree_storage.md#74-ast-placement-census-measured-2026-11-14-node-attribute-step-3) |

**Why to start with a narrow site.** In the recorded native probe even the low end of the adaptive hash measurements is over 25 times the high end for the builtin Dict. That gap measures a particular implementation and workload. It makes retaining the builtin candidate, measuring dispatch and boxing, and timing an entire compiler pass essential before enabling an adaptive map at a hot attribute site.

### Proposed benchmark protocol

1. **Comparison set.** Current shipped default, direct/column/array-index/sparse-hash as applicable, checked generational pool, grouped resolver and proposed adaptive mode. Test the policy-unset build first. Use specialized direct access as a lower-bound control where legal. Capture pinned, auto-report and auto-applied results.
2. **Workloads.** Sweep contiguous and random access across small/cache-resident/large datasets, sparse-to-dense occupancy, read-heavy versus churn-heavy, one versus many pools, identity copies and serial versus parallel traversal. Include capacity growth, hash rehash, pathological collisions, stale inputs and snapshot pressure. Record bytes per live and allocated element, handle array bytes including padding, descriptor/index bytes and peak temporary plus retained storage. Use actual target layout and allocator counters.
3. **Measurement.** Pin source, compiler binary, runtime, backend, target, CPU governor where available, dataset/seed, worker count, cache policy and active provider. Warm JIT or measure cold startup in separate rows. Randomize paired A/B order, start with at least ten independent pairs and report median paired ratio and 95% bootstrap interval. Repeat or report inconclusive when the interval crosses the gate. Collect enough per-operation or frame samples for p95/p99. Retain raw timings, uncertainty, wall/CPU, high-water memory, configuration and output fingerprints. Report process-tree PSS or cgroup peak on Linux when available and label Windows working-set measurements explicitly.
4. **Overhead isolation.** Run baseline, policy enabled/static Spy off, prepared/inactive, active observation with plan pinned, profile replay without collection, and live conversion under load. Check generated IR/symbol maps for static-off and count actual observations in the active fixture. Separate compiler specialization time, startup/load time, steady-state time, migration pause and old-generation retirement time.
5. **Promotion gates (proposed initial targets).** On nominated unaffected workloads require upper 95% paired wall-time ratio at most 1.02 versus baseline for static-off and prepared/inactive, with predeclared memory ceilings. Promote a default only with semantic parity and a named objective, initially ≥5% elapsed-time improvement or ≥10% peak-memory reduction backed by the confidence interval; apply the 2% wall-time guard to memory-only wins. Use product-specific frame, tail-latency and firmware deadline budgets declared before the trial. Active capture has its own signed-off CPU/loss budget. Keep inconclusive candidates opt-in.
6. **Migration economics.** Require remaining operations times conservative saving per operation to cover build, validation, publication, retirement and ongoing resolver overhead. Check a separate peak-memory inequality covering old storage + new storage + temporary indexes + pinned revisions. Enforce a minimum observation window, benefit margin, cooldown and maximum switches. An oscillation fixture, a memory-cap refusal and an injected failure before publication must leave a valid authoritative representation.

Existing runnable anchors include the [footprint probe](https://github.com/ormastes/simple/blob/782bad6dd40c/test/05_perf/compiler/data/node_storage_footprint_probe_spec.spl), [native arena proof](https://github.com/ormastes/simple/blob/782bad6dd40c/scripts/check/check-native-collection-arena-proof.shs) and [debug Spy performance spec](https://github.com/ormastes/simple/blob/782bad6dd40c/test/05_perf/app/debug/debug_spy_mode_perf_spec.spl). These gates qualify a candidate separately for each engine, target and workload family.

## 10. Modern SSpec release acceptance

The acceptance unit is one **production route × backend × target × scenario**. Record the required behavior, input fixture, independent expected result, typed selectors, adverse control and exact program exercised. A parser accepting a tag qualifies parsing. Runtime qualification additionally requires the selected store, consumer and binary to execute. All scenarios below are **planned**. Assign `AUTHORED_UNRUN` after a real spec lands, and issue execution receipts separately for each lane.

### A concrete end-to-end scenario

Proposed fixture `ptr_switch_probe` is a small Simple application built with the lane's compiler and run through its loader. Its `grow-rehash-retire` operation creates node A with value 41, copies its handle twice, forces backing growth and one physical backing change, reads through the first copy, retires A, forces reuse of A's slot for node B with value 99, and reads through the second copy. The production resolver supplies each observed value/status. The probe emits one machine-readable result only after exercising the requested route. The runner supplies the executable's verified path as `probe_path`. The following is proposed scenario code using existing SSpec comparison APIs.

```simple
use std.spec.*
use std.process.{process_run}
use std.common.spec.evidence.model.{
    check_exact_selector, selector_json_pointer, oracle_spec, EvidenceStatus
}
use std.common.spec.evidence.evidence_comparator.{compare_evidence}
use std.common.spec.evidence.format.json_document.{json_to_evidence}

describe "Copied handles across backing transitions":
    it "preserves a live identity and rejects a copy after slot reuse":
        # @req PTR-LIFE-01 PTR-SWITCH-01
        step("Run the selected binary through growth, a backing change and slot reuse")
        val (stdout, stderr, code) = process_run(probe_path, ["grow-rehash-retire"])
        expect(code).to_equal(0)
        step("Read the transition and both dereferences from the production probe")
        val evidence = json_to_evidence(stdout, "ptr/switch/reuse")
        expect(evidence.parse_ok).to_equal(true)
        val oracle = oracle_spec("ptr/switch/reuse", [
            check_exact_selector(selector_json_pointer("/old_backing"), "array"),
            check_exact_selector(selector_json_pointer("/new_backing"), "hash"),
            check_exact_selector(selector_json_pointer("/live_value"), "41"),
            check_exact_selector(selector_json_pointer("/same_slot"), "true"),
            check_exact_selector(selector_json_pointer("/retired_access"), "stale"),
            check_exact_selector(selector_json_pointer("/new_value"), "99")
        ])
        step("Verify all six independently specified outcomes")
        val result = compare_evidence(evidence, oracle)
        expect(result.status).to_equal(EvidenceStatus.passed)
        expect(result.summary).to_equal("6 check(s) passed")
```

The six output fields form this fixture's proposed closed JSON schema. Attach separate typed evidence for a resize/rehash counter, generations and publication epoch so a producer that bypasses the target route also fails. Once the affected lane passes, temporarily disable generation comparison in an isolated test build, observe the stale-access assertion turn red, and restore it to green. Record an observed pre-repair RED separately whenever the test covers an actual defect.

For the release manual, pin the exact source requirement and artifact identities next to each scenario. Use `# @inline` and `# @include(...)` where setup is shared across the tag/config, interpreter and native variations. Associate each typed capture, selector and comparison with the step that caused it. Keep the user-visible action sequence readable in generated Markdown and fold the executable body underneath. Archive the machine-readable evidence manifest as the release record.

### Acceptance catalogue

| ID | Production action and independent oracle | Adverse control or distinguishing check |
|---|---|---|
| PTR-POLICY-01 | Generate/compile one `@node_tree` view from an explicit tag and an equivalent SDN pin. Compare canonical policy/plan digests, execute the generated accessors, and verify the selected physical route. Test site, type, module and project scope. | Conflicting hard pins must reject before materialization. A stale, low-coverage or wrong-target profile selects the documented default for `auto` and records the reason. |
| PTR-LIFE-01 | Allocate two distinct pools with identical first slot/generation. Exercise growth, pool reset, group reuse and counter exhaustion. Require rejection of foreign/stale handles and preservation of the unaffected object's exact value. | Supply a handle to the wrong owner with matching numeric fields. Saturate a small counter via an explicit test injection and verify terminal retirement. |
| PTR-SWITCH-01 | Run read, write, presence, clear and retire on embedded, column, compact array and sparse hash. Exercise actual mutable conversions and compare to a hand-computed sequence or independent map model. Validate AoS/SoA group rows and neighboring fields. | Deliberately drop a row or swap two IDs during a test conversion. Switch while holding a physical lease and require a reasoned refusal. |
| PTR-TX-01 | Inject allocation failure and cancellation immediately before publish. Check root, epoch and contents. After publish, write a new value through a live handle and read the old value from a pinned revision. | Bound old-root retention and capture reclamation after lease release. Force a competing writer to verify the advertised serializable outcome. |
| PTR-ENGINE-01 | Compile one fixed fixture in interpreter, JIT and AOT lanes. Check exact observable values and diagnostics against hand-authored expectations; compare canonical logical output at the same IR stage on equivalent builds. | Force a backend refusal or the fallback path. The explicit placement lane must reject or expose the fallback distinctly. Capture the invoked backend and artifact hash. |
| PTR-LOAD-01 | Save in one process, reload in a fresh process, resolve durable IDs into the new owner, and verify topology/value. Load a new module generation while an old revision remains leased. | Change schema/codec/ABI/target or truncate a section. Check clean rejection before publication, preserved active root, and fresh local authority on valid reload. |
| PTR-SPY-01 | Start dynamic capture after creating a pool. Issue 3 reads while inactive, 2 while active, and 4 after stop. All nine reads have fixed expected values. In a lossless un-sampled test session the reader observes exactly two logical read events with matching site and generation (an aggregated record may have count two). | Restart a session, reload a module, deliberately overflow a bounded capture ring, and assert the new generation and explicit loss state. Verify a backing change yields exactly one transition and zero synthetic field writes. |
| PTR-GUI-01 | Drive the real input adapter to focus and activate a nested control, change backing, and repeat. Assert target/focus ID, exactly one callback per action, and known geometry/clip using scene selectors. | Delete and recycle the control under queued input. The stale event must never reach its replacement. Perform pixel comparison only on a named renderer, viewport, deterministic font and scale. |
| PTR-WEB-01 | Mutate and detach/reinsert DOM nodes through the script/host boundary. Verify object identity within its documented lifetime, document order, event target and render tree at a fixed viewport. | Navigate or close the document while retaining a wrapper. Check the specified expired-wrapper behavior and unchanged old snapshot. Exercise a module reload and attribute-provider fallback. |
| PTR-FW-01 | Drive a bounded task pool to capacity, queue a handle, retire and reuse the slot, then deliver the old completion. Assert exact status, completion count and unchanged replacement task state. | Record post-initialization allocation-count delta zero on an instrumented build. Keep host simulation, QEMU and board evidence as distinct rows. |
| PTR-PERF-01 | Run original and candidate binaries against identical input manifests, capture correctness hashes, actual plan receipt, timings, peak live/retained memory and missing samples. | Disable the candidate and prove the receipt changes. Invalid/reordered/missing samples and skipped operations invalidate the comparison. |

### State-machine, concurrency and compatibility cases

- **PTR-MODEL-01.** Generate deterministic command sequences over allocate, alias, get, set, remove, reuse, grow, rehash, switch, snapshot, reset and restore. Keep an independent map keyed by monotonically assigned test identities. After each command compare all live values, stale outcomes, presence and snapshot contents. Save the failing seed and minimized sequence as a permanent SSpec fixture.
- **PTR-RACE-01.** With a deterministic scheduler, hold reader A on epoch E, stage an exclusive writer, inject a competing writer and a captured callback, publish E+1, and release in every targeted order. Count retire/drop exactly once. Verify time/memory-bounded refusal when a reader stays pinned. Repeat with actual threads on every supported atomics/memory-order target.
- **PTR-CACHE-01.** In fresh processes, compile two callers against the same logical schema with different physical plans. Test allowed logical reuse, physical cache misses, legacy manifests, truncation and unknown mandatory feature bits. Record the exact cache keys and loader result. Reload with a live old JIT frame and verify each frame reads from its admitted generation.
- **PTR-API-01.** Verify scalar zero, absent, initialized empty, explicit null where allowed, required/pending, nested update, move-only value destruction and ordered map iteration. Insert a handle as a key and query it before and after a backing switch. Exercise GC and no-GC compositions separately, including the traced payload owner and deallocation count.
- **PTR-BUILD-01.** Execute a multi-worker build under two policies, restart from its journal and forcibly deliver a stale worker attempt. Compare outputs and terminal states to a hand-authored dependency/attempt oracle. Release gates include no cross-context policy contamination and no surviving old worker authority.
- **Fault calibration.** Disable one scoped check, change one field selector or publish an intentionally inconsistent root in a private qualification build. The designated assertion must fail for the intended reason. Restore the correct code, rerun with the same fixture, and retain both receipts. Run a missing-provider/zero-sample control so silent fallback cannot look like a win.

### Running, preserving and publishing evidence

Start with existing release entry points and extend them at their owning layer. Suggested commands use the checkout's actual runner syntax.

```sh
bin/simple test test/01_unit/compiler/data/attribute_layouts_spec.spl
bin/simple test test/02_integration/compiler/data/ast_attr_apply_spec.spl
bin/simple test test/01_unit/lib/nogc_sync_mut/trace/xray_data_profiling_v1_spec.spl
bin/simple test test/03_system/tools/spipe/examples/live_json_capture_spec.spl
```

Use `test/01_unit/` for resolver rules, identity arithmetic and wire bounds, `test/02_integration/` for producer/consumer joins, `test/03_system/` for actual application/compiler/load flows, and `test/05_perf/` for controlled paired measurements. Persist the spec/fixture hash, revision, executable identity, selected plan, backend, target, command, scenario/assertion counts, exit code and artifact digests. Treat a missing provider or zero executed examples as a blocked lane. Distinguish reference-model, injected-fault, bootstrap-seed and self-hosted product evidence.

Use closed typed selectors with expected cardinality for binary fields, protocol payloads, scene/HTML and GUI action outcomes. Retain an adverse control proving each critical oracle detects a wrong result. Report executed branch outcomes over instrumented outcomes per owner/platform and document unexecuted cases. Generate the mirrored manual under `doc/06_spec/` from the approved executable spec and typed evidence manifest `simple.sspec.evidence.v1`. Sources for the conventions and worked production-adjacent examples follow. [Scenario manual](https://github.com/ormastes/simple/blob/782bad6dd40c/doc/07_guide/infra/sspec_scenario_manual.md) · [Typed evidence](https://github.com/ormastes/simple/blob/782bad6dd40c/doc/07_guide/infra/sspec_typed_evidence.md) · [Real JSON evidence scenario](https://github.com/ormastes/simple/blob/782bad6dd40c/test/03_system/tools/spipe/examples/live_json_capture_spec.spl) · [Seed annotation acceptance boundary](https://github.com/ormastes/simple/blob/782bad6dd40c/test/02_integration/compiler/data/node_attr_seed_acceptance_spec.spl)

## 11. Delivery sequence, release gates and recovery

This sequence can land in independently reviewable changes. Keep separate evidence for each target, execution engine and consumer. A phase exits on the named artifact and its executed gate.

| Milestone | Implementation owner and deliverable | Dependency and exit gate |
|---|---|---|
| M0. Baseline | Compiler data, performance and SSpec owners pin fixtures, current outputs, policy-off binaries, resource budgets and a target/lane matrix. Inventory persisted wire and exported ABI boundaries. | Start here. Reproduce the original outcomes, run the four legacy placements, and verify the two unsupported tokens produce their current diagnostic. Record any existing lane failures. |
| M1. Identity and policy | Structural identity + AST owner add typed owner scope, checked reuse/reset/exhaustion and deterministic pointer-policy resolution. Emit human-readable source spans and machine-readable decision receipts. | M0. Same tag/SDN configuration resolves identically. Wrong owner and retired handles fail against real pools. New mandatory capabilities are refused by readers that lack them. |
| M2. One static vertical slice | Data store + frontend + interpreter + one native backend wire embedded, array and sparse-hash placements through a real AST node family, with handle-based array/hash and grouped-row access behind explicit opt-in. | M1. Run PTR-POLICY/LIFE/ENGINE plus grouped value/neighbor parity. Both tag and config routes execute the selected backing in real binaries. Maintain independently identified feature-off builds. |
| M3. Artifact and engine expansion | Driver, loader, JIT and backend owners implement cache/manifest admission and plan invalidation. Qualify actual JIT plus supported LLVM and Cranelift AOT lanes and the self-hosting chain. | M2. Pass cache cold/warm, mixed producer/consumer, reload-with-old-reader, incompatible ABI, no-fallback and feature-off startup/size gates. |
| M4. Dynamic Spy and static PGO | Trace and optimizer owners implement typed pointer data sites, bounded capture/drain/replay and joint ranking. Add explain and stale-profile diagnostics. | M2 for capture, M3 for promotion. One workload captures observations, another invocation consumes the same profile, and a plan witness proves the chosen lowering ran. Establish active/inactive costs. |
| M5. New owners and snapshots | Compiler, GUI, web and service owners adopt one field group or container at a time. Run independent consumer oracles and keep prior snapshots leased. | M2–M4 as applicable. Prove recovery, teardown, deterministic visible results and targeted product latency/RSS budgets. Fixed firmware can qualify independently with static choices. |
| M6. Exclusive live conversion | Runtime owner adds the transactional array/hash/eligible embedded conversion, cost controller, pin admission and bounded retirement. | M1, M4 and one qualified M5 consumer. Survive repeated growth, oscillating workloads, OOM, failed validation, cancellation and retry. Release opt-in per owner. |
| M7. Shared safe-point publication | Runtime, loader and consumer owners coordinate writers, generations, reader leases and drain. Extend only the consumer/target rows that need this capability. | M6. Demonstrate concurrent linearization, reader retention bound, callback and JIT-frame safety, latency budget and safe recovery after a post-publication write. Ship static/next-snapshot paths independently. |

**Qualification ledger.** Each row carries milestone, requirement/SSpec ID, consumer, owner, backend, host/target, source and executable digest, expected and exercised plan, selected providers, evidence links, counts, performance budget and verdict. Use distinct statuses for proposed, authored-unrun, observed failure, executed pass, unavailable and excluded-by-contract. Publish baseline and candidate receipts together. Missing ELF/PE/Mach-O, a fallback interpreter, an empty assertion set or an absent target board cannot count as that lane's pass.

**Rollback and compatibility.** Before a default flip, retain a last-qualified static plan and its artifacts. A failed canary selects that plan for future builds/instances through ordinary policy; rebuild consumers that embed changed offsets. Quiesce active owners before retiring an incompatible module. A saved logical snapshot plus a supported loader can reconstruct a fresh owner. A live system with newly committed writes follows the transactional recovery rule in §5. Once a previous generation drains, retire it and its Spy maps through the matching loader/trace owners.

**Release decision.** Enable a new default only for a named site, workload and target that pass both the behavioral suite and its declared cost gates. Keep a correct but unprofitable representation available only where a user pin is admitted or its distinct identity guarantee is required. A new consumer starts with the M0–M2 gates, then adopts later capabilities as needed.
