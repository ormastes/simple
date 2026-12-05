# Simple Node Attributes: Unified Architecture, Detailed Design, and Implementation Plan

**Consolidated edition:** 2026-11-29

**Scope:** AST/HIR/MIR and parser-based tools; managed node attributes; live read-only, revision and frozen views; asynchronous initialization; embedded/array/hash storage; profile-guided containers; MDSOC; compiler/interpreter/LSP/cache/BuildRunner integration.

**Status:** Final proposed design and phased implementation contract. This remake consolidates the earlier reports and discussion. It is **not a fresh audit of current main or release/1.0.0**, and does not claim new source implementation, passing compiler tests, benchmark results, repository commits or pushes.

**Historical source baseline:** `ormastes/simple` at `fd266fb3f0023da383b7decea0edec420058ed9a`, inspected in the earlier 2026-11-13 session. Earlier November 6 evidence is retained only as historical context. Revalidate integration points before implementation.

**Single-document rule:** All normative decisions, architecture, design, requirements, phases, performance rules, tests and documentation-update work are included here. Older reports are provenance, not required reading. Examples marked proposed are API/SDN design sketches, not claims of currently accepted Simple syntax.

## Contents

1. [Executive decisions and scope](#1-executive-decisions-and-scope)
2. [Existing infrastructure and non-duplication](#2-existing-infrastructure-and-non-duplication)
3. [Solutions considered](#3-solutions-considered)
4. [Immutable handle and readiness semantics](#4-immutable-handle-and-readiness-semantics)
5. [Whole-node construction and async initialization](#5-whole-node-construction-and-async-initialization)
6. [One logical attribute schema](#6-one-logical-attribute-schema)
7. [Generated places, getters, setters and effects](#7-generated-places-getters-setters-and-effects)
8. [AST, HIR, MIR and backend responsibilities](#8-ast-hir-mir-and-backend-responsibilities)
9. [MDSOC architecture and authority](#9-mdsoc-architecture-and-authority)
10. [Storage, identities and topology](#10-storage-identities-and-topology)
11. [Static and runtime profile-guided policy](#11-static-and-runtime-profile-guided-policy)
12. [Safe runtime representation migration](#12-safe-runtime-representation-migration)
13. [AOP, XRay and shared profiling](#13-aop-xray-and-shared-profiling)
14. [Revisions, editing, cache and serialization](#14-revisions-editing-cache-and-serialization)
15. [Compiler adoption, bootstrap and BuildRunner](#15-compiler-adoption-bootstrap-and-buildrunner)
16. [Shared diagnostics, LSP and user guide](#16-shared-diagnostics-lsp-and-user-guide)
17. [Performance and complexity budget](#17-performance-and-complexity-budget)
18. [Implementation phases and dependencies](#18-implementation-phases-and-dependencies)
19. [Requirements and acceptance tests](#19-requirements-and-acceptance-tests)
20. [Existing documentation update plan](#20-existing-documentation-update-plan)
21. [Risks and release decisions](#21-risks-and-release-decisions)
22. [Definition of done](#22-definition-of-done)
23. [Research and provenance](#23-research-and-provenance)

## 1. Executive decisions and scope

The recommended solution is **one exact typed attribute schema, three distinct read capabilities, independent physical-policy axes, and owner-controlled publication**.

1. A node/class is **not globally immutable** merely because it supports `Immutable<T>`. Normal authorized mutable handles can change it. `Immutable<T>` forbids mutation through that handle and aliases derived from it, but can observe subsequent synchronized writes through independent mutable authority.
2. Keep explicit meanings: `Immutable<T>` = live read-only; `RevisionImmutable<T>` = pinned consistent semantic revision; `FrozenImmutable<T>` = permanently immutable semantic content. Do **not** default `Immutable<T>` to revision pinning. Compiler APIs needing stable data can define aliases such as `AstSnapshot = RevisionImmutable<Ast>`.
3. Use one canonical proposed annotation, `@support_async_immutable`. It permits explicit asynchronous initialization; it does **not** supply a value, register a producer, make a field optional, or freeze the class.
4. A required public attribute missing both a synchronous value/default and a valid registered async producer is a **compile error** when statically knowable. Check effective exports, not only a textual public modifier. Dynamic decoding/FFI must additionally validate at runtime.
5. `NotInit<Node>` remains a whole-node must-finish-or-discard obligation. An async-readable immutable projection is narrowly permitted only after valid producer registration; it is never an unrestricted ready-node handle.
6. Resolve field type, identity, visibility, initialization, read effects and mutation authority in **HIR and semantic checking**. Keep canonical MIR target-neutral. Select and specialize physical access using existing layout/collection owners later; do not invent a new AST/HIR/MIR hierarchy for each backing.
7. The supported primary backings are embedded fields/AoS, dense indexed arrays/SoA, and sparse pooled maps. Same field semantics apply to all. Avoid a heap dictionary, future, lock or virtual getter for every node.
8. Reuse `StorageLayoutPlanV1`, `CollectionPlan`, adaptive maps/sets, `.sprof`, the trace/XRay facade, existing async single-flight resources, and the shared Error/LSP infrastructure. Compose their policies; do not create a second planner, scheduler, type registry, profiler or diagnostic engine.
9. Static build/next-instance/next-revision selection is the default for compiler hot paths and immutable artifacts. Runtime switching is opt-in at an eligible container/arena boundary, with explicit migration safety, memory and benefit evidence.
10. MDSOC features consume typed ports/views; entities own private storage and mutation; transforms validate cross-dimension access and commits. No feature reaches private AST arrays or changes scheduler success through a generated setter.
11. Preserve ordinary mutable parser/tool builders. Editing a pinned compiler/document snapshot creates a new revision via a validated delta/MutationPlan. Old revisions remain stable until their leases end.
12. Keep safety independent of profiling, aspects, optimization level and robust-mode settings. Expensive whole-program analysis is optional lint/debug/CI work; mandatory local initialization, lifetime and authority checks remain in normal compilation.

### 1.1 What this design does not require

- No new reserved keyword, implementation inheritance, universal runtime reflection dictionary, mandatory public tag field, GC/RC regime or per-node scheduler.
- No immutable copy of every node on every write; use private ownership and changed-chunk/path sharing where sound.
- No mandatory live relocation of compiler snapshots, arbitrary raw pointers or fixed C/FFI layouts.
- No replacement of the existing compiler driver, MDSOC composition system, file-oriented build units, or backend ABI architecture.
- No claim that all physical layout enum values, XRay providers, generic collection algorithms or target combinations are already implemented or qualified.

## 2. Existing infrastructure and non-duplication

The following inventory is the earlier audit's integration map, not current implementation certification.

| Existing owner or contract | Role to reuse | Remaining integration in this design |
|---|---|---|
| `src/compiler/10.frontend/core/_AstExpr/nodes.spl`, `expr_owner_*` | Existing AST parallel arrays and owner accessors | Typed managed views/builders; keep private arrays private and avoid cross-module copied-array hazards |
| `src/compiler/00.common/attributes.spl`, `_Attributes/decl_attrs.spl`, `_Attributes/layout_attrs.spl` | Declaration/layout attribute handling | Normalize new annotation facts through frontend adapters; new common descriptors must not depend on parser AST |
| `src/compiler/20.hir/`, `30.types/`, `35.semantics/` and frontend HIR bridge | Field resolution, exact types, effects and semantic checks | One managed-place/readiness/read-capability contract |
| `src/compiler/35.semantics/perf/collection_plan.spl` | Logical collection operations and semantic facts | Recognize typed attribute scans/indexes without source-name heuristics |
| `src/compiler/60.mir_opt/mir_opt/collection_plan_selection.spl` | Distinct physical facts and selector | Explicit proof adapter and actual typed MIR lowering; advisory selection alone is not completion |
| `src/lib/common/structural/{identity,tagmap,transfer,storage_layout}` | Qualified identity, metadata, transfer and layout contracts | Compose versioned node/init/revision contracts; preserve frozen V1 encodings |
| `StorageLayoutPlanV1` and `storage_layout/planner.spl` | Record layout vocabulary and selection | Admitted embedded/column projection; no competing enum |
| Existing `AdaptiveMap`, `AdaptiveSet`, text variants | Per-instance linear/hash/ordered algorithms | Shared node-index policy, profile and transition tests; not proof of shared arena migration |
| Existing `.sprof` loader/capture and trace/XRay facade | Profile identity, bounded records, providers | Explicit attribute/tree data sites and shared observation ownership |
| `src/compiler/85.mdsoc/feature/*/app/*_port.spl`, `85.mdsoc/transform/*` | Stage ports and dimension adapters | Immutable stage views, typed deltas, owner/attempt validation |
| Error/LSP, cache/SCV, BuildRunner, async resources | Diagnostics, immutable artifacts, task/single-flight ownership | Shared receipts/readiness, not parallel subsystems |

`NodeSchemaV1`, `NodeConstructionFactsV1`, `NodeHandleV1`, `ManagedPropertyPlaceV1` and `ResolvedNodePolicyV1` appeared in the existing node-attribute **design**. Treat them as reuse targets, not proof of a completed runtime. The earlier audit described incomplete managed-place, field-AOP and logical-to-physical lowering paths. Recheck these facts at the implementation branch before changing source.

### 2.1 Versioned-contract rule

Before editing a descriptor, classify it as internal/proposed or frozen/public/serialized. An unshipped proposed descriptor can be revised before admission. A frozen V1 contract cannot acquire fields, changed enum ordinals or new wire meaning silently—even adding a field changes its ABI/codec. Use a companion extension keyed by its exact identity, or an explicit V2 with conversion and capability negotiation. In particular, leave frozen identity, transfer, TagMap and `StorageLayoutPlanV1` formats unchanged.

## 3. Solutions considered

| Approach | Benefit | Cost or semantic problem | Decision |
|---|---|---|---|
| All fields embedded | Simple fast direct access | Rare fields bloat every node; poor selected-column scans | Support hot/dense fixed fields |
| Hashmap per node | Flexible uniform API | Allocation, lookup, typing and locality cost on all nodes | Reject as default |
| One arena-level typed sparse map | Efficient rare fields and extensions | Extra lookup for sparse access | Support where eligible |
| Persistent data structure everywhere | Easy snapshots | Unnecessary mutation/allocation/compile cost | Use only for shared revisions or selected containers |
| `Immutable<T>` always pins a revision | Convenient stable read | Violates live-view request and imposes revision cost | Reject; use explicit revision type |
| Class-wide global freeze annotation | Simple immutable class model | Prevents authorized parser/tool mutation | Reject for this feature |
| Future wrapper on every field | Uniform await API | Memory, code size and scheduler overhead | Reject; pending-only sidecars/group state |
| Implicitly async every omitted field | Less constructor code | Unregistered producer can leave missing values forever | Reject; explicit registration and errors |
| One typed schema + compiled physical projections | Shared semantics with fast dense and sparse choices | Needs precise HIR/MIR and ownership integration | Adopt |
| Runtime adaptation everywhere | Responds to workload change | Dispatch, migration, reader retention and unpredictability | Opt-in; static/next-revision default |

## 4. Immutable handle and readiness semantics

### 4.1 Handle capability matrix

| Handle | Write through it | Observe later external writes | Stable semantic content | Pending required fields |
|---|---|---|---|---|
| Authorized mutable `T` | Yes | Yes | No | Only via `NotInit<T>`/builder protocol |
| `Immutable<T>` | No, including derived aliases | Yes, under valid synchronization/lifetime | No | Allowed only for restricted async-readable view |
| `RevisionImmutable<T>` | No | No | Yes, one pinned revision | Complete required semantic closure before publication |
| `FrozenImmutable<T>` | No | No | Yes, permanent | None in frozen semantic payload |

Read-only is not pure, thread-safe, snapshot-stable or globally frozen. A readonly method may still perform unrelated allowed I/O; its declared effects govern that behavior. It cannot mutate the receiver's protected semantic state or leak an authorized writable alias through a getter, child, iterator or collection view. Internal nonsemantic caches must have a separate explicit capability; they cannot alter semantic results, equality or hashes.

For a live immutable read, copy a value under the owner's admitted access protocol or return a properly scoped read guard/lease. Do not return an unprotected pointer into a slot that another alias can overwrite. Initialization's release/acquire gate publishes the **first** value; later mutable-alias writes still require normal synchronization. Synchronization may be statically unnecessary under single-owner use, but is not waived by the wrapper.

### 4.2 Readiness is an independent checked effect

`Immutable<T>` says who may write, not which fields are ready. To avoid an unsound ready/pending ambiguity at function boundaries:

1. The schema records each field's initialization eligibility: synchronous-only or may-defer. Computed/forwarded properties derive readiness from declared dependencies.
2. HIR records `AlwaysReady`, `MayAwait` or unresolved construction for the access. A public function's signature/effect summary retains required-ready field sets and possible await/error effects.
3. A callee receiving an unconstrained `Immutable<T>` of an async-capable schema must await a possibly pending field or obtain a valid readiness guard. It cannot inherit the caller's local proof by assumption.
4. A constructor/await/barrier can establish an `AlwaysReady` refinement; synchronous methods requiring that refinement have a checked precondition. Generic instantiation, traits, module interfaces, virtual calls and interpreter entry points must preserve it.
5. Lower away readiness checks only with valid proof. Otherwise use explicit asynchronous access returning a typed value/error, never a hidden blocking synchronous getter or panic.

This needs no mandatory new source keyword or public generic parameter. It does need real interface/effect metadata; a private runtime flag or purely local constructor analysis is insufficient. Choose a library readiness-guard API and existing contract syntax during implementation, then test that imported code cannot erase the obligation.

### 4.3 Revision and freeze must close over reachable semantics

Pinning a root alone does not freeze its children. A revision's semantic closure includes child edges, nested arrays/maps and external references that influence its values. Pin, share immutable versions, copy or reject each mutable dependency. All writes to shared chunks pass through owner-mediated COW; if arbitrary existing aliases can bypass COW, detach a copy or refuse the snapshot.

Create a revision only after its required semantic payload is complete. Waiting for required async fields and then taking a snapshot is allowed; publishing a pinned revision whose hash-relevant values change later is not. Nonsemantic lazy caches are external version-keyed state and cannot be used to hide incomplete semantics.

`FrozenImmutable<T>` consumes unique ownership and freezes in place where sound, or creates a detached immutable representation. It cannot be obtained by casting a live pointer. Re-layout creates a new frozen artifact; owner-private decoded indexes can be rebuilt only as separate nonsemantic sidecars.

### 4.4 Example of intended behavior

```simple
# Proposed API; confirm exact parser and ownership spelling during implementation.
var node = owner.create_ready(value: 10)
val live: Immutable<Node> = owner.immutable(node)
val old: RevisionImmutable<Node> = owner.snapshot(node)
val frozen: FrozenImmutable<Node> = owner.frozen_copy(node)

owner.set_value(node, 20)
# live reads 20; old and frozen continue to read 10.
# live.value = 30 is rejected.
```

## 5. Whole-node construction and async initialization

### 5.1 Retain the whole-node obligation

`NotInit<T>` is a must-resolve construction handle, not `Option<T>`, raw uninitialized memory, or a wrapper placed on every field. Its owner must finish or explicitly discard. States are reserved/pending → ready → retired; a pending reservation may instead be discarded. A retired incarnation never becomes ready again.

- Only stored initializer-writable attributes need assigned/claimed state. A computed getter needs ready declared dependencies; a forwarded property needs an admitted target. Neither gets a fabricated storage bit.
- Defaults apply only to still-unset slots, in deterministic dependency order, and commit at most once even after a failed finish/retry.
- Reject duplicate initializer writes/claims rather than silently overwriting an owned value. A future replacement API must explicitly release the old value once and define failure semantics.
- `try_finish` succeeds by consuming the obligation and returning a ready handle. Failure returns the still-owned builder plus diagnostic/error. A separately named consuming-failure operation may discard/rollback, but a plain error-propagation path must not abandon the obligation.
- Required private fields must also be initialized before a normal ready handle is published. Private incompleteness is legal only inside a pending builder or an explicitly separate lazy/computed contract.

### 5.2 Strict required-public-attribute rule

At every constructor/factory/clone/escape boundary, each required effectively public attribute must be:

1. definitely assigned a type-correct synchronous value; or
2. supplied by an explicit valid default; or
3. registered with exactly one typed async initializer under the class capability, before exposing a restricted async view.

Otherwise compilation fails when the omission is statically knowable. An annotation by itself is not registration. A value assigned in only one branch is not definitely initialized. Effective visibility includes folder privacy, feature public, layer exports through `__init__.spl`, transform views, generated getters, trait/composed/forwarded properties and generic instantiations. Public computed getters cannot expose unregistered private dependencies.

Do not fix an uninitialized required field by inserting zero, an invalid ID, `nil`, `None`, raw `Option<T>` or an unchecked cast. An explicitly optional field initialized to a valid absent value is different from an uninitialized required field. Simple's public-Option/robustness policy remains independent.

The compiler cannot know arbitrary external bytes or dynamic schema facts. Decode, FFI and runtime-selected factories must validate them at the owner boundary and return typed errors; they may not bypass requiredness merely because compile-time proof was unavailable.

### 5.3 Async registration and completion

Canonical proposed spelling: `@support_async_immutable`. Prefer existing annotation and async/future syntax; use typed library `bind_async`/producer operations if necessary, not a new keyword family.

| State | Legal action | Next state / condition |
|---|---|---|
| Unregistered | Synchronous init or one producer claim | Ready or ProducerClaimed |
| ProducerClaimed | The unique valid permit publishes a value | Ready, release/acquire publication |
| ProducerClaimed | Producer fails or is cancelled | Failed/Cancelled; wake all waiters with typed error |
| Ready | Ordinary authorized update | Ready, through mutable owner/synchronization and revision rules |
| Any active state | Region abort/discard | Retired/cancelled; cleanup once and reject stale completions |

Permit identity includes owner/region/node incarnation, `AttrId`, producer attempt and lifecycle epoch. Completion checks identity and writes only if still authoritative. Retrying allocates a fresh attempt/cell; it does not reset a publicly observed ready cell. Failed initialization and optional absence remain different outcomes.

Use existing fibers/single-flight/resource owner to park waiters; do not busy-wait or consume an OS thread per field. Statically declared dependency cycles are rejected. Runtime-discovered cycles use the shared dependency diagnostics and cancellation/deadline policy. Cycle detection does not prove arbitrary producers terminate; a nonreturning external task requires an explicit cancellation/timeout policy, not a false liveness guarantee.

### 5.4 Restricted async immutable publication

An owner may lend `Immutable<T>` with `MayAwait` field effects only after required omitted fields/dependencies are validly producer-bound. This projection is not a `Ready<T>` conversion, cannot mutate the builder, and cannot dereference pending child IDs as ready nodes. It leases the **owner allocation**, not the builder's stack address; moving/finishing the builder must not invalidate readers. Owner cancellation either safely retains storage until readers finish or makes subsequent access fail through the admitted handle protocol.

```text
reserve<T>(owner) -> Result<NotInit<T>, AllocationError>
init(builder, typed_field, value) -> Result<Unit, InitError>
bind_async(builder, typed_field, producer) -> Result<Unit, InitError>
async_immutable_view(builder) -> checked Immutable<T> with readiness effects
try_finish_async(builder) -> Future<FinishResult<T>>
FinishResult<T> = Ready(T) | Incomplete(NotInit<T>, InitError)
discard(builder, reason) -> consumes the remaining obligation
```

This is a contract sketch, not new enum/grammar syntax. Callers must handle the retaining failure result explicitly. A shorthand `await builder.finish()?` is invalid unless the established API guarantees ownership-preserving propagation or cleanup.

### 5.5 Sidecar placement, SCCs and migration

Store pending state only for active pending slots, in an owner/arena sidecar keyed by stable logical identity. Use a bitmap/group waiter when useful; retain terminal error information as long as its views need it. No future, semaphore or lock is added to every ready node. Completion permits resolve the current owner location, never a captured relocatable backing address.

For the initial live-migration implementation, **reject migration while affected initializer cells are pending**. A later qualified protocol may migrate values while keeping producer/waiter state in the stable sidecar; never copy wait queues or completion permits as ordinary fields.

SCC/group construction can use pending internal IDs, but all members become normal ready nodes atomically only after requiredness, ownership and topology validation. A restricted async view cannot smuggle a pending reference into a ready graph. An AST ready for parsing need not contain future type inference: later-phase semantic results should usually be typed HIR/analysis sidecars rather than fake uninitialized AST core fields.

## 6. One logical attribute schema

### 6.1 Semantic descriptor

| Descriptor fact | Required meaning |
|---|---|
| Exact schema owner + canonical `AttrId`/name | Stable logical property inside a qualified tree schema |
| Exact nominal type and qualifiers | Includes generic arguments, units/newtypes and access qualifiers; machine representation is not type equality |
| Applicable typed views | Which node kinds/phases expose the field |
| Required/default/optional and async eligibility | Initialization contract, not physical occupancy |
| Stored/computed/forwarded implementation | Generated operation and dependency/effect contract |
| Effective visibility and mutation authority | Folder/feature/layer/owner rights |
| Copy/move/borrow/atomic/await effects | Legal operations and lifetime constraints |
| Source/SDN/generated origin | Diagnostics, navigation, traceability and invalidation |

Within one tree schema, the same canonical attribute name has one exact resolved type. Equivalent SPL/SDN declarations merge and retain both origins. Conflicting types, requiredness, defaults, effects or authority are errors, not last-writer-wins. Distinct `NodeId`, `RegionId` and `TypeId` are not interchangeable because all have the same bit width. Use typed `AttrKey<Schema,T>` for generic access, not `Any`.

### 6.2 Contract composition

| Contract family | Purpose | Extension rule |
|---|---|---|
| `NodeSchemaV1`, `NodeAttributeDeclV1` | Logical schema and declaration provenance | Revise only if still proposed/unfrozen; otherwise companion metadata or explicit V2 |
| `NodeConstructionFactsV1` | Assigned/claimed/default/dependency facts | Facts are not authority to mint ready handles |
| `NodeHandleV1` | Context, store/region/node incarnation, typed view | Owner minted; compact local encoding may use enclosing lease |
| `ManagedPropertyPlaceV1` | Typed access, evaluated operands, effects and source origin | Logical field, not final byte offset |
| `NodeReadCapabilityV1` (proposed companion) | Live/pinned/frozen and readiness/interface proof | No mandatory per-node runtime object |
| `NodeAsyncInitContractV1` (proposed companion) | Eligible deferred fields, producer/error/readiness metadata | Keep runtime waiter/permit storage outside serialized schema |
| `NodeRevisionReceiptV1` (proposed companion) | Parent revision, root, delta, attempt, invalidation and lease | Separate semantic content from physical epoch |
| `ResolvedNodePolicyV1` | References existing layout/collection/trace policy | Composition only; no duplicate optimizer authority |

### 6.3 Resolver algorithm

1. Driver loads authorized source/SDN declarations and introduction manifests once through existing config owners.
2. Frontend/type resolution binds exact types and effective exports; reject unresolved or unauthorized fields.
3. Deterministically group by schema owner + canonical name; reconcile semantic equality and report conflicting origins.
4. Validate typed-view applicability, defaults, computed/forwarded dependencies, owner authority and permitted topology/SCC groups.
5. Assign checked schema-local compact IDs; compute canonical semantic digest and retain exact provenance/collision checks.
6. Intersect physical constraints separately, rank only admitted candidates, and freeze context before worker dispatch.

Target cold complexity is `O(d log d + e)` comparison/dependency work after type resolution, for `d` declarations and `e` dependency/applicability edges. Hot access uses bound IDs and projections; it never repeats schema scans, text-key matching, SDN parsing or full-node initialization scans.

## 7. Generated places, getters, setters and effects

An attribute access must remain an **addressable logical place** where required, not generic get-copy-set sugar. Preserve the authoritative Simple execution order and evaluate receiver, indices and RHS exactly once. The earlier Pure-Simple audit observed RHS-first assignment in an active helper; resolve language/engine parity before changing it.

| Operation | Required generated semantics |
|---|---|
| `node.field` | One typed logical read; preserve copy/borrow/move restrictions and readiness |
| `node.field = rhs` | Check mutable authority and valid place, evaluate once, commit once, then successful-set observation |
| Compound update | One receiver/place; one read + write, or explicit atomic RMW with distinct ordering/event contract |
| `node.settings.mode = m` | Update the nested writable place, not a discarded getter temporary |
| `node.children[i] = child` | Preserve index bounds, edge order, topology and ownership |
| Borrow/reference to field | Issue a lease/pin/guard or reject; no projection surviving an incompatible move, await or migration |
| Move-only field | No implicit cloning or moving out through a readonly view; exact cleanup ownership |
| Computed/forwarded field | Declared dependencies/effects/errors and optional setter only; no invented storage/setter |
| Volatile/MMIO/atomic field | Preserve exact accesses and ordering; profile cannot convert it casually |

Generate initializers separately from later setters. No initialization reads an old uninitialized value. A readonly stored property has no public setter. A getter-only computed property receives only its getter; forwarding generates a setter only when explicitly authorized. Ordinary classes outside managed-node opt-in retain existing value/copy/layout semantics.

Mark generated accessors as semantic artifacts carrying `(schema, AttrId, logical site, origin)`. Cleanup tools must not remove them as dummy wrappers. Known accessors inline/devirtualize; actual virtual dispatch is retained only when semantically needed. A schema-backed virtual property does not force a vtable call on every embedded field.

## 8. AST, HIR, MIR and backend responsibilities

**Yes: HIR is the correct semantic boundary.** Keep syntax parsing simple, then attach exact typed managed-field facts to existing field/place IR. Use a temporary logical `AttrProject`/access marker only if existing projections cannot preserve a late physical choice; eliminate it into admitted operations before backend emission.

| Layer | Responsibility | Forbidden shortcut |
|---|---|---|
| `00.common` / structural common | Pointer-free descriptors, typed IDs, diagnostic and policy facts | Import parser AST, app profile I/O or backend runtime objects into common contracts |
| `10.frontend` / AST owner | Parse annotation/types/field syntax, preserve spans, normalize declarations and builders | Physical layout choice, dynamic field map on every AST node |
| `20.hir`, `30.types`, `35.semantics` | Resolve exact field, effective visibility, init/readiness/effects/authority; logical collection recognition | Treat source spellings, profile hints or byte widths as proof |
| `40.mono` | Instantiate exact schema/generic effects, reuse canonical descriptors and summaries | Re-resolve whole schema for every field occurrence |
| `50.mir`, `55.borrow` | Logical projection, await, lease, move, freeze/commit operations; suspension-safe lifetime validation | Unchecked raw projections across await or migration |
| `60.mir_opt` | Eligibility → cost → physical selection → specialization; known-ready elimination | One boolean that conflates logical and physical `CollectionPlanFacts` |
| `70.backend` and interpreter owners | Emit/execute admitted direct/column/sparse/accessor operations with parity | Silent layout/provider fallback presented as requested support |
| `80.driver`, `99.loader` | Immutable per-compilation schema/policy/profile inputs and correct cache identities | Ambient global catalog causing two builds to share conflicting policy |
| `85.mdsoc`, `90.tools`, app LSP/MCP | Port/transform wiring, source navigation, edit proposals, explain and diagnostics | Mutation of entity-private arrays or pinned snapshots |

```mermaid
flowchart TD
    A["SPL / SDN / effective exports"] --> B["Canonical typed schema"]
    B --> C["HIR managed place and readiness effects"]
    C --> D["MIR access, await, ownership and revision"]
    D --> E["Eligible layout and collection candidates"]
    P["Admitted profile and target policy"] --> E
    E --> F["Specialized backend / interpreter access"]
    F --> G["Owner commits ready node or new revision"]
```

### 8.1 Default-cost checks

Use bounded bitset dataflow for definite assignment/producer registration; track Ready, valid registration, publication coverage and possible-await effects separately. Analyze only relevant opted-in builders/fields, cache per-function effect summaries, and reuse existing control flow and dependency worklists. Do not enumerate paths exponentially or require a whole-program SMT proof in normal compilation.

Track a separate **Covered** fact: on each incoming path, a field is covered by a ready value **or** a valid registered producer. Intersect Covered across predecessors. If one branch initializes synchronously and another registers the async producer, the join is covered but `MayAwait`; it must be accepted for restricted async-view publication. A normal ready-node publication still requires Ready on every path. Merge the selected initializer/permit ownership through existing CFG/ownership machinery; do not fabricate two claims. Registration failures do not establish Covered.

When static facts are insufficient, preserve a typed obligation or emit an actionable error. A sanctioned dynamic constructor retains runtime validation; unknown does not mean safe. Deep global alias/cycle proofs, costly alternate-layout exploration and formal proof are separate lint/debug/CI modes. Safety checks themselves cannot be disabled by release or observation settings.

### 8.2 Logical-to-physical adapter

The historical logical and physical planners both use a name like `CollectionPlanFacts` but represent different knowledge. Explicitly qualify imports and initialize physical facts as unproven. Populate equality/hash/order, effects, aliases, escapes, epoch stability, hard bounds, implementation readiness and target admission only from their owning analyses. An observed maximum/p95 is not a hard cardinality bound.

Bind every selected physical decision to the typed site, instantiated types, body/callee summary versions, semantic revision, target/backend, policy, implementation registry and consumed-profile digest. If any required evidence is missing/stale, retain the preserved Original operation with identical evaluation order/callback count. Actual MIR lowering plus native/interpreter execution is required; a constructor rewrite or advisory planner is not completion.

## 9. MDSOC architecture and authority

### 9.1 One owner, several typed views

| Dimension / concern | Ownership and API | Boundary rule |
|---|---|---|
| Entity | AST/HIR/MIR schema, private storage, init permits, revision root, leases | Only owner-authorized operations mutate or publish |
| Feature | Parse/typecheck/optimize/codegen/LSP behavior using typed stage ports | Receive immutable stable input where required; return result or proposed delta |
| Transform | Feature/entity mapping, type/view/region/revision conversion and commit validation | Explicit bridge; no direct feature→entity private import |
| UI / Business / Entity layers | UI explains, Business admits transaction/policy, Entity owns state | UI/MCP/LSP cannot write backing arrays or scheduler state directly |
| `__init__.spl` and reexports | Effective folder/feature/layer API and schema visibility | Child scope cannot expand parent authority; exported getter counts as public contract |
| Profile/layout provider | Qualified strategy behind entity interface | Representation is a policy, not a new MDSOC source dimension |

Do not turn `85.mdsoc` into a second allocator, schema registry or compiler driver. Common descriptors live in structural common/`00.common`; the real AST/HIR/MIR owners stay in their numbered layers. Stage ports under `85.mdsoc/feature/*/app/` and transform adapters expose only needed facts. A public ID tuple is not a capability to mutate or mint ready handles.

```mermaid
flowchart TD
    F["Feature stage: pinned input view"] --> T["Transform: exact view and authority checks"]
    T --> E["Entity owner: private node arena"]
    F --> M["Typed result or MutationPlan"]
    M --> C["Owner commit: attempt, revision, invariants"]
    C --> E
    E --> R["New published revision"]
```

### 9.2 Port and commit contract

A proposed stage input envelope references immutable source/schema/policy identities, input revision, scoped region lease and allowed operations. It does not export native pointers, vtables or writable arrays. A stage output is an immutable result or typed delta containing base revision, changed logical attributes/topology, provenance, dependency invalidations and producer attempt.

The owner validates current base/attempt, exact schema, permissions, typed values, topology and relevant effects before atomic commit. Conflicts return typed diagnostics and leave the previous revision authoritative. Parent workers retain admission authority; parallel children cannot mark tasks successful or mutate shared stage data directly.

Reuse MDSOC+ `QueryIR`, `TagMap`, `MappingGraph`, `MutationIR` and invalidation/placement concepts where implemented. A structural optimizer, parser tool or GPU kernel reads a stable snapshot and produces a validated mutation proposal. GPU residency is not permission to bypass owner commit; tags are metadata, not an untyped replacement for exact attribute types. Keep row/column/index/target combinations in policy providers, not a directory cross-product.

### 9.3 DI, AOP and module lifetime

DI supplies an owner interface scoped to one compilation/run, not a writable global store. Immutable descriptors may be shared by exact digest; mutable arenas, attempts and runtime profiles remain context-bound. Static semantic aspects contribute to effect and cache identity. Dynamic observers cannot acquire mutation authority.

A dynamically loaded backend/tool module may consume versioned descriptors only through its admitted ABI/capability interface. Outstanding calls/leases prevent unloading a provider that owns active code or projections. Attribute support neither mandates backend dynamic loading nor makes module unload safe automatically; reuse the existing loader policy and report unsupported combinations.

## 10. Storage, identities and topology

### 10.1 Physical choices remain independent

| Axis | Choices | Existing owner / constraint |
|---|---|---|
| Record layout | AoS, SoA, admitted AoSoA/Grouped/Tiled/Packed/FactoredIndex/ExternalFixed | `StorageLayoutPlanV1`; enum presence is not backend qualification |
| Lookup/index | Dense direct index, tiny linear/sorted vector, hash, ordered tree | Existing collection plan/adaptive registry |
| Occupancy | Dense, bitmap+column, sparse | Requiredness remains semantic, not inferred from occupancy |
| Topology encoding | Ordered child slices, mutable adjacency, admitted graph representation | Tree/DAG/graph contract preserves child order and duplicates |
| Application mode | Next build/instance/snapshot, exclusive live, shared safe point | Owner/lease/target/ABI/memory admission |

### 10.2 Primary attribute backends

| Backend | Encoding | Suitable workload | Key rule |
|---|---|---|---|
| Embedded | Fixed fields in a typed AoS record/arena chunk | Small hot mandatory fields, whole-node operations | Optimized direct offset; no generic hash/virtual dispatch |
| Indexed/column | Qualified NodeId → dense ordinal → typed column | Large same-field scans, dense analysis arrays | O(1) qualified dense projection; hoist/lease resolution per traversal when proven |
| Bitmap+column | Indexed storage with explicit presence/init bits | Moderate occupancy with cheap indexing | Missing differs from a legitimate zero/optional payload |
| Shared sparse map | Per-arena/per-attribute map keyed by qualified node identity | Rare diagnostics/extensions/analysis | No heap map per node; compile-time numeric `AttrId` |
| Tiny flat/sorted sparse group | Small contiguous entries per arena/group | Small populations where hashing loses | Measure threshold; preserve exact field type and lookup semantics |

Use mixed storage when profitable: AoS node headers, SoA pass columns and sparse diagnostic sidecars can implement the same schema. A required applicable field can be physically sparse only if readiness still proves its value/default. An absent map entry is not an entry holding a valid optional-absent value. Public fixed ABI/address-observed records may force AoS/ExternalFixed and prohibit conversion.

### 10.3 Qualified identity

Separate namespace/schema, `RegionId` and its generation, store `ObjId`/incarnation, `NodeId`/generation, semantic revision, representation epoch, build attempt and profile session. None is a raw pointer, hash bucket, universal content hash or substitute for mutation authority.

Compact local edges can omit context carried by an enclosing checked view; do not put a full global tuple on every child. Deletion/reuse changes incarnation, physical reorganization does not. Generation exhaustion retires the slot/region or uses a verified wider scheme; never wrap into a valid stale handle. A hash collision requires exact identity checking, not blind equality of short digests.

No mandatory public tag/kind field or implementation inheritance is introduced. Homogeneous typed pools and checked heterogeneous descriptors provide type identity. Preserve existing internal AST tags and codecs until all consumers have a qualified replacement. Use composition, traits, forwarding and typed views for common attributes.

### 10.4 Topology and transfer

Tree, DAG and general graph are explicit contracts. Packing cannot sort semantically ordered children or remove duplicate edges. Removal checks incoming edges/owner rules and retires handles. SCC construction publishes normal ready members together. BuildRunner dependencies remain a cycle-checked DAG.

Reuse pointer-free transfer envelopes. IDs supply context, not authorization: the receiving owner validates schema, payload, task attempt and lifecycle and issues fresh local capabilities. A serialized generation/token must never resurrect live mutation authority.

## 11. Static and runtime profile-guided policy

### 11.1 One composed data-policy envelope

Use the existing source attributes, SDN/config owner, layout plan, collection planner and trace/profile pipeline. The envelope references their exact digests; it is not a new monolithic `ContainerPolicy` enum or independent optimizer.

| Policy input | Resolution |
|---|---|
| Semantic schema declarations | Exact agreement or diagnostic; source/config cannot silently override types/init/effects |
| Safety, ABI, ownership, progress, address stability | Hard intersection; profile cannot weaken them |
| Source physical pin | Binding unless explicitly externally overridable |
| Build/runtime physical pin | Valid only within owner-permitted choices; conflict with another hard pin is an error |
| Performance hints | Deterministic permitted specificity: exact site → type → module/directory → project |
| Admitted profile | Ranks remaining eligible `auto` candidates only |
| Missing/insufficient evidence | Versioned deterministic default or Original |

Equal-specificity conflicts diagnose, not file-order wins. Freeze resolved config before worker dispatch. Runtime config cannot change a field's semantic type, erase initialization checks, manufacture missing instrumentation or change a frozen artifact's ABI.

### 11.2 Application modes

| Mode | Effect | Recommended use |
|---|---|---|
| Report only | Explain without mutation | Initial rollout and uncertain workloads |
| Next build | Specialize a newly compiled artifact | Compiler hot paths; static PGO |
| Next instance | Future containers/regions use chosen policy | General adaptive collections |
| New snapshot/revision | Build new immutable representation | AST/HIR/MIR, caches, LSP snapshots |
| Exclusive live | Convert one exclusively owned eligible container | Existing adaptive container transitions |
| Shared safe point | Atomic root replacement with proved readers/writers | Later opt-in mutable arena capability |

`next_build` cannot improve the currently running compiler by configuration alone: build the newly specialized compiler, then benchmark that binary. A semantic-preserving representation change does not justify reusing an incompatible native layout/OBJ cache.

### 11.3 Static selection and compiler cost

Resolve once per exact schema/module/profile/target context. Prove semantic eligibility first, enumerate actually implemented producer/backend combinations, then rank cost. Generate inlined direct/column/sparse operations from the selected plan. Never parse SDN, load `.sprof`, scan profiles, match strings, allocate waiters or lock the planner on a field access.

Default heuristics are hypotheses, not language rules: hot required compact fields may be embedded; dense selected-field scans may favor columns; rare fields may favor sparse tables. A profile cannot prove a field unused, a key type safe or a collection never mutated. Keep physical layout/index choice distinct from semantic HIR identity where truly unobservable.

### 11.4 Runtime adaptation and cost model

Maintain bounded sampled/aggregated metrics per container/arena/worker, not per-node heap counters or one global hot lock. Separate size/density, point/scan mix, read/write/churn, co-access, probes/collisions, allocation, conversions and old-reader retention. Histograms/sketches and coverage identify what was actually measured.

Accept a candidate only when expected remaining work saved exceeds conversion + extra maintenance/dispatch + uncertainty, in compatible units, **and** the separate peak-memory/progress constraints pass. A linear-storage profile does not directly measure hypothetical hash collisions; use an explicit model or costed offline/shadow trial.

Require a minimum observation window, hysteresis, cooldown, maximum switch count/concurrency, memory cap and cancellation policy. Values are workload/config-derived, not universal thresholds. For dynamic arenas, root/epoch/lease lookup remains necessary; it can be amortized over a scoped traversal or batch, not magically eliminated for all future concurrent accesses.

### 11.5 Proposed SDN shape

```sdn
# Design sketch: validate keys and exact SDN grammar before implementation.
data_policy:
    schema: "simple.data-policy/v1"
    node_attributes: "enabled"
    rules:
        compiler_nodes:
            selector: "compiler.ast.*"
            layout: "auto"
            lookup: "auto"
            occupancy: "per_attribute"
            application: "next_build"
            profile_group: "compiler_data"
        workspace_sparse_attributes:
            selector: "tooling.workspace.*"
            occupancy: "sparse"
            lookup: "auto"
            application: "exclusive_live"
            migration_policy: "workspace_bounded"
    profiles:
        compiler_data:
            artifact: "build/node_attrs.sprof"
            sampling: "bounded"
            raw_values: false
            on_loss: "mark_incomplete"
```

Existing `@collection_algorithm("auto" / "linear" / "hash" / "ordered")` applies to its admitted adaptive families; the slash notation here lists choices, not literal annotation syntax. New node/layout annotations and SDN declarations need parser/type/authority tests. An annotation being accepted does not establish implemented semantics. SDN introductions require explicit owner authorization and a generated-surface manifest.

## 12. Safe runtime representation migration

General node/arena migration is a separately qualified capability, not something proved by an existing adaptive map promotion.

| Stage | Required guarantee |
|---|---|
| Admit | Exact schema/semantic revision/current epoch, supported recipe/target, valid ownership and complete relevant initialization |
| Quiesce or snapshot | Exclude incompatible writes/projections, or use a separately proved concurrent replay protocol |
| Reserve | Budget old + new payload, indexes, temporary buffers, pending work and retained reader roots together |
| Build | Construct new representation without corrupting the authoritative old root |
| Validate | Same logical values/types/presence/order/topology/identity; no duplicated user getter/setter effects |
| Publish | Atomically install a consistent root + plan + representation epoch at one linearization point |
| Retire | Keep old roots only under valid snapshot/read leases; reclaim when safe and within admitted progress policy |
| Record | One migration receipt with input/output epoch, reason, time/bytes, outcome and observation coverage |

Before publication, allocation/validation/cancellation failure leaves the old root authoritative. **After publication, blindly restoring the old root is not rollback**: it may discard later writes. Post-publication recovery is a new validated transaction, replay protocol, or explicit failure policy preserving committed writes.

Move-only elements require a reversible conversion or a final infallible, non-cancellable transfer/publication phase after every fallible step. Preallocation alone is not proof. No double drop, borrowed-value copying or destructive move out of storage that readers still use.

Old-root retention gives memory safety, not automatically correct live reads. A pinned revision may read its old version; a live/current-state view resolves the current root or an admitted forwarding/version protocol. A whole-pass consistent read requires a revision/snapshot capability. Raw pointers, FFI-observed addresses, incompatible mutable borrows and projections across `await` block migration unless specifically qualified.

For initial runtime node support, no affected async producer may be pending. Keep completion state in stable sidecars even in later protocols. Profiles/XRay callbacks may enqueue bounded observations, never run conversion. Epoch/RCU reclamation alone proves neither lock-free progress nor bounded retained memory; strict cache paths cannot silently fall back to a global migration mutex.

`RevisionImmutable<T>` remains attached to its old semantic closure and leased storage; a newer live-owner root may choose another layout. `FrozenImmutable<T>` never switches in place. Physical selection for these handles is next-build/new-artifact work.

## 13. AOP, XRay and shared profiling

### 13.1 Logical operations, not backing operations

`attr(...)` selects declaration annotation metadata; `get(...)` and `set(...)` select logical property operations. Keep these meanings distinct and use token-aware pointcut parsing, resolved symbols, whitespace/Boolean/malformed tests and explicit unsupported diagnostics. The earlier audit's incomplete matching paths must be revalidated, not assumed fixed.

One successful source-level get/set produces one logical event. Exclude generated accessor execution and backing-array/map helper events from duplicate logical observation by default. Initialization, failure, RMW, finish/discard/remove and representation conversion have separate event kinds. Conversion emits one migration event/aggregates, not a replay of every user's setter advice.

Essential bounds/init/type/lifetime/visibility/atomic/scheduler rules execute even with all aspects/profiling off. Static semantic advice has declared effects and contributes to semantic cache identity. Optional dynamic observation must not mutate the observed object, throw through a trampoline, wait on tasks, allocate unbounded data or recursively instrument its own tracing infrastructure.

### 13.2 Provider-neutral trace interface

Reuse the shared lifecycle: capabilities, prepare, start, request_stop, drain, poll, flush, stats, release. Node/collection/application code does not call raw LLVM `__xray_*` APIs. Preserve the staged provider plan (Linux LLVM, Linux Simple-owned, Windows Simple-owned) behind the same public facade; capability admission is per backend/OS/CPU/ABI, not inferred from a fixture on another lane.

Function entry/exit does not reveal field co-access, node occupancy, hash collisions or data-tree traversal. Add explicit typed data sites/aggregate counters at HIR/MIR logical operations. Keep getters inline when profitable; do not force every tiny accessor into an outlined function just for tracing. Bind surviving machine sites after optimization/linking and identify coverage for folding, inlining, cloning, bulk vector operations and LTO.

| Observation mode | Contract |
|---|---|
| Static off | No data instrumentation dependencies/calls/tables for ordinary disabled code by construction |
| Prepared but disabled | Maps/sleds/boundaries may remain; measure inactive cost instead of claiming zero |
| Active | Bounded per-worker numeric recording/aggregation, measured latency/RSS and loss |

Provider code/maps remain resident under the established lifecycle policy; releasing a capture session does not authorize hot unload. Shared subscribers do not overwrite global handlers independently. Raw entry/exit edges and exact paired spans are separate capabilities. Missing instrumentation/provider must be reported, not silently substituted with a differently capable observer.

### 13.3 Profile identity and honest metrics

Cold capture metadata includes source snapshot, executable/module digest, provider/private instrumentation ABI, logical site/schema/type map, physical-plan map, host/target, compiler/planner versions, workload, policy, clock/window, sampling and loss. Hot records use compact checked IDs/session generation/representation epoch. Do not persist raw addresses, keys, source text or arbitrary values by default.

| Data family | Baseline measurements | Planning use |
|---|---|---|
| Records/AoS/SoA | Field read/write/group counts, element bands, materializations | Layout/hot-cold grouping/scan specialization |
| Maps/sets | Size distribution, hits/misses, lookup/update/iteration, probes/collisions | Eligible index/algorithm/capacity selection |
| Nodes/graphs | Live nodes, attribute occupancy, edge/degree/traversal, creation/removal, lifetime | Dense/sparse columns, adjacency, arena granularity |
| Revision/async | Copied/retained bytes, root pins, pending/wait duration, failed/cancelled attempts | COW granularity and pending-sidecar budget |
| Migration | Build/fence/publish/retire time, peak bytes, aborts, downstream benefit | Hysteresis, application point and economic acceptance |

Unknown, unsupported, dropped and zero are distinct. Never average percentiles and call the result a merged percentile; merge compatible distributions or preserve populations. Keep target/workload/phase/representation separate. Interpreter timing is not native timing. Hardware cache misses require an actual counter provider; XRay does not supply them automatically. Sampled absence proves neither immutability nor a hard bound.

A node data tree is not a call tree. Connect them via operation/pass/site + region/object identity, without recording every node edge. Reuse `.sprof` admission/file ownership; prepare indexed lookup once and avoid hot file reads. Adapt an existing global-lock/string capture path when unsuitable for strict cache hot paths rather than creating a second telemetry system.

Keep **compiler execution**, **interpreted application execution**, **compiled target-runtime execution**, and **BuildRunner orchestration** as separate profile domains. A host compiler run does not measure target-program timing. Nested inclusive task/pass spans cannot be summed and reported as exclusive CPU cost.

## 14. Revisions, editing, cache and serialization

### 14.1 Semantic and physical identities

| Identity | Changes when | Must remain distinct from |
|---|---|---|
| Schema semantic digest | Exact type/applicability/init/visibility/effects change | Physical row stride or hash capacity |
| Semantic revision/content root | Node value/topology or semantic advice changes | Rehash/relocation with identical observable values |
| Physical-plan digest and epoch | Layout/index/codec implementation or root changes | Node incarnation and permission |
| Instrumentation-plan digest | Sites/event ABI/provider preparation changes | Program's ordinary semantic field type |
| Consumed-profile digest | Exact admitted metrics used by a decision change | Unrelated profile files not consumed by that artifact |
| Resolved-policy digest | Constraints/planner/target/application/provenance change | Unqualified local numeric schema ID |

A layout change is purely physical **only when layout/address/order are not observable under the admitted API**. Public ABI, `sizeof`-like queries, FFI, address observation, volatile effects or exposed iteration guarantees can make it semantically relevant; then preserve constraints or invalidate the appropriate interface/semantic artifacts too.

### 14.2 Editing and revision publication

Parser/refactoring/LSP tools edit a private builder/buffer or propose a typed mutation against a base revision. Validate constraints, resolve conflicts, update provenance and reverse dependencies, then publish a new root. Readers of the old `RevisionImmutable<T>` continue safely; subsequent live views resolve the current owner state. Do not mutate old snapshot chunks through bypass aliases.

Use chunked arena COW or persistent changed-path sharing when profitable; measure copied and retained bytes. A single edit should not by default deep-copy the entire AST/HIR/MIR. If unique ownership proves no older observer exists, in-place work on an unpublished mutable revision can be used without weakening published snapshot semantics.

Keep source/error recovery trees explicitly invalid where necessary. They are useful for LSP navigation but cannot be serialized as apparently valid completed semantic artifacts. Later analysis sidecars are keyed by exact input revision, schema, analysis version and target/effect dependencies; a stale producer cannot populate a newer result.

### 14.3 SCV, TLDR and asynchronous caches

Publish immutable AST→HIR→MIR→OBJ artifact sets through existing cache/SCV owners. Semantic changes invalidate dependent queries/TLDR/generic/macro/AOP surfaces. A representation-only change can preserve neutral semantic results but must invalidate incompatible projections, codec/native/OBJ layout keys and physical receipts.

Schema introductions and public getter/type changes affect directory export/TLDR surfaces and their reverse-reference graph. Incomplete reverse references (`.rr`) mean unknown coverage, not zero consumers: rebuild or fail closed. Do not key reuse by raw address, timestamp alone or a short hash without collision/provenance validation.

Reuse first-requester-produces/others-await and exact per-key single-flight resources. Attribute readiness must not add a scheduler/future per node, global planner lock or serial bottleneck. Cancellation/attempt fencing and dependency diagnostics apply equally to a cache producer and its waiting field readers.

### 14.4 Persistent encoding

Serialize complete semantic values, canonical schema/type identities, topology, source mapping, semantic/content digest and admitted codec/physical-layout metadata. No runtime pointers, vtables, futures, locks, wait queues, completion permits or live mutation tokens are serialized. Resolve hash-affecting async values before final hash/frozen publication.

The in-memory SoA layout need not dictate a SoA disk codec. Use the established canonical endian/word-size-independent format and versioned bounds/overflow validation. Load into a fresh ownership namespace and issue fresh checked handles; loading twice cannot resurrect the original live owner authority. Rebuild nonsemantic indexes/sidecars separately. Treat malformed schema, wrong revision, corrupt offsets and stale artifacts as explicit errors.

## 15. Compiler adoption, bootstrap and BuildRunner

### 15.1 Adoption slices

1. Start with a real existing AST family, such as binary expressions, behind `expr_owner_*`: source span, children and operator, plus one dense and one sparse typed attribute. Preserve internal tags and legacy cache codecs until equivalent consumers are proven.
2. Extend actual construction/access/traversal consumers before claiming full AST support. Do not keep a demonstration tree unused by the compiler.
3. Apply the same schema/places to HIR analysis views and later MIR pass metadata. Store phase-late results outside earlier ready core nodes unless explicitly part of their async contract.
4. Add a symbol map using the existing adaptive family, and trace one policy/profile decision through records, nodes and maps. Reference layout, native physical conversion and native XRay are distinct qualification lanes.
5. Integrate LSP edit revisions, cache serialization and BuildRunner only through owner interfaces; then expand the supported node/type/backend matrix.

### 15.2 Bootstrap and off mode

Use an already admitted compiler/generator to create the first explicit accessors/contracts; the generator must not require its own unimplemented managed-node feature. Keep feature-off ordinary code on the existing path with no managed schema helpers or data-observer dependencies. An explicit managed declaration while disabled is an error, not a silent reinterpretation as an ordinary class.

Maintain identified off/enabled compiler compositions until self-hosted parity is established. Policy is per build/context; disabling cannot strip checks from live handles or reinterpret cached nodes. The new design does not impose full-program HIR/MIR barriers: preserve the existing file/ownership-unit build driver and fast fused processing where already supported, with optional retained diagnostic views. Avoid creating new bootstrap platform/provider dependencies merely to land shared contracts.

Each claimed backend/CPU-version/GPU lane needs its real producer/lowering/runtime support. One canonical logical HIR/MIR contract feeds static or dynamic backend providers through their existing ABI. An x86 reference mapping or LLVM tracing test does not establish ARM/RISC-V/GPU/Windows support automatically.

### 15.3 BuildRunner authority

Task status, result readiness, output receipts, region and object IDs can use typed managed views, but a generic setter must never permit `status = Succeeded` without owner validation. Parent scheduler retains DAG transitions, reaping, attempt fencing, output validation and publication authority.

Workers receive pointer-free frozen inputs or admitted immutable shared mappings and frozen policy. They return isolated immutable results/deltas for parent admission, not pointers or mutable views into the scheduler. Reuse common async/resource/scheduler code; do not add a node-specific task pool. Test simultaneous builds with different schemas/profiles and the 3,000-concurrent-key workload without cross-run state leakage.

## 16. Shared diagnostics, LSP and user guide

Diagnostic names below are proposed; reserve final IDs in the existing shared Error registry rather than inventing a parallel reporter. Each carries code/severity, primary and related spans, exact type, owner/effective export, readiness/authority facts and multiple suggested repairs.

| Condition | Proposed diagnostic | Safe repair choices |
|---|---|---|
| Missing required public sync field | `E_ATTR_REQUIRED_UNINIT` | Initialize every branch; add an intentional valid default; keep construction private until complete |
| Async-capable class but no registered producer | `E_ASYNC_INIT_MISSING` | Supply value or bind typed producer before escape |
| Async producer without capability | `E_ASYNC_INIT_UNSUPPORTED` | Authorize class capability intentionally or initialize synchronously |
| Pending read without interface/flow proof | `E_ATTR_NOT_READY` | Await, obtain readiness guard, or add/check required-ready API contract |
| Wrong/duplicate/stale producer | `E_ASYNC_INIT_TYPE`, `E_ASYNC_INIT_DUPLICATE`, `E_ASYNC_INIT_STALE` | Correct type/claim/attempt; never overwrite observed completion |
| Mutation through readonly view | `E_IMMUTABLE_WRITE` | Use authorized mutable owner or open a new revision edit |
| Snapshot lacks complete/closed semantics | `E_SNAPSHOT_PENDING`, `E_SNAPSHOT_MUTABLE_EDGE` | Await, pin/copy reachable dependency or move nonsemantic cache outside |
| Unsafe freeze alias | `E_FROZEN_ALIAS` | Consume unique ownership or detached copy |
| Conflicting schema/policy | `E_ATTR_SCHEMA_CONFLICT`, `E_STORAGE_POLICY_CONFLICT` | Show both origins; choose eligible compatible declaration/representation |
| Projection or producer outlives owner | `E_ATTR_LIFETIME` | Shorten scope, use admitted lease, cancel/finish before teardown |

Do not silently downgrade these safety errors in release or robust-off mode. If legacy migration requires warning-to-error rollout, record explicit introduced version/date, error deadline, scope and safe fix; it must not allow a new incomplete ready/public API to escape. No auto-fix inserts `nil`, public raw `Option<T>` or unchecked casts to hide missing initialization.

LSP/MCP explain should show logical field/type and declaration origin; stored/computed/forwarded implementation; effective folder/feature/layer visibility; read capability/readiness; selected backing/index; revision/epoch; profile proof/rejected alternatives; generated target and source mapping. Navigate to the original field first, generated implementation on request. Apply repairs in a new revision and revalidate diagnostics; an editor must not change the user's pinned tree in place.

CLI explain extensions are **planned** and must reuse current diagnostics/policy output. Do not advertise a new `--node-profile-switch` flag before implementation. Existing collection explanation/capture commands cover only their admitted paths. Both Pure-Simple evaluator access paths and any bootstrap/reference interpreter must agree or reject unsupported feature combinations explicitly.

### Minimal guide rules

- Need a current readonly view? Use `Immutable<T>` and obey readiness/synchronization.
- Need a repeatable compiler/LSP task input? Use `RevisionImmutable<T>`.
- Need a portable/hashable immutable artifact? Finish required semantics and use `FrozenImmutable<T>`.
- Need staged construction? Hold `NotInit<T>`; finish or discard, and register deferred producers explicitly.
- Need a different layout/index? Set authorized policy; never rewrite logical field types or reach backing arrays.
- Need live switching? Start with supported exclusive containers; use next-revision for pinned compiler data.

## 17. Performance and complexity budget

### 17.1 Mandatory fast-path properties

| Path | Required property | Qualification |
|---|---|---|
| Ordinary feature-off code | No generated managed tables/helpers or data-observer dependency | Normalized IR/symbol/dependency comparison |
| Proven-ready embedded static field | Same direct access logic after proof/inlining; no new hash, virtual call or ready atomic | MIR/assembly plus source-matched benchmark; synchronization required by concurrent usage is not waived |
| Sync-only node family | No async future/waiter/lock allocation per node | Bytes/node and allocation counters |
| Dense indexed scan | Direct qualified ordinal/column access, not a repeated hash per element | Scaling and generated code; hoisted lease/bounds only when proved |
| Sparse attributes | Cost proportional to actual entries plus admitted map/bitmap overhead | Density sweep against embedded/column alternatives |
| Compile-time resolution | Cached exact schema and effect summaries; bounded local dataflow | Phase operation counts, cold/warm compile/RSS |
| Static PGO | Prepared profile index once per relevant context | No file reads/sorts/full scans on field access |
| Runtime policy | Measured dispatch/lease/capture/migration cost and bounded peak memory | Same workload, complete conversion/retention accounting |
| Revision edit | No default whole-tree copy for a tiny edit when sharing is legal | Changed-path/chunk copied bytes and old-reader retention |

### 17.2 Compile-time cost placement

Local exact type/visibility/readiness/init checks are mandatory compiler work. Use sparse metadata, compact bitsets, conservative CFG joins and worklists; cost is tied to processed CFG edges and bitset words, not exponential path combinations. Canonicalize once per schema/instantiation and invalidate only consumed dependencies.

Costly whole-program alias analysis, SMT/fixpoint proofs over arbitrary programs, broad candidate experimentation and exhaustive schedule exploration default to lint/diagnostic/CI. Conservative refusal, explicit runtime validation or Original fallback keeps ordinary compilation safe without running those expensive analyses. Do not claim a hidden broad analysis is free because codegen is fast.

### 17.3 Storage cost model

For `N` applicable nodes, `K` present entries and value width `w`, estimate embedded as `N*w + padding`, columns as `N*w + bitmap/directory`, sparse as entry/key/control/capacity overhead for `K` values. Include allocations, load factor, alignment, indirection and retained revisions. These are planning models, not measured structure sizes. Sparse wins memory only below a workload- and implementation-dependent density; SoA is not universally faster than AoS.

### 17.4 Benchmark matrix and budgets

- Node counts 10K/100K/1M; small collections 0/1/4/8/16/64/256/3,000; 1/4/16/64 attributes and densities from dense to 0.01%.
- Whole-row, selected-column, random read/update, nested access, virtual/forwarded getter, ordered traversal, high-degree graph and churn.
- Sync-only and 1/10/100% pending; failures/cancellation/dependency cycles, 3,000 concurrent keys, different contexts.
- One/ten/hundred pinned revisions; tiny/large edits; freeze/load, old-reader stalls and memory reclamation.
- Static-off/prepared-disabled/active instrumentation; no-switch/static/next-instance/live migration; oscillating workload/OOM/move-only.
- Cold/warm parse/resolve/lower/cache, file-oriented/fused paths as supported; admitted 32/64-bit x86/ARM/RISC-V and separate GPU lanes.

Record wall/CPU time, throughput, p50/p95/p99 where meaningful, phase allocations, peak RSS, bytes/node/copied/retained, code/map/codec size, cache hits, observer loss, migration count/time and hardware counters only from real providers. Repeat with pinned source/compiler/target/flags/workload and stated warmup/uncertainty.

Define owner-approved numerical budgets before promotion. The earlier 2% compile-time / 3% peak-RSS unused-feature figures are **exploratory candidate budgets**, not measurements or universal release thresholds. Direct ready static access requires structural proof of no extra machinery; other paths require measured tradeoffs. Never label authored specs, theoretical complexity or source presence as a speedup/PASS.

## 18. Implementation phases and dependencies

This phase plan supersedes the overlapping earlier P/W/D lists for this consolidated scope; it does not erase any acceptance obligation.

| Phase | Work and owner | Exit evidence |
|---|---|---|
| D0: inventory and contract freeze | Recheck target branch, existing symbols/tests, descriptors/ABI status, constructor/evaluator paths; assign requirement owners and numerical benchmark protocol | Exact reuse/gap map, current baseline and approved interfaces; no duplicate implementation |
| D1: shared descriptors and diagnostics | Structural common + `00.common` schema/read/init/revision companions and policy references | Version/codec compatibility, deterministic resolver, no higher-layer imports |
| D2: HIR legality and wrappers | Type/effect/visibility/readiness summaries, local definite init, live readonly rules, snapshot closure checks | Public omission/type/authority/async-read negative tests and rich diagnostics, across module/generic boundaries |
| D3: construction/async vertical slice | Real AST owner family, retaining finish/discard, stable sidecar/one-shot producer, restricted immutable view | Failure/cancel/duplicate/stale/cycle behavior, cleanup once, actual engine parity and no sync-only allocation |
| D4: generated places and storage | Existing field syntax/get/set/nested/RMW/borrow; embedded/column/sparse projections; static AOP origin | Cross-backing semantics, authoritative operand order, direct embedded MIR, admitted native/interpreter tests |
| D5: revision/frozen and MDSOC tools | COW/delta root, closure/lease, codec/cache, feature-transform-entity ports, LSP edits, owner commit | Old-reader stability, fresh decode authority, stale attempt conflict rejection, real tool workflow |
| D6: static profile integration | Explicit CollectionPlan proof adapter + lowering, admitted `.sprof`, trace data sites, explain and static specialization | Two-run feedback on same source/target/workload; Original fallback; measured off/prepared/active costs |
| D7: runtime optional branch | Reuse exclusive adaptive transitions; then separately qualify arena shared-safe-point migration/controller | Atomic publication, before/after failure policy, leases, pending-field rejection, move-only/oscillation/OOM/progress evidence |
| D8: broad adoption/release | Expand real AST/HIR/MIR families, BuildRunner, backends and robust/debug/release, docs/SSpec traceability | Full selected requirement matrix and measured budgets; source-matched self-hosted runtime admission |

Dependencies: D1 precedes new consumer contracts; D2 legality precedes accepting new source semantics; D3/D4 provide the real node slice; D5 requires correct owner/storage access; D6 requires typed lowering and instrumentation; shared D7 requires D5 lifetime semantics and D6 evidence. D8 integrates incrementally, not only at the end. Correctness and performance measurement start at D0, not after optimization.

Do not hold the static/next-revision release hostage to unqualified shared migration. Ship the selected core only after its own gates, leave shared D7 explicitly unsupported, and do not claim full optional runtime completion. A foundation library or isolated binary-node pilot is not full AST/HIR/MIR adoption.

### 18.1 Minimal useful end-to-end slice

One accepted source/SDN schema pair → actual AST construction with required sync and one async analysis result → typed live/pinned read → generated dense/sparse attribute access → symbol-map policy → one shared capture/profile → next-build/instance replay → compiler/LSP explain → frozen cache reload. Use real assertions and record exactly which native layout and trace-provider capabilities executed; do not combine unrelated successes into an integrated PASS.

### 18.2 Delivery and verification discipline

Land design/contracts before consumer rewrites, and retain a documented rollback/build-off composition. Run focused failing SSpec cases first, implement, then verify on an admitted source-matched self-hosted runtime; label bootstrap/reference results separately. Record executable path/hash/stage/lineage, source revision, backend/target/provider, commands, exits, test counts, coverage and performance artifacts. Missing admission is `TEST_BLOCKED`, not an implicit Rust seed fallback. Obey the current repository's verification-cycle and CI policies when executing.

## 19. Requirements and acceptance tests

### 19.1 Consolidated feature requirements

The established `REQ-001`–`REQ-023` labels below identify this node-attribute scope. They are requirements, not completed implementation claims.

| ID | Required result | Main design sections |
|---|---|---|
| REQ-001 | Canonical SPL/SDN exact typed schema, conflicts and authority | 6, 11 |
| REQ-002 | Typed managed places with exactly-once ordering/nested/move/borrow semantics | 7, 8 |
| REQ-003 | Whole-node finish/discard; defaults and failures exactly once | 5 |
| REQ-004 | Qualified handles, lifetimes and no generation resurrection | 10 |
| REQ-005 | Ordered topology and atomic graph-group ready publication | 5, 10 |
| REQ-006 | Equivalent embedded/column/sparse fields and explicit presence | 10 |
| REQ-007 | Shared compiler/interpreter contract and source origins | 7, 8, 16 |
| REQ-008 | Canonical logical get/set aspects, separate lifecycle events | 13 |
| REQ-009 | Bounded shared profiling and honest provider capability | 13 |
| REQ-010 | Frozen per-run policy, separate semantic/physical/profile identities | 11, 14 |
| REQ-011 | Real AST/HIR/MIR and owner-controlled BuildRunner adoption | 15 |
| REQ-012 | Explicit off mode with ordinary baseline and no silent reinterpretation | 15 |
| REQ-013 | Contracts-first staged delivery; full completion not pilot-only | 18 |
| REQ-014 | Unified source/type/authority/physical decision explanation | 16 |
| REQ-015 | Lease/move/progress-safe migration; no observer conversion | 12, 13 |
| REQ-016 | Distinct live, revision and frozen read capabilities | 4 |
| REQ-017 | Strict public sync/async registration errors on every known path | 5, 16 |
| REQ-018 | Restricted async view, retained `NotInit`, boundary-safe readiness | 4, 5 |
| REQ-019 | Typed semantic edit/new revision, invalidation and old-reader lifetime | 9, 14 |
| REQ-020 | MDSOC entity ownership, feature ports, transform/effective export checks | 9 |
| REQ-021 | HIR semantic access and MIR-specialized shared backends | 6–10 |
| REQ-022 | Static PGO default, qualified opt-in runtime and frozen-layout safety | 11–13 |
| REQ-023 | Shared descriptive diagnostics and multiple safe fixes | 16 |

### 19.2 Nonfunctional requirements

| IDs | Acceptance obligation |
|---|---|
| NFR-001, 016 | Safety/required public init/authority persist in release and observer-off; no profile-based weakening |
| NFR-002, 013 | Disabled ordinary artifacts have no managed dependency; proven-ready embedded static access has no added generic machinery |
| NFR-003, 017 | No schema/full-node/profile scan, strings, file I/O or migration in hot field access |
| NFR-004, 011 | Exact context isolation, immutable descriptors, reproducible consumed-input identities and invalidation |
| NFR-005 | Deterministic indexed schema resolution and disclosed access/dataflow complexity |
| NFR-006 | Bounded callbacks/buffers and observable overflow/loss; no blocking migration in observer |
| NFR-007, 018 | Default next-build/instance/snapshot; peak-memory and full conversion/rollback/reader/move protocol |
| NFR-008, 009 | Separate off/prepared/active measurements and approved reproducible budgets before promotion |
| NFR-010, 019 | Existing pure-Simple ownership/layer boundaries, no duplicate subsystem or copied private arrays |
| NFR-012 | Source-matched self-hosted evidence, not an unlabeled bootstrap seed |
| NFR-014 | Zero mandatory async cell per sync-only node; bounded pending-state and waiter cleanup |
| NFR-015 | Stable pinned semantic closure, efficient changed-chunk/path updates and measured old-reader retention |

### 19.3 Retained acceptance inventory

Preserve these older test namespaces in traceability. All are **planned cases until executable source-matched receipts exist**. Concrete symbols/files are assigned in D0; do not land empty passing TODO tests.

| IDs | Required oracle |
|---|---|
| ATTR-01–03 | Exact same type merges; conflicting type/qualifier and nominal IDs fail with both origins |
| ATTR-04–06 | SPL/SDN surface equality, pin conflict and unauthorized introduction rejection |
| ATTR-07–09 | Missing finish value/unresolved drop fails; explicit discard/cancel cleans once |
| ATTR-10–12 | Explicit optional absence is a value, duplicate initialization rejects, defaults do not overwrite |
| ATTR-13–15 | Computed/forwarded dependencies, getter-only refusal, ordinary nonmanaged semantics |
| ATTR-16–18 | Exactly-once receiver/RHS/index, nested/indexed/move access and cross-engine order |
| ATTR-19–21 | Wrong store/expired region/reused slot/generation exhaustion; no mandatory public tag |
| ATTR-22–24 | Tree cycle/parent/order and SCC publication; phase-late results do not fake core readiness |
| ATTR-25–27 | Embedded/column/hash parity; absent versus explicit optional payload; failed-default retry once |
| AOP-01–03 | Canonical get/set resolution and token/spacing/Boolean variants; explicit unsupported path |
| AOP-04–06 | One successful logical event; no helper duplicates; init/failure/migration distinct |
| AOP-07–09 | Same safety observer on/off; bounded recursion/loss; advice cannot bypass owner |
| LAY-01–03 | AoS/SoA round trip, zero/single/boundary size, mixed widths/overflow, separately qualified AoSoA tails |
| LAY-04–06 | Reject pinned/FFI/volatile conversion, invented alias facts and unsupported producer/target |
| LAY-07–09 | Reference/native access parity across loops/aliases/RMW; admitted optimization/LTO maps |
| COL-01–03 | All six directed linear/hash/ordered transitions preserve keys/values/uniqueness/presence |
| COL-04–06 | Order and update semantics; adversarial hash/comparator and unsupported key constraints |
| COL-07–09 | Forced unsupported algorithm errors, auto retains Original, no hidden frozen lookup migration |
| XR-01–03 | Missing instrumentation/wrong maps/ABI reject; exact profile identity; off artifact dependencies |
| XR-04–06 | Mark activation gaps/drops, refuse unsupported paired spans, unknown is not zero |
| XR-07–09 | Bounded overflow/session isolation/stop-drain-release and no expired buffers |
| XR-10–12 | Separate interpreter/native timing, honest folded/vector coverage, no raw values/pointers by default |
| MIG-01–03 | Prepublish OOM/cancel/validation preserves old root; all columns publish together; safe retire |
| MIG-04–06 | Move/drop and leases, stale proposals, blind postpublish rollback rejection |
| MIG-07–09 | Failure-injected move-only recipe or refusal; noncancellable final phase; correct live/snapshot readers |
| RUN-01–03 | No cross-run profile leak, stale attempt rejection, output-validated success |
| RUN-04–06 | DAG/owner transition enforcement and simultaneous 3,000-key progress/resource stress |
| CACHE-01–03 | Semantic/physical/instrumentation invalidation separated; no unsafe artifact-key collision |
| CACHE-04–06 | Incomplete reverse refs fail closed; introduction/TLDR surface; codec corruption/bounds |
| CACHE-07–09 | Fresh ownership on repeated load, wrong snapshot rejection, no revived runtime token |

### 19.4 Immutable/async/MDSOC additions

Use qualified IDs below to avoid the earlier reports' overlapping short names; link existing equivalent tests instead of duplicating them.

| IDs | Required oracle |
|---|---|
| NA-IMM-01–04 | Live readonly sees synchronized external update, nested alias/method mutation blocked, not assumed pure/thread-safe, no unguarded retained reference |
| NA-REV-01–04 | Old root and reachable children/collections stable; bypass alias copy/refusal; tiny edit sharing; freeze complete closure |
| NA-ASY-01–04 | All-sync no cell; typed producer succeeds; omitted public sync/async registration is compile error; wrong type/capability rejects |
| NA-ASY-05–08 | Failure/cancel/duplicate/stale permit, typed waiter errors, no double cleanup, retaining async finish |
| NA-ASY-09–12 | Cross-function/generic/virtual readiness effect survives; declared cycle reject and runtime/deadline behavior; private dependency not exposed; pending-migration refusal |
| NA-ASY-13 | Sync initialization in one branch and valid producer in another joins as Covered + MayAwait; an uncovered branch rejects, and normal ready publication still requires every path Ready |
| NA-VIS-01–06 | Folder/feature/layer exports, generated/forwarded/trait/generic views, transform authority, both diagnostic origins |
| NA-MDS-01–06 | No feature access to entity-private arrays, typed transform, parent-only commit, stale attempt/conflict refusal, DI context separation |
| NA-PGO-01–06 | Actual HIR-to-physical lowering, admitted two-run static feedback, wrong profile/target refusal, runtime hysteresis and frozen-artifact immobility |
| NA-PERF-01–08 | Off/enabled/prepared/active, direct native field IR, column/sparse scaling, async sparsity, revision retention and conversion amortization |
| NA-TOOLS-01–04 | Shared Error/LSP spans, multiple safe fixes, new-revision edit application and generated-origin navigation |

Place executable specs under `test/`, unit/shared contracts under the existing structural/compiler test hierarchy, integration at real compiler/runtime boundaries, and generated readable manuals under `doc/06_spec/` only after execution/docgen. Record branch coverage with initialization, failure, lifetime and off-mode paths; an 80% target from the earlier plan is not a substitute for these scenarios. Native/interpreter parity and actual qualified ABI/provider paths remain separate gates.

Small formal models may verify schema preservation, no uninitialized ready reads, ID bounds/lifetime, lookup equivalence, atomic migration, policy constraint monotonicity and observer noninterference. Model proof does not automatically verify emitted code or patching ABI; bind proof assumptions to the real implementation and tests.

## 20. Existing documentation update plan

This file is the single consolidated design for review and implementation. When landing it in the repository, update existing indexes/requirement/architecture pages with concise authoritative cross-links and relevant deltas; do not maintain another copied full specification. The following is the **planned synchronization map**, not a claim that this remake has edited/pushed those files again.

| Existing repository document | Update during implementation/documentation landing |
|---|---|
| `doc/01_research/local/node_attributes.md` | Refresh exact branch/commit audit and implemented-versus-unverified evidence |
| `doc/01_research/language/design_patterns/mdsoc_design.md` | Link owner/transform/read-capability extension; preserve historical test status as historical |
| `doc/02_requirements/feature/node_attributes.md` | Reconcile REQ-001–023 and test traceability with this scope |
| `doc/02_requirements/nfr/node_attributes.md` | Reconcile NFR-001–019 and actual measured budgets |
| `doc/02_requirements/feature/profile_switchable_container_algorithms.md` | Add node consumers without claiming general arena migration or typed lowering complete |
| `doc/03_plan/compiler/data/data_attributes_layout_containers_xray_2026-11-06.md` | Mark overlapping node/immutable scope consolidated here; retain unrelated historical evidence |
| `doc/03_plan/sys_test/node_attributes.md` | Map retained and NA-prefixed cases to real SSpec fixtures and receipts |
| `doc/04_architecture/compiler/node_attributes.md` | Three handles, readiness interface, owner-private storage and policy separation |
| `doc/04_architecture/compiler/mdsoc/mdsoc_architecture_tobe.md` | Stage ports, feature→transform→entity bridge, effective exports and revision commit |
| `doc/04_architecture/compiler/mdsoc/mdsoc_plus_tagged_structural_compute_architecture.md` | Stable QueryIR/MutationIR inputs, typed attribute delta, GPU/placement separation |
| `doc/04_architecture/compiler/profile_switchable_container_algorithms.md` | Static/default versus exclusive/shared runtime admission and index/layout distinction |
| `doc/05_design/compiler/node_attributes.md` | Retaining finish, async effects across APIs, descriptor-versioning rule and place lowering |
| `doc/05_design/compiler/profile_switchable_container_algorithms.md` | Explicit logical/physical facts adapter, proof receipt, Original fallback and conversion tests |
| `doc/07_guide/language/profile_switchable_container_feedback.md` | Current supported commands versus proposed node policy, examples and refusal behavior |

Suggested repository home for this consolidated document: `doc/05_design/compiler/node_attributes_master_arch_design_plan_2026-11-29.md`. Inspect repository conventions before landing. Keep acceptance/unit/implementation/bug/commit links in the existing traceability system; generated docs must not masquerade as executed specs. Correct obsolete duplicate prose rather than allowing two conflicting authoritative defaults.

## 21. Risks and release decisions

| Risk | Required mitigation / release decision |
|---|---|
| Live readonly confused with snapshot | Explicit API names, schema/readiness effects and pinned worker input |
| Pending status erased across function boundary | Exported effect/precondition metadata; reject unchecked generic/interface erasure |
| Async gate mistaken for later-write synchronization | Owner guard/copy protocol; race/lifetime tests |
| Freeze only protects root | Closed reachable semantic graph, owner-mediated COW or detach/refuse |
| Missing public attr hidden by annotation/default nil | Strict producer/value proof and safe diagnostics |
| Builder lost after failure or reader tied to stack | Retaining finish result and owner-allocation lease |
| Frozen V1 silently extended | Companion/versioned envelope or V2 with conversion |
| Runtime migration copies waiters or invalidates producer pointer | Stable sidecar; initial pending-migration rejection |
| Postpublish rollback loses writes | New validated recovery transaction; no blind old-root restore |
| Runtime dispatch/profiling costs hidden | Batch-amortized leases and explicit off/prepared/active measurement |
| Sparse map semantics change field presence/order | Differential logical trace and exact optional/presence contract |
| Duplicate HIR/schema/planner/scheduler | Owner inventory and explicit common/adaptor dependencies |
| Old doc/source status claimed current | Baseline pin and new audit receipts before implementation |

Remaining implementation choices must be resolved in D0/D1 without changing these semantics: exact existing readiness-contract syntax; proposed-versus-frozen descriptor versions; chosen COW chunk granularity; actual per-target storage/trace capabilities; initial scope of public source/SDN declarations; measured budgets and dynamic-migration eligibility. Unsupported choices fail explicitly rather than being guessed into support.

## 22. Definition of done

- One exact schema and generated semantic access contract is used by actual Simple compiler/interpreter/tool consumers.
- Live/read-only, pinned revision and permanent frozen semantics are distinct and enforceable through reachable state and API boundaries.
- Required public attributes without values/defaults/valid producers fail compilation when knowable; dynamic input validates before ready/publication. Required private state cannot remain uninitialized inside a ready node.
- Async registration/completion/error/cancel and retaining finish preserve lifetime/cleanup with pending-only overhead.
- Embedded/column/sparse forms preserve exact type/presence/topology/access/aspect semantics and admitted native/interpreter behavior.
- HIR owns semantic legality; existing MIR/borrow/layout/collection owners perform proven specialization, with Original fallback and no unnecessary direct-field machinery.
- MDSOC ports/transforms/entity owners retain authority; tools create new revisions and BuildRunner success remains parent validated.
- Static PGO/config/profile/caches are reproducible and isolated; optional live switching is individually qualified, memory bounded and never mutates frozen or old pinned artifacts.
- Shared diagnostics/LSP fixes, traceability, codecs, docs and self-hosted test/performance receipts agree. Unknown, unsupported and blocked remain visible, not PASS.

**Recommended first implementation:** D0 source/contract audit, then D1/D2 shared descriptors and strict public initialization/readiness checks, followed by one real AST-owner slice. Keep runtime shared migration disabled until its independent proofs and measurements exist.

## 23. Research and provenance

### 23.1 Primary-language and paper precedents

These sources inform the design; they do not prove Simple's implementation or directly supply its semantics. No external benchmark is a Simple performance claim.

| Primary source | Design lesson and important limit |
|---|---|
| [Kotlin collections overview](https://kotlinlang.org/docs/collections-overview.html) | Read-only interfaces restrict access through the interface; distinguish them from immutable collections. Simple additionally needs checked transitive/owner behavior. |
| [Roslyn red/green trees](https://github.com/dotnet/roslyn/blob/main/docs/compilers/Design/Red-Green%20Trees.md) | Compact immutable syntax storage and contextual views motivate structural sharing; not a requirement to copy Roslyn's exact representation. |
| [Rust OnceLock](https://doc.rust-lang.org/std/sync/struct.OnceLock.html) | Once-only initialization and publication are useful precedents. Its blocking API is **not** an async scheduler/cancellation implementation for Simple. |
| [Marlow, Newton, Peyton Jones: A Monad for Deterministic Parallelism](https://simon.peytonjones.org/assets/pdfs/monad-par.pdf) | IVar/dataflow-style single-assignment communication and explicit granularity inform typed producer/await design; ordinary later mutable writes need separate rules. |
| [Kuper, Turon, Krishnaswami, Newton: Freeze After Writing](https://www.cl.cam.ac.uk/~nk480/lvish-popl.pdf) | LVars study monotonic state and freezing for quasi-deterministic parallelism. Simple live mutable aliases are not automatically monotonic or deterministic. |
| [Salsa tracked queries and revisions](https://docs.rs/salsa/latest/salsa/) | Exact dependency/revision tracking and lifetime-scoped results inform cache invalidation. Simple must implement its own claimed multi-revision snapshot retention. |
| [MLIR language reference](https://mlir.llvm.org/docs/LangRef/) | Direct operation properties and attribute dictionaries illustrate separation of typed fixed payload and flexible metadata; they do not justify one dictionary per Simple node. |
| [LLVM Programmer's Manual](https://llvm.org/docs/ProgrammersManual.html) | Container choice depends on size, allocation and locality; static specialization and measured small-container choices are preferable to universal hashing. |
| [Linux RCU overview](https://docs.kernel.org/RCU/whatisRCU.html) | Publication and delayed reclamation inform old-root reader handling; they do not alone prove snapshot consistency, bounded memory or lock-free progress. |
| [Redis memory optimization](https://redis.io/docs/latest/operate/oss_and_stack/management/optimization/memory-optimization/) | Compact representations and conversion thresholds are useful analogies; Simple thresholds require its own target/workload measurements. |

### 23.2 Source documents consolidated

1. `simple_data_attributes_layout_containers_xray_plan_2026-11-06.md`: common schema, whole-node construction, layouts, adaptive collections, AOP/XRay, cache, BuildRunner and acceptance inventory.
2. `simple_immutable_async_revision_node_attribute_architecture_2026-11-13.md`: live/revision/frozen capabilities, registered async initialization, HIR placement and static/runtime profile policies.
3. The 2026-11-13 conversation's integrated MDSOC report and 14-document update map: source owner paths, precise feature/transform/entity boundaries, REQ-016–023 and NFR-013–019 extensions.

The two saved source reports were recovered for this remake. The former local patch/repository edits are historical work, not newly reapplied or pushed here. This document is the new standalone combined deliverable. Its clarifications repair readiness-interface, reachable-freeze, frozen-contract, failure-retention and live-migration ambiguities without changing the user's fundamental live `Immutable<T>` requirement.


## 24. Release integration addendum (2026-11-29)

<!-- codex-architecture -->
The release integration starts at `71130c5e088`, independently of the historical
baseline above. Existing repository documents identify `compiler.common.data`
as the canonical schema owner, with explicit V2 view/property contracts. Reuse
[that V2 extension](data_schema_v2_contract_extension.md); proposed NodeSchema
names in this document do not authorize a parallel resolver or V1 ABI changes.
Tree-wide canonical attribute names remain the selected rule.

The [release execution plan](../../03_plan/compiler/data/node_attributes_release_bootstrap_2026-11-29.md)
tracks the design reconciliation and P3/P4 bootstrap evidence. No imported
acceptance inventory, build script, fixture, or existing library artifact is
new execution evidence. Preserve the historical source statements above.

Current source additionally contains canonical V3 schema contracts/resolution
using `DataSemanticTypeIdentityV1`, with V2 property/view reuse. Rich exact-type
integration must reuse V3 and preserve frozen V1/V2; the V2 reference above is
historical compatibility context, not a ceiling on the selected schema version.
The existing text-valued async registry requires consumer/runtime qualification
before satisfying the typed producer/readiness contract in this specification.

### 24.1 Readiness and retry contract

An async read resolves the current producer attempt under the owner protocol
and pins that attempt for the duration of the read. If that attempt fails or is
cancelled, attached readers receive its terminal error even if the owner starts a
replacement before they resume. Only the owner holding the unresolved
construction obligation may replace a failed attempt. Install the replacement
atomically with a fresh generation, retain the previous outcome until its
readers release it, and reject late completion by the old permit. A later read
through a still-valid live view resolves the newly current attempt. Ready slots
are ineligible for retry. Discard retires the incarnation and prevents new reads
or attempts.

The exported callable contract records the receiver/argument position, exact
schema or generic schema parameter, required-ready field IDs, and possible
await/error effects. A checked owner guard carries the receiver incarnation and
the ready field set. It cannot be applied to another receiver or outlive the
owner lease. Since readiness cannot revert while that incarnation is live, an
ordinary authorized value update preserves readiness. A guard does not pin the
value. Its synchronization requirements remain those of the live owner.

| Boundary | Acceptance example |
|---|---|
| Imported callable | A synchronous span reader declares span ready. A caller with an unconstrained live view must obtain the span guard or await span before calling. |
| Generic callable | A typed attribute key binds the required field and type. Instantiation substitutes the exact schema and field identity, and rejects mismatched guard or key schemas. |
| Trait or virtual call | The interface declares readiness preconditions and allowed await/error effects. An implementation cannot add preconditions or effects. Dispatch checks the interface contract even when the implementation is unavailable. |
| Dynamic access | An interpreter or external entry validates the receiver and guard binding, or uses the explicit async operation and returns its typed error. |

The first compiler milestone is an existing expression owner with synchronous
required-field construction, one typed read, and negative omission and authority
cases. Add the registered async path and imported-callable cases to that actual
owner next. Section 18.1 remains the integrated demonstration, including frozen
cache reload and profile replay.
