# Adaptive Storage and Stable Pointers — Detailed Engineering Implementation Plan

**Companion Architecture:** `doc/05_design/compiler/data/adaptive_storage_stable_pointers_2026-12-03.md`  
**Parallel Agent Task Breakdown:** `doc/03_plan/agent_tasks/adaptive_storage_stable_pointers.md`  
**Modern SSpec Acceptance Test Plan:** `doc/03_plan/sys_test/adaptive_storage_stable_pointers.md`  
**Target Branch:** `release/1.0.0`  
**Rebaseline Commit:** `26f79399576` (2026-12-03)  
**Status:** Active implementation plan (M0–M7). All qualification rows start `PROPOSED` until real executable specs land (`AUTHORED_UNRUN`) and produce verified lane receipts (`EXECUTED_PASS`).

---

## 1. Rebaseline Inventory Against `release/1.0.0` (`26f79399576`)

The companion architecture document pinned historical source evidence to `782bad6dd40c` (with branch advancement noted to `db894161b673`). Between `782bad6dd40c` and `26f79399576`, `release/1.0.0` landed critical stability and slim-bootstrap changes relevant to this plan:

- **PR #13964 (`26f79399576`)** — fixed MIR returned-result UAF on wrapped field projections and aligned cross-module inner copy checks (`3557591cae2`).
- **PR #13963 (`43a7c86d977`)** — freed remaining leaks in seed/MIR (`Result<Struct, E>` heap `Err` release, lent entry copies, in-place struct-literal fields).
- **PR #13967 (`6261e6eac36`)** — added slim-core composition, closure budget, acceptance, and linker options to `build-phase3-phase4.shs` (directly applicable to M0/M3 build-cost and closure footprint gates).
- **Schema V2/V3 & Wave 7 contracts already present in tree:** `data_schema_contracts_v2.spl`, `data_schema_contracts_v3.spl`, `adaptation_hysteresis.spl`, `node_lifecycle_contracts.spl`, and `data_observation_sink_v1.spl` are live and must be preserved as frozen contracts while pointer extensions land additively.

### 1.1 Ground-Truth File Inventory (`26f79399576`, 15 Anchors — 3,857 LOC Total)

| # | File Path (verified in `26f79399576`) | Lines | Current Implemented Surface | Gaps / Required Work for M0–M7 |
|---|---|---:|---|---|
| 1 | `src/lib/nogc_sync_mut/mem/gen_arena.spl` | 151 | `GenHandle(idx: i64, generation: i64)`, `GenArena<T>` SoA (`slots`, `gens`, `free_list`, `live`, always-on counters), `alloc`/`get`/`set`/`free`/`len`/`report`. Lazy `env_get("SIMPLE_GEN_ARENA_CHECK")` diagnostic. | Missing `owner_incarnation` (cross-pool aliasing possible when two arenas allocate slot 0 gen 1). `get()` is `me` (mutates `stale_count` and calls `_report_stale`), blocking read-only frozen/snapshot lookups. No generation saturation/exhaustion retirement policy. |
| 2 | `src/lib/common/structural/identity/entity_id.spl` | 231 | Frozen v1 (`IDENTITY_SCHEMA_VERSION = 1`): `Hash128` (16B), `ArtifactId` (20B), `EntityRef(object_slot: u32, local_index: u32)` (8B), `EntityKey` (32B), `SemanticEntityKey` (44B), `SourceAnchor` (36B), `SnapshotId` (28B), `RevisionPair`. Pure predicates `entity_key_resolvable_in`, `snapshot_supersedes`, `entity_ref_stale`. | Frozen v1 wire widths must NOT be mutated. Needs additive sibling contract for mutable/recyclable pool handles carrying three separate versions (`owner_incarnation`, `slot_generation`, `representation_epoch`) and typed rejection codes. |
| 3 | `src/compiler/00.common/data/attribute_schema_v1.spl` | 557 | `AttrPlacementV1` (`Embedded`, `Column`, `SparseHash`, `ArrayIndex`, `ArrayPointer`, `HashPointer`), `AttrLayoutV1` (`Aos`, `Soa`), `AttrOwnerV1<T>`, `AttrIndexCellsV1`, `AttributeStoreV1<T>`, `AttrI64StoreV1`, `AttrGroupStoreV1`. `ArrayPointer` (`array_ptr`) and `HashPointer` (`hash_ptr`) parse as tokens but fail fast via `attr_pointer_unsupported_v1`. | Preserve v1 default-fail for unadmitted pointer tokens. Add handle-backed `array_ptr` and `hash_ptr` backing implementations gated behind explicit admission + stable owner handle resolution, plus grouped-row checked handle access. |
| 4 | `src/compiler/00.common/data/data_schema_contracts.spl` | 191 | Frozen v1 (`DATA_SCHEMA_CONTRACT_V1 = 1`, `DATA_SCHEMA_DIGEST_DOMAIN_V1 = "simple.data-schema/v1"`): `DataDeclOriginV1`, `DataDeclProvenanceV1`, `DataTypeRefV1`, `DataAttrDeclV1`, `DataSchemaSurfaceV1`, `DataSchemaErrorKindV1`, `DataPolicyKindV1` (`Layout`, `Collection`), `DataRuleSpecificityV1`, `DataRuleStrengthV1`, `DataPolicyRuleV1`, `DataPolicyChoiceV1`. | Frozen v1 `DataPolicyKindV1` has only `Layout` (1) and `Collection` (2). Add additive pointer-policy contract module (`pointer_policy_contracts_v1.spl`) with digest domain `"simple.pointer-policy/v1"` rather than mutating frozen V1 ordinals. |
| 5 | `src/compiler/35.semantics/perf/resolved_collection_policy.spl` | 155 | `RESOLVED_COLLECTION_POLICY_CONTRACT_V1 = 1`, `RESOLVED_COLLECTION_POLICY_DIGEST_DOMAIN_V1 = "simple.collection-policy/v1"`, `ResolvedCollectionPolicyV1`, `resolved_collection_switch_policy_valid_v1` (all 6 application modes), `collection_source_rules_v1`, `resolved_collection_policy_for_site_v1`. Canonical SHA-256 digest excludes provenance. | Needs companion `ResolvedPointerPolicyV1` and composite `ResolvedSitePlanV1` joining pointer, attribute placement, layout (`AoS`/`SoA`), and collection policy digests with unified explain receipts and provenance preservation. |
| 6 | `src/compiler/00.common/cache_contract/data_policy_cache_identity_v1.spl` | 81 | `DATA_POLICY_CACHE_CONTRACT_V1 = 1`, `DataPolicyCacheIdentityV1` (`semantic_digest`, `physical_digest`, `instrumentation_digest`, `combined_cache_key`), `DataPolicyArtifactScopeV1`, `DataCacheAdmissionV1`, `data_policy_cache_key_v1`, `data_policy_cache_admit_v1`. | Must preserve V1 functions and digests intact for legacy producers/readers. Add V2 additive contract (`data_policy_cache_identity_v2.spl`) incorporating `pointer_policy_digest`, `consumed_profile_digest`, `required_capabilities`, and `layout_abi_version` with fail-closed unknown-capability rejection. |
| 7 | `src/compiler/00.common/data/representation_migration.spl` | 208 | `MigrationStageV1` (`Idle`, `Staged`, `Validated`, `Committed`, `Aborted`), `RepresentationRootV1`, `MigrationPlanV1`, `RepresentationLeaseV1`, `MigrationCoordinatorV1`, lease acquire/release, `stage`/`validate`/`commit`/`rollback` (forbids post-publication blind rollback). | Coordinator currently models scalar `element_count`/`content_checksum` and binary `exclusive` lease. Needs pointer-aware migration extensions: address-pin rejection, peak-memory reservation gate, `owner_incarnation` + `semantic_revision` + `representation_epoch` triple check, transition receipt emission, hysteresis integration (`adaptation_hysteresis.spl`), and M7 safe-point multi-reader drain bounds. |
| 8 | `src/compiler/10.frontend/core/_AstExpr/expr_attr_switch.spl` | 607 | AST expression storage switch for `extra`, `s_val`, `op` + `layout` (`aos`/`soa`). Env/SDN readers (`SIMPLE_NODE_ATTR`, `SIMPLE_NODE_ATTR_SDN`, `SIMPLE_NODE_ATTR_COUNT`), driver latch, fail-closed round-trip self-check (`expr_attr_i64_round_trips`, `expr_attr_text_round_trips`). Rejects `array_ptr`/`hash_ptr` in `expr_attr_mode_of`. | Preserve legacy compatibility fallback and default-OFF zero-cost path (`expr_attr_int_route[0]`). Extend with explicit opt-in modes for admitted `array_ptr` (4) and `hash_ptr` (5), decision receipt capture (proving requested route ran, never silent fallback in qualified lanes), and binary-expression vertical slice wiring. |
| 9 | `src/lib/common/trace/data/data_observation_contracts.spl` | 281 | Frozen V1 64-byte framed record (`DATA_RECORD_FRAME_MAGIC_V1 = 17491`, `DATA_OBSERVATION_RECORD_BYTES_V1 = 64`, `DATA_RECORD_TAG_OBSERVATION_V1 = 1`, optional tag range `256..511`), `DataObservationKindV1` (1..9), `DataCollectionOpV1` (0..5), `DataMetricStateV1` (`Measured`, `NotMeasured`, `Unsupported`, `Dropped`, `Overflowed`), `DataObservationV1`, LE encode/decode, `data_record_frame_peek_v1`. | Frozen V1 64-byte layout and `DataObservationKindV1` ordinals 1..9 must stay intact. Allocate optional record tag **`260`** (`DATA_RECORD_TAG_POINTER_OBS_V1 = 260`) inside `256..511` for pointer-site observations so existing V1 readers cleanly frame-skip it. |
| 10 | `src/lib/common/trace/data/data_sprof_v1.spl` | 251 | `sprof-v2` minor extension (`ext;data_minor=1`), `data_field;`, `data_collection;`, `data_node;`, `data_opt;tag=<256..511>;...`, state-tagged metric tokens (`m:<u64>`, `n`, `u`, `d`, `o`), `data_sprof_load_v1` (caps at 65,536 records and 8 diagnostics). | Currently counts all `data_opt;tag=256..511` lines in `skipped_optional`. Add typed `data_opt;tag=260;...` encoder/decoder in an additive pointer-sprof module preserving `sprof-v2` + `ext;data_minor=1` compatibility and `Dropped`/`Overflowed` metric state survival. |
| 11 | `src/lib/nogc_sync_mut/trace/xray_data_profiling_v1.spl` | 90 | `XrayDataProfilingModeV1` (`Legacy`, `Never`, `Session`, `Always`), `XrayDataProfilingV1.from_aspect`, `initial()`, `after(adapter_state)`, `xray_merge_worker_drains_v1`, `xray_export_sprof_data_lines_v1`. | Wire pointer owners and prepared data sites into the same session lifecycle (`Session` starts OFF, activates only after successful start, stops on `request_stop`), plus cold site-map registry keyed by `(module_instance, executable_digest, code_generation, site_id)` for reload isolation. |
| 12 | `src/lib/nogc_sync_mut/ui/ui_scene_column_arena_v2.spl` | 267 | `UiSceneColumnArenaV2` preallocated flat `[u32]` front/back word stores, partition leases (`lease_partition`), zero-copy indexed writes (`write_word_value`), canonical dirty ranges, `front_generation`/`back_generation`, `commit_copy_bytes: u32` (must stay `0`). | Adopt optional per-widget metadata / hit-test side index behind an owner admitted at frame/generation swap (`new_snapshot`). Keep `DrawIR-v3` frozen and `commit_copy_bytes == 0`. Add stale widget handle rejection under queued input. |
| 13 | `src/lib/gc_async_mut/gpu/browser_engine/js/dom_bridge.spl` | 350 | `JsDomListener`, `JsDomBridge` wrapping `BeDomNode` + `DomIdentityIndex` + `DomNodeRoute(generation, node_id)`. Session-generation-qualified `node_for_route`, `set_text_content`, `set_style_prop`, selector queries. | Pilot sparse optional DOM attribute table on new document snapshots (`new_snapshot`). Bind script-visible wrappers to `(document_owner_incarnation, slot_generation)` so detached/closed wrappers expire cleanly and recycled IDs never alias new DOM objects. |
| 14 | `examples/09_embedded/simpleos_nvme_fw/fw/fw_pool.spl` | 293 | Fixed 16-slot `TaskPool` (`POOL_CAP = 16`), parallel arrays `gen`, `used`, `t_cid`, `t_lba`, ..., `acquire`/`valid`/`release`. `Handle(pool: 0, index: slot, generation: me.gen[slot])`. | `valid(h)` checks `h.index`, `used`, `gen`, **but ignores `h.pool`** (hardcodes `pool: 0` on acquire, never checks pool identity at cross-pool boundary). Add checked `pool_id` + `owner_incarnation`, saturation guard, and zero post-init allocation proof. |
| 15 | `src/app/buildrunner/task_database.spl` | 144 | `build_runner_task_identity_v1`, `build_runner_database_open_v1`, `mode`, `append`, `finish`, `collect` over `TaskRunnerJournalV1`. Immutable manifest context (`task-context/<id>.sdn`) bound by SHA-256. | Pilot per-run owner-private task lookup index selectable at creation (`next_instance`) while keeping durable journal keys and `TaskRunnerIdentityV1`/`TaskRunnerAttemptV1` codecs untouched; verify stale worker-attempt rejection. |

### 1.2 Carbon (`pro`-Model) Pre-Audit Observed P0 Baseline Defects (`26f79399576`)

A Carbon (`pro`-model) static pre-audit of `release/1.0.0` (`26f79399576`) recorded concrete, line-numbered P0 baseline defects that each implementation lane must remediate (or explicitly isolate behind additive V2 boundaries) and verify before Carbon sign-off:

| Lane | File & Line Anchor (`26f79399576`) | Observed P0 Baseline Defect | Required Remediation & Verification |
|---|---|---|---|
| **Lane 1** | `src/lib/nogc_sync_mut/mem/gen_arena.spl` (`L46-L140`) | `me get()` mutates `stale_count` and calls `_report_stale()` (no pure `fn get_frozen` / `get_readonly`); no `i64::MAX` / `max_generation` exhaustion check; `GenHandle` lacks `owner_id` and `owner_incarnation`; `free()` leaves stale payload value retained in `slots[idx]` instead of clearing it. | Add pure `fn get_frozen` / `get_readonly` (zero mutation, zero env/print); enforce `owner_id` + `owner_incarnation` + terminal slot exhaustion retirement (no wrap-around); clear payload slot on `free()`/`retire()` so retired values cannot leak or alias. |
| **Lane 2** | `src/compiler/00.common/data/data_policy_includes_v1.spl:92`<br>`src/compiler/35.semantics/perf/resolved_data_policy.spl:22-34,128-132`<br>`src/compiler/35.semantics/perf/data_policy_explain.spl:8-34`<br>`src/compiler/00.common/cache_contract/data_policy_cache_identity_v1.spl` | Hardcoded 2-variant `Layout`/`Collection` policy lists and `match` arms across includes/resolver/explain; `data_policy_cache_identity_v1.spl` uses un-length-prefixed `\n` hash concatenation (ambiguous delimiter injection) and omits empty-`snapshot_id`, `generation <= 0`, and mandatory capability validation. | Wire additive pointer-policy resolution & explain dispatch with explicit mixed V1 (`Layout`/`Collection`) + pointer SDN rule separation (legacy V1 rules stay isolated from pointer rules and V1-only configs remain unchanged); preserve frozen V1 cache functions untouched while enforcing length-prefixed canonical hashing (`len:value`), non-empty `snapshot_id`, `generation > 0`, and fail-closed `required_capabilities` admission in `data_policy_cache_identity_v2.spl`. |
| **Lane 3** | `src/compiler/00.common/data/representation_migration.spl:70-74,165-195` | `_has_incompatible_lease` checks only `lease.exclusive` and misses active physical address pins (`ScopedPhysicalPinV1` for FFI/GPU/DMA); `migration_commit_v1` (`L165-L195`) fails to re-verify `plan.proposal_epoch == coord.root.epoch` before atomic publish (allowing a stale staged plan to commit over an intervening epoch). | In `PtrMigrationCoordinatorV2` (and audited commit path), reject active physical pins (`physical_pin_blocks_relocation_v1`) + pending initializers in pre-flight and commit checks, and strictly re-verify `plan.proposal_epoch == coord.root.epoch` AND `owner_incarnation` AND `semantic_revision` at atomic publish. |
| **Lane 4** | `src/lib/common/trace/data/data_observation_sink_v1.spl:52-54`<br>`src/lib/nogc_sync_mut/src/collections/adaptive_trace_observation.spl:78-83`<br>`src/app/optimize/sprof_collection_profile.spl:797`<br>`src/lib/common/trace/data/data_observation_aggregator_v1.spl:320` | Three silent-`0` / `Dropped`-swallowing paths across sink (`record` returns `false` on non-`Measured` without propagating `Dropped`), adaptive trace observation, and `.sprof` profile consumer; aggregator (`L320`) hardcodes `representation_epoch: 0`. | Propagate `DataMetricStateV1.Dropped` and `Overflowed` end-to-end across sink, aggregator drain, tag-`260` `sprof-v2` export, and replay consumer (never coerce to `0` or silently discard); thread real `representation_epoch` and `code_generation` into emitted records. |
| **Lane 5** | `examples/09_embedded/simpleos_nvme_fw/fw/fw_pool.spl:64-192`<br>`examples/09_embedded/simpleos_nvme_fw/fw/hil.spl:45-63`<br>`src/lib/gc_async_mut/gpu/browser_engine/js/dom_bridge.spl:262-282` | `TaskPool` (`fw_pool.spl:64-192`) hardcodes `pool: 0` on acquire, ignores `h.pool` in `valid(h)`, checks `u == 0` without enforcing `u == 1`, lacks `FW_SAFE_I64_LIMIT` generation cap, and has inconsistent `counted_live()`; `hil.spl:45-63` skips `pool.valid(h)` before dereferencing; `dom_bridge.spl:262-282` mutates `_root` non-atomically before `_insert_child_subtree` completes. | Enforce checked `pool_id` + `owner_incarnation` + `u == 1` + `FW_SAFE_I64_LIMIT` generation exhaustion + exact `counted_live()` in `fw_pool.spl`; gate `hil.spl` on `pool.valid(h)`; make `dom_bridge.spl` child-insertion/index updates atomic so a failure cannot leave `_root` and `_identity_index` diverged. |

---

## 2. Detailed Technical Specifications (M0–M7)

All new types follow repo Simple coding rules: pure `.spl` modules, composition over inheritance, generics with `<>`, explicit `Result<T, text>` error paths, SDN as default configuration/manifest format (JSON only for explicit wire/evidence interop), and zero direct `rt_env_get`/`rt_process_run` outside owner facades.

### 2.1 M0 — Baseline Freeze, Fixture Pinning & Boundary Inventory

**Goal:** Establish immutable baseline measurements and verify current behavior on `26f79399576` before any behavioral change lands.

1. **Pinned Baseline Matrix (SDN manifest):** Record revision `26f79399576`, host triple, compiler binary SHA-256 (self-hosted `bin/release/<triple>/simple`), runtime mode (`interpreter`, `jit`, `aot-llvm`, `aot-cranelift`), and policy-off binary metrics (`empty_main`, `hello_world`, small multi-file build): startup time, compile/link/load time, output bytes, RSS/PSS, and dylib count.
2. **Legacy Placement & Diagnostic Verification:**
   - Run `test/01_unit/compiler/data/attribute_layouts_spec.spl`, `attribute_schema_v1_spec.spl`, `data_schema_resolver_spec.spl`, `representation_migration_spec.spl`, `test/02_integration/compiler/data/ast_attr_apply_spec.spl`, and `test/01_unit/lib/nogc_sync_mut/trace/xray_data_profiling_v1_spec.spl`.
   - Confirm `direct`, `column`, `array_index`, `sparse_hash` pass and `array_ptr`/`hash_ptr` emit the current `attr_pointer_unsupported_v1` diagnostic when pointer admission is OFF.
3. **Frozen Wire Boundary Ledger:** Explicitly freeze without mutation:
   - `EntityRef` (8B) / `EntityKey` (32B) in `entity_id.spl`
   - `DataSchemaSurfaceV1` / `DataPolicyKindV1` in `data_schema_contracts.spl`
   - `DataPolicyCacheIdentityV1` in `data_policy_cache_identity_v1.spl`
   - `DataObservationV1` (64B) in `data_observation_contracts.spl`
   - `DrawIR-v3` and `UiSceneColumnArenaV2` `commit_copy_bytes == 0` invariant
   - `TaskRunnerIdentityV1` / `TaskRunnerAttemptV1` durable codecs

---

### 2.2 M1 — Three-Version Identity, Stable Handles & Pointer Policy Contracts

#### 2.2.1 Three-Version Separation & Handle Representation

To prevent ABA aliasing, cross-pool confusion, and spurious hash invalidation across physical representation switches, **three orthogonal version counters** are strictly separated:

| Version Counter | Type | Incremented When | Included in Logical Handle Identity & Hash? | Effect on Existing Handles |
|---|---|---|---|---|
| `owner_incarnation` | `u64` (non-zero; monotonic per process/owner reset) | Owner pool is created, reset, or rotated after exhaustion | **YES** | Old handles fail with `RetiredOwner` or `WrongOwner` |
| `slot_generation` | `u32` (starts at `1`; `0` invalid; saturates at `max_generation`) | Slot is retired/freed for reuse | **YES** | Old copies of retired slot fail with `StaleSlot` even if backing is unchanged |
| `representation_epoch` | `u32` (starts at `1`) | Physical backing changes (e.g., `array_ptr` -> `hash_ptr`, compaction, rehash) | **NO** (never part of handle equality or hash!) | Live handles remain **valid** and preserve equal identity/hash across backing transitions |

**Read-only view & snapshot contracts:**
- `RevisionImmutable<T>`: retains `(root_ref, snapshot_epoch)` for its leased revision; reads always observe the leased revision even after the owner publishes `representation_epoch + 1`.
- `FrozenImmutable<T>`: sealed artifact; a new physical layout constructs a distinct sealed artifact with a fresh `ArtifactId`.
- Live read-only view: follows the current published root under the owner's synchronization rules and validates `(owner_incarnation, slot_generation)` without mutating owner diagnostics.

#### 2.2.2 Core Identity & Checked Pool Contracts (`src/lib/common/structural/identity/stable_handle_v1.spl` & `src/lib/nogc_sync_mut/mem/checked_gen_arena_v1.spl`)

```simple
pub const STABLE_HANDLE_CONTRACT_V1: i64 = 1
pub const SLOT_GEN_INITIAL_V1: u32 = 1
pub const SLOT_GEN_DEFAULT_MAX_V1: u32 = 4294967294u32   # u32::MAX - 1; u32::MAX reserved for EXHAUSTED sentinel
pub const SLOT_GEN_EXHAUSTED_V1: u32 = 4294967295u32

pub enum HandleRejectKindV1:
    Ok
    OutOfRange
    WrongOwner
    RetiredOwner
    StaleSlot
    SlotVacant
    GenerationExhausted
    UnauthorizedWrite
    ExpiredLease

pub enum ExhaustionPolicyV1:
    RetireSlotPermanently     # Default: slot never returns to free_list once generation hits max_generation
    RotateOwnerIncarnation    # Explicit opt-in: refuse alloc until owner performs full incarnation rotation

pub enum HandleAuthorityV1:
    ReadOnly
    ReadWrite

# Logical identity of a stable handle into a mutable/recyclable pool.
# Deliberately excludes `representation_epoch` so map keys and equality survive
# physical backing switches and rehashes.
pub struct StableHandleV1:
    owner_id: u32
    owner_incarnation: u64
    local_id: u32
    slot_generation: u32

# Explicit lookup result for read-only / frozen access (zero mutation on failure).
pub struct HandleLookupV1<T>:
    status: HandleRejectKindV1
    value: T?

# Pure identity equality & stable hash (independent of representation_epoch).
pub fn stable_handle_equal_v1(a: StableHandleV1, b: StableHandleV1) -> bool
pub fn stable_handle_hash_v1(h: StableHandleV1) -> u64
```

**Handle Exhaustion Policy & Frozen Lookup Rules:**
1. Every `CheckedGenArenaV1<T>` is initialized with `(owner_id: u32, owner_incarnation: u64, max_generation: u32, exhaustion_policy: ExhaustionPolicyV1)` plus `representation_epoch: u32` (initially `1`).
2. `max_generation` defaults to `SLOT_GEN_DEFAULT_MAX_V1` (`4294967294`), and constructors allow a bounded smaller value (e.g., `max_generation: 3`) exclusively for deterministic exhaustion qualification tests (`PTR-LIFE-01`).
3. On `retire(h)`:
   - Validate `owner_id`, `owner_incarnation`, bounds, `live[idx]`, and `gens[idx] == h.slot_generation`.
   - If `gens[idx] >= self.max_generation`: mark `gens[idx] = SLOT_GEN_EXHAUSTED_V1`, `live[idx] = false`, `exhausted_slots = exhausted_slots + 1`. Do **NOT** push `idx` onto `free_list` (permanent retirement). If `exhaustion_policy == RotateOwnerIncarnation`, set `rotation_required = true`.
   - Otherwise: `gens[idx] = gens[idx] + 1`, `live[idx] = false`, push `idx` onto `free_list`.
4. **Pure read-only lookup:** `fn get_readonly(h: StableHandleV1) -> HandleLookupV1<T>` is a `fn` (not `me`), mutates zero fields, reads zero environment variables, and never prints. Diagnostic counters (`stale_count`, `wrong_owner_count`, `exhausted_count`) are updated only by explicit `me` methods or an opt-in Spy observer sink.
5. **Owner reset / rotation:** `me reset()` increments `owner_incarnation` (never reuses a prior incarnation in the process), clears live slots, resets `representation_epoch` to `1`, and invalidates every previously issued `StableHandleV1` with `HandleRejectKindV1.RetiredOwner`.
6. **Authority separation:** Possessing a `StableHandleV1` value (a public tuple) grants **no write permission**. Writes require an owner receiver with `me` authority (`arena.set(h, v)`) or a checked `WriteCapabilityV1` minted by the owner.

#### 2.2.3 Pointer Policy & Unified Resolution Contracts (`src/compiler/00.common/data/pointer_policy_contracts_v1.spl` & `src/compiler/35.semantics/perf/resolved_pointer_policy_v1.spl`)

```simple
pub const POINTER_POLICY_CONTRACT_V1: i64 = 1
pub const POINTER_POLICY_DIGEST_DOMAIN_V1: text = "simple.pointer-policy/v1"
pub const SITE_PLAN_DIGEST_DOMAIN_V1: text = "simple.site-plan/v1"

pub enum PointerImplV1:
    Auto
    LocalIndex            # Append-only / scoped borrow within known owner
    LocalGenerational     # Single-owner recyclable slot: (local_id, slot_generation)
    SnapshotEntityRef     # Immutable revision: frozen EntityRef(object_slot, local_index) + lease
    GroupGenerational     # Cross-group mutable pool: StableHandleV1(owner_id, incarnation, local_id, slot_gen)
    DurableKey            # Persisted/transferred: EntityKey + capability mint on load
    ScopedPhysicalPin     # FFI/GPU/DMA scoped projection (blocks incompatible relocation)

pub enum PointerBackingFamilyV1:
    Direct                # embedded owner field
    Column                # dense node-ID array
    ArrayIndex            # compact side-array with node-held index
    ArrayPtr              # compact side-array with checked StableHandleV1
    SparseHash            # node-keyed sparse hash
    HashPtr               # hash key->handle or handle-backed slab with StableHandleV1

pub enum ApplicationModeV1:
    ReportOnly            # "report_only"
    NextBuild             # "next_build"
    NextInstance          # "next_instance"
    NewSnapshot           # "new_snapshot"
    ExclusiveLive         # "exclusive_live"
    SharedSafePoint       # "shared_safe_point"

pub struct PointerPolicyRuleV1:
    subject: text                      # exact site, owning type, module, or "*"
    specificity: DataRuleSpecificityV1 # ProjectDefault < Module < OwningType < ExactSite
    strength: DataRuleStrengthV1       # Pin | Hint
    pointer_impl: text                 # canonical token or "auto"
    application_mode: text             # ApplicationModeV1 token
    overridable: bool
    provenance: DataDeclProvenanceV1   # DataDeclOriginV1.Spl | DataDeclOriginV1.Sdn

pub struct ResolvedPointerPolicyV1:
    contract_version: i64
    site_id: text
    selected_impl: PointerImplV1
    allowed_impls: [PointerImplV1]
    application_mode: ApplicationModeV1
    hard_constraints: [text]           # sorted; ABI, ownership, pin, lifetime constraints
    profile_digest: text               # "" if no admitted profile consumed
    fallback_reason: text              # "" on nominal resolution; populated on stale/low-cov/wrong-target profile
    provenances: [DataDeclProvenanceV1]
    canonical_policy_digest: text      # SHA-256 over POINTER_POLICY_DIGEST_DOMAIN_V1 (excludes provenances!)

# Composite plan binding pointer + placement + AoS/SoA layout + collection algorithm.
pub struct ResolvedSitePlanV1:
    site_id: text
    schema_digest: text
    pointer_policy_digest: text
    attr_placement: AttrPlacementV1
    attr_layout: AttrLayoutV1
    collection_policy_digest: text
    application_mode: ApplicationModeV1
    target_triple: text
    backend_id: text
    representation_epoch: u32
    required_capabilities: [text]      # sorted, e.g. ["ptr.array_ptr.v1", "ptr.group_gen.v1"]
    plan_digest: text                  # SHA-256 over SITE_PLAN_DIGEST_DOMAIN_V1
```

**Deterministic Resolution Rules (identical for `@pointer_impl(...)` SPL tags and SDN `data_policy.rules`):**
1. **Safety/ABI intersection first:** Filter `allowed_impls` against owner constraints (mutability, external copyability, cross-group visibility, FFI/GPU pin requirements, backend support). Reject unsafe candidates (e.g., `LocalIndex` for a cross-group recyclable pool) *before* scoring.
2. **Hard pin agreement:** Collect all `DataRuleStrengthV1.Pin` rules matching the site across `ExactSite`, `OwningType`, `Module`, `ProjectDefault`. If two applicable hard pins disagree on `pointer_impl` or `application_mode`, fail closed with `DataSchemaErrorKindV1.PinConflict` citing both `DataDeclProvenanceV1` spans and eligible repairs.
3. **Hint specificity order:** If no hard pin binds, pick highest specificity (`ExactSite` > `OwningType` > `Module` > `ProjectDefault`); ties at the same specificity with distinct choices fail closed with `AmbiguousRule`.
4. **`auto` + profile ranking:** Only when resolved token is `"auto"` may an admitted `.sprof` profile rank remaining `allowed_impls`. If profile is absent, stale, low-coverage, wrong-target, or has `Dropped` critical counters, select the deterministic versioned default and record `fallback_reason`.
5. **Digest parity invariant:** `canonical_policy_digest` hashes `POINTER_POLICY_DIGEST_DOMAIN_V1`, `site_id`, `selected_impl`, sorted `allowed_impls`, `application_mode`, sorted `hard_constraints`, and `profile_digest` — deliberately **excluding** `provenances`. An SPL `@pointer_impl("group_generational")` pin and an equivalent SDN rule MUST produce byte-identical `canonical_policy_digest` and `plan_digest`.

---

### 2.3 M2 — First Static Vertical Slice (`array_ptr`, `hash_ptr` & AST Binary Expressions)

**Goal:** End-to-end execution of real AST expression attributes (`_AstExpr` binary expressions: `op`, `extra`, `s_val`, plus optional sparse analysis attribute) across `direct`, `column`, `array_index`, `sparse_hash`, and explicitly admitted handle-backed `array_ptr` and `hash_ptr`, plus grouped-row (`AttrGroupStoreV1`) checked handle access.

1. **Handle-Backed Attribute Stores (`src/compiler/00.common/data/stable_attr_store_v2.spl`):**
   - Preserves `AttributeStoreV1<T>` v1 behavior when pointer capability is not admitted (still fails fast with `attr_pointer_unsupported_v1`).
   - Provides `StableAttrStoreV2<T>` backed by `CheckedGenArenaV1<T>` for both `ArrayPointer` (`array_ptr`: node holds `StableHandleV1` pointing to compact arena slot) and `HashPointer` (`hash_ptr`: `Dict<i64, StableHandleV1>` node-to-handle map + `CheckedGenArenaV1<T>` value slab, supporting cached-handle direct resolution and full rehash/retirement safety).
   - Preserves presence distinct from valid zero values (`0`, `""`, `false`) via `live` mask + handle validation.
   - Supports `StableAttrGroupStoreV2` (AoS interleaved rows and SoA parallel columns) resolving `(group_handle, field_ordinal)` once per row while preserving neighboring field values and per-field presence.
2. **AST Switch Extension (`src/compiler/10.frontend/core/_AstExpr/expr_attr_switch.spl`):**
   - Keep default-OFF zero overhead (`expr_attr_extra_mode[0] == 0`, `expr_attr_int_route[0] == 0`).
   - Add mode codes `4` (`array_ptr`) and `5` (`hash_ptr`) behind explicit opt-in (`SIMPLE_NODE_ATTR_PTR_ADMIT=1` or SDN capability `ptr.handle_store.v1`) and pass-through round-trip self-check covering `i64` (including wide, negative, `3` nil-sentinel, and `0`), `text`, and `StableHandleV1` stale-copy rejection.
   - Emit `AttrExecutionReceiptV1(site_id, requested_placement, executed_placement, plan_digest, fallback_used, fallback_reason, engine_id, reads, writes, stale_rejections)` so qualification specs can verify the requested route actually executed and never silently fell back to `direct`.
3. **Frontend / HIR / Core Evaluator / MIR Interpreter Parity:**
   - Normalize `@attr_storage` + `@pointer_impl` and equivalent SDN rows to `ResolvedSitePlanV1`.
   - Maintain single-evaluation order for getters, RHS expressions, and nested assignments (`a.b = rhs`).
   - Verify canonical logical AST/HIR fingerprint parity between policy-off `direct` and admitted `column`/`array_index`/`sparse_hash`/`array_ptr`/`hash_ptr` routes.

---

### 2.4 M3 — Cache Key Partitioning (V1 Preserved + V2 Extension), Artifact/Loader Admission & Engines

#### 2.4.1 Cache Identity V1 Preservation & V2 Partitioning (`src/compiler/00.common/cache_contract/data_policy_cache_identity_v2.spl`)

Frozen `data_policy_cache_identity_v1.spl` (`DATA_POLICY_CACHE_CONTRACT_V1 = 1`) remains completely untouched for legacy readers/producers. Additive V2 introduces explicit dependency partitioning:

```simple
pub const DATA_POLICY_CACHE_CONTRACT_V2: i64 = 2
pub const DATA_POLICY_CACHE_DIGEST_DOMAIN_V2: text = "simple.data-cache/v2"

pub struct DataPolicyCacheIdentityV2:
    contract_version: i64
    # All V2 digest inputs use length-prefixed framing `lp(v) = "{v.len()}:{v}"` to prevent delimiter injection.
    # Layer 1 — Semantic HIR cache key (independent of physical layout/pointer/Spy)
    semantic_digest: text              # sha256("sem/v2|" + lp(schema_digest) + lp(export_surface_digest))
    # Layer 2 — Physical lowering / MIR / AOT / JIT key
    physical_digest: text              # sha256("phys/v2|" + lp(semantic_digest) + lp(layout_policy_digest) + lp(collection_policy_digest) + lp(pointer_policy_digest) + lp(layout_abi_version) + lp(target_triple) + lp(backend_id) + lp_list(sorted_capabilities))
    # Layer 3 — Profile-fact key (only consumed profile facts that can alter emitted bytes)
    profile_facts_digest: text         # sha256("prof/v2|" + lp(consumed_profile_digest))  ("" -> "0:")
    # Layer 4 — Instrumentation key (Spy session start/stop does NOT change this; only compile-time instrumentation mode does)
    instrumentation_digest: text       # sha256("instr/v2|" + lp(spy_instr_mode) + lp(abi_profile) + lp("{manifest_incarnation}"))
    # Combined physical+instrumented artifact key
    combined_cache_key: text           # sha256("key/v2|" + lp(semantic_digest) + lp(physical_digest) + lp(profile_facts_digest) + lp(instrumentation_digest))

pub struct DataPolicyArtifactScopeV2:
    contract_version: i64              # 1 (legacy V1) or 2 (V2)
    snapshot_id: text                  # MUST be non-empty (fail closed with "empty-snapshot-id")
    artifact_digest: text
    layout_abi_version: text
    required_capabilities: [text]      # sorted mandatory capability tokens
    rr_complete: bool
    corrupt: bool
    generation: i64                    # MUST be > 0 (fail closed with "non-positive-generation")
    endian_codec_id: text              # e.g. "le-v2"
    target_triple: text

pub struct DataCacheAdmissionV2:
    admitted: bool
    reason: text                       # "admitted" | "cache-version-mismatch" | "empty-snapshot-id" | "non-positive-generation" | "corrupt-artifact-rejected" | "incomplete-rr-requires-rebuild" | "wrong-snapshot-reference" | "cache-key-mismatch" | "replayed-generation-rejected" | "unknown-mandatory-capability:<cap>" | "abi-version-mismatch" | "target-codec-mismatch"
    owner_instance_id: i64
    minted_incarnation: u64            # Fresh process-local owner incarnation (never reused from serialized bytes)
    cache_key: text
```

**Partition & Loader Admission Invariants:**
1. **Logical cache preservation:** Changing `pointer_policy_digest` or `layout_policy_digest` while holding `schema_digest` and `export_surface_digest` fixed keeps `semantic_digest` **identical** (logical HIR cache hit), while changing `physical_digest` and `combined_cache_key` (physical MIR/object rebuild).
2. **Spy session invariance:** Starting or stopping a dynamic Spy trace session at runtime leaves `instrumentation_digest` and `combined_cache_key` unchanged; only changing compile-time instrumentation mode (`off` vs `prepared_dynamic` vs `always_on`) changes `instrumentation_digest`.
3. **Fail-closed capability check:** `data_policy_cache_admit_v2` takes `supported_capabilities: [text]`. Any element of `artifact.required_capabilities` absent from `supported_capabilities` fails closed **before activation** with `"unknown-mandatory-capability:<cap>"`.
4. **Legacy V1 interoperability:** If `artifact.contract_version == 1` and `required_capabilities` is empty, V2 delegates to `data_policy_cache_admit_v1` under original V1 admission rules.
5. **Fresh local authority on restore:** Reloading from cache/mmap verifies manifest bounds, endian/codec, target triple, and schema digest, resolves durable `EntityKey`s into the new owner, and mints a fresh process-local `minted_incarnation: u64`. Serialized raw pointers, old AST incarnations, or serialized mutation tokens are rejected.
6. **Code generation vs. data epoch separation:** SMF hot-swap (`hot_swap_pin.spl`) and `generation_sweeper.spl` track code generations independently from `representation_epoch`. Active JIT frames pinned to code generation `G` / data epoch `E` keep valid leases or deoptimize cleanly before any repeated side effect.

---

### 2.5 M4 — Dynamic Spy Extension (Optional Tag `260`) & Module-Generation Reload Isolation

#### 2.5.1 Optional Framed Record Tag `260` (`src/lib/common/trace/data/pointer_observation_v1.spl`)

Frozen `DataObservationV1` (tag `1`, 64 bytes) and `sprof-v2` (`ext;data_minor=1`) are preserved intact. Pointer-specific telemetry uses optional tag **`260`** (within the pre-reserved optional range `DATA_RECORD_TAG_OPTIONAL_MIN_V1 = 256` .. `DATA_RECORD_TAG_OPTIONAL_MAX_V1 = 511`):

```simple
pub const DATA_RECORD_TAG_POINTER_OBS_V1: i64 = 260
pub const POINTER_OBS_SCHEMA_V1: i64 = 1
pub const POINTER_OBS_RECORD_BYTES_V1: i64 = 80   # 8-byte common frame header + 72-byte payload

pub enum PointerObsKindV1:
    HandleResolve         # 1 — aux = same_group(0) | cross_group(1)
    HandleReject          # 2 — aux = HandleRejectKindV1 code
    SlotAlloc             # 3 — aux = allocated_slot_bytes
    SlotRetireReuse       # 4 — aux = reuse_generation_delta
    BackingTransition     # 5 — aux = transition_duration_us (emitted ONCE per owner switch; 0 synthetic field writes)
    PinBlockedSwitch      # 6 — aux = active_pin_count
    DeferredReclaim       # 7 — aux = reclaimed_bytes

pub struct PointerObservationV1:
    kind: PointerObsKindV1
    session_generation: u64
    module_instance: u64
    code_generation: u32          # distinct from representation_epoch; isolates module reloads
    site_id: u32
    schema_index: u32
    representation_epoch: u32
    count: DataMetricV1           # Measured | NotMeasured | Unsupported | Dropped | Overflowed
    aux: DataMetricV1
    peak_temp_bytes: DataMetricV1 # Measured on BackingTransition, NotMeasured otherwise
```

**Wire Layout (80 bytes, little-endian):**
- Bytes `0..7`: Standard V1 8-byte frame header (`magic = 17491`, `size = 80`, `tag = 260`, `version = 1`). Any legacy V1 reader calling `data_record_frame_peek_v1` sees `tag = 260` (`data_record_tag_is_optional_v1(260) == true`) and frame-skips 80 bytes without error.
- Bytes `8..15`: `session_generation: u64`
- Bytes `16..23`: `module_instance: u64`
- Bytes `24..27`: `code_generation: u32`
- Bytes `28..31`: `site_id: u32`
- Bytes `32..35`: `schema_index: u32`
- Bytes `36..39`: `representation_epoch: u32`
- Bytes `40..41`: `kind: u16` (1..7); Bytes `42`: `count.state: u8`; Bytes `43`: `aux.state: u8`; Bytes `44`: `peak_temp_bytes.state: u8`; Bytes `45..47`: reserved zero (must be `0`, fail closed if non-zero)
- Bytes `48..55`: `count.value: u64`
- Bytes `56..63`: `aux.value: u64`
- Bytes `64..71`: `peak_temp_bytes.value: u64`
- Bytes `72..79`: reserved zero (`0u64`, fail closed if non-zero)

**`sprof-v2` Text Codec Line Format (compatible with `ext;data_minor=1`):**
```text
data_opt;tag=260;ver=1;gen=<u64>;module=<u64>;cgen=<u32>;site=<u32>;schema=<u32>;epoch=<u32>;kind=<resolve|reject|alloc|retire|transition|pin_block|reclaim>;count=<m:N|n|u|d|o>;aux=<m:N|n|u|d|o>;peak=<m:N|n|u|d|o>
```
- Existing `data_sprof_load_v1` cleanly accepts and counts this line under `skipped_optional`.
- New `pointer_sprof_load_v1` parses both standard V1 `DataObservationV1` lines and tag-`260` `PointerObservationV1` lines, rejecting duplicate keys, out-of-range ordinals, non-zero values on non-`Measured` metric states, and enforcing `DATA_SPROF_MAX_RECORDS_V1`.
- **No PII / raw addresses / payload values** ever enter `PointerObservationV1`.

#### 2.5.2 Cold Site-Map Registry & Module-Generation Reload Isolation (`src/lib/nogc_sync_mut/trace/pointer_spy_registry_v1.spl`)

```simple
pub struct PointerSiteMapEntryV1:
    module_instance: u64
    executable_digest: text
    code_generation: u32
    site_id: u32
    logical_site: text
    schema_digest: text
    target_triple: text
    provider_caps: [text]
    retired: bool
    in_flight_readers: i64
```

**Lifecycle & Reload Isolation Invariants:**
1. **Static-off zero dependency:** Binaries built with `TraceInstrumentationV1.Off` omit `pointer_spy_registry_v1` from their entry closure; `data-site` capability reports unavailable while policy resolution continues normally.
2. **Dynamic start/stop gating:** Under `XrayDataProfilingModeV1.Session`, owners start with `profiling_enabled = false`. Operations before `start()` and after `request_stop()` emit **zero** records. Mid-session owners adopt the active `session_generation` only *after* their `PointerSiteMapEntryV1` registration succeeds.
3. **Bounded ring & explicit loss:** Per-worker capture rings have fixed capacity `max_records`. On overflow, the ring records an explicit `DataMetricStateV1.Dropped` summary record that survives drain, merge (`xray_merge_worker_drains_v1`), export (`data_opt;tag=260`), and import (`pointer_sprof_load_v1`).
4. **Module reload isolation:** On hot-unload/reload:
   - Step A: Disable new record production for old `(module_instance, old_code_generation)`.
   - Step B: Drain in-flight records against the old `PointerSiteMapEntryV1`.
   - Step C: Retire old map entry once `in_flight_readers == 0`.
   - Step D: Register replacement module with `new_code_generation > old_code_generation`. Even if the replacement reuses numeric `site_id`, replay filters require exact `(logical_site, schema_digest, target_triple, code_generation)` match — old events from `old_code_generation` can **never** tune the reloaded instance.
5. **Callback purity:** Spy callbacks only increment bounded numeric counters/ring slots. They never trigger migrations; switch decisions execute strictly on the owner control path at the configured `ApplicationModeV1` boundary.

---

### 2.6 M5 — Consumer Rollout Boundaries

Each consumer qualifies independently with its own semantic oracle and performance/memory budget:

| Consumer | Owned Anchor | First Pilot Site | Application Mode | Preservation & Rollout Boundary |
|---|---|---|---|---|
| **Compiler AST/HIR/MIR** | `src/compiler/10.frontend/core/_AstExpr/expr_attr_switch.spl` | Binary expression `op`, `extra`, `s_val` + sparse analysis attribute | `next_build` -> `new_snapshot` | Canonical AST/HIR fingerprint identical; single evaluation order; reset/restore invalidates ready handles. |
| **GUI Scene & WM** | `src/lib/nogc_sync_mut/ui/ui_scene_column_arena_v2.spl` | Optional per-widget metadata & hit-test side index behind scene owner | `new_snapshot` (at frame/generation swap) | Frozen `DrawIR-v3` untouched; `commit_copy_bytes == 0` strictly preserved; front-frame reader retains generation until present; queued input for recycled widget handle rejected cleanly. |
| **Browser DOM & Script Bridge** | `src/lib/gc_async_mut/gpu/browser_engine/js/dom_bridge.spl` | Sparse optional DOM attribute table on new document snapshots | `new_snapshot` | Script-visible object identity and `JsDomListener` registrations anchored to document owner incarnation; GPU column arena translation stays at existing publish boundary; detached/closed wrappers expire cleanly and never alias recycled IDs. |
| **Embedded NVMe Firmware** | `examples/09_embedded/simpleos_nvme_fw/fw/fw_pool.spl` | Bounded `TaskPool` (`POOL_CAP = 16`) cross-pool validated handle | `next_build` (static fixed-pool) | Validate `pool_id` + `owner_incarnation` + `slot` + `gen` at cross-pool boundaries; zero post-init allocations; DMA buffers/registers/barriers untouched; host sim, QEMU, and board rows reported separately. |
| **BuildRunner Service** | `src/app/buildrunner/task_database.spl` | Per-run owner-private task lookup index | `next_instance` (selected at run open) | Durable journal keys (`TaskRunnerIdentityV1`, `TaskRunnerAttemptV1`) and manifest context SHA-256 binding untouched; stale worker attempt delivery rejected with exact terminal state parity. |

---

### 2.7 M6 & M7 — Transactional Live Migration (`ExclusiveLive` & `SharedSafePoint`)

#### 2.7.1 Extended Transactional Coordinator (`src/compiler/00.common/data/ptr_migration_coordinator_v2.spl`)

Builds directly on `MigrationCoordinatorV1` (`representation_migration.spl`) and `HysteresisPolicyV1` (`adaptation_hysteresis.spl`):

```simple
pub enum PinBlockReasonV1:
    None
    ExclusiveLeaseActive
    PhysicalAddressPinActive      # FFI / GPU / DMA scoped physical projection active
    PendingInitializerActive      # NodeConstructionStateV1.Pending unresolved
    PeakMemoryBudgetExceeded      # old + new + temp_index + pinned_readers > budget
    HysteresisBlocked             # min_samples / cooldown / min_gain_bps / window budget
    MaxRetainedReadersExceeded    # M7 reader retention cap exceeded

pub struct MigrationBudgetV2:
    max_peak_bytes: i64
    max_retained_epochs: i64
    max_pause_us: i64
    min_remaining_ops: i64
    amortization_margin_bps: i64  # e.g. 1500 = 15% safety margin

pub struct PointerRootDescriptorV2:
    owner_id: u32
    owner_incarnation: u64
    semantic_revision: u64        # bumped ONLY on semantic edits, NEVER on pure layout conversion
    representation_epoch: u32     # bumped +1 on every published physical conversion
    backing: PointerBackingFamilyV1
    plan_digest: text
    element_count: i64
    content_checksum: i64
    live_bytes: i64

pub struct TransitionReceiptV2:
    owner_id: u32
    owner_incarnation: u64
    old_epoch: u32
    new_epoch: u32
    semantic_revision: u64        # unchanged across pure physical conversion
    old_backing: PointerBackingFamilyV1
    new_backing: PointerBackingFamilyV1
    old_plan_digest: text
    new_plan_digest: text
    migrated_elements: i64
    peak_temp_bytes: i64
    synthetic_setter_calls: i64   # MUST be 0
    outcome: text                 # "committed" | "aborted:<reason>" | "refused:<reason>"
```

#### 2.7.2 Seven-Step Transactional Protocol & Pre/Post-Publish Invariants

1. **Snapshot & Economics Gate:** Capture expected `(owner_incarnation, representation_epoch, semantic_revision, authority)`. Evaluate `hysteresis_evaluate_v1` and migration economics:
   - `remaining_ops * conservative_saving_per_op >= (build_cost + validate_cost + publish_cost + retire_cost + ongoing_resolver_overhead) * (1 + margin)`
   - Peak memory inequality: `old_bytes + candidate_bytes + temp_index_bytes + pinned_reader_bytes <= budget.max_peak_bytes`
2. **Pre-Flight Pin & Lease Check:** Refuse with explicit `PinBlockReasonV1` if any `ScopedPhysicalPin` (FFI/GPU/DMA), incompatible exclusive lease, `Pending` node initializer, or unsupported move-only drop obligation is active.
3. **Quiesce / Write-Log Gate:**
   - **M6 (`ExclusiveLive`):** Requires exclusive owner mutation authority; external aliases must share the owner's compatible resolver semantics.
   - **M7 (`SharedSafePoint`):** Quiesce writers or record into a bounded replayable write log while epoch-`E` readers remain served from the immutable old root. Refuse if retained old epochs reach `max_retained_epochs`.
4. **Side-Build Candidate:** Allocate and populate the candidate backing (`array_ptr` <-> `hash_ptr` <-> eligible `direct`/`column`) off to the side. For move-only payloads, reserve all fallible capacity *before* any final infallible move. **Invariant:** Pure layout conversion calls **zero** user setters, fires **zero** change notifications, and replays **zero** event handlers (`synthetic_setter_calls == 0`).
5. **Independent Validation:** Verify exact element count, logical ID set, value/presence parity (preserving zero vs. absent), key equality/order, DAG/tree parent-child topology, and external handle resolution parity. Any mismatch aborts cleanly (`MigrationStageV1.Aborted`).
6. **Atomic Publication & Single Receipt:** Compare-and-publish `(new_root, new_plan_digest, representation_epoch + 1)` against expected `(owner_incarnation, representation_epoch, semantic_revision)`. Keep `semantic_revision` unchanged. Emit exactly **one** `TransitionReceiptV2` (and one tag-`260` `BackingTransition` Spy event if active).
7. **Pre- vs. Post-Publish Failure Semantics & Deferred Retirement:**
   - **Pre-publish failure** (OOM, cancellation, validation mismatch, stale proposal): free staged candidate; old root continues serving reads and writes at unchanged `representation_epoch`.
   - **Post-publish recovery:** Blind rollback to `E` is **forbidden** (`post-publication-blind-rollback-forbidden`) because committed post-publish writes on `E+1` would be lost. Recovery executes a new validated forward transition `E+1 -> E+2` preserving committed writes.
   - **Deferred retirement:** If readers hold leases on `E`, append `E` to `pending_retirement_epochs`; reclaim and destroy old backing **exactly once** when the final lease on `E` releases.

---

## 3. Performance Qualification, Promotion Gates & Build Footprint

### 3.1 Statistical Measurement Protocol
- **Comparison set:** Policy-unset baseline, specialized `direct` lower-bound control, `column`, `array_index`, `sparse_hash`, `array_ptr` (checked generational pool), `hash_ptr`, grouped AoS/SoA, and `auto` (pinned, report-only, profile-applied). Always include builtin `Dict` control at hot sites (calibrated against the recorded 16–29 ns/op native Dict vs. 742–1,207 ns/op adaptive hash gap).
- **Experimental controls:** Pin git SHA (`26f79399576`+), binary SHA-256, backend, target, CPU governor, dataset seed, worker count, cache policy, and provider. Separate cold startup from warm JIT/steady-state rows.
- **Paired trials:** Randomized A/B order, **≥ 10 independent pairs**, reporting median paired ratio and **95% bootstrap confidence interval**. If the 95% CI crosses the gate boundary, mark `INCONCLUSIVE` (never promote).
- **Memory & footprint accounting:** Separate live payload bytes, handle array padding, descriptor/index overhead, and peak simultaneous `(old + candidate + retained)` bytes. Report Linux PSS/cgroup peak separately from Windows working set.
- **Build & closure gates:** Measure `empty_main`, `hello_world`, and small multi-file cold/warm builds via the slim-bootstrap closure tooling (`build-phase3-phase4.shs`): start-to-first-action, compile/link/load time, binary size, mapped vs. resident bytes, dylib count, and static initializer count.

### 3.2 Initial Promotion Gates

| Gate Category | Metric | Required Threshold | Failure Action |
|---|---|---|---|
| **Static-off overhead** | Upper 95% CI paired wall-time ratio vs. baseline (unaffected workloads) | `<= 1.02` (≤ +2%) | Block merge |
| **Prepared / Spy-inactive overhead** | Upper 95% CI paired wall-time ratio vs. baseline | `<= 1.02` (≤ +2%) | Block merge |
| **Default flip (speed win)** | Median paired elapsed-time reduction backed by 95% CI + semantic parity | `>= 5%` faster | Keep opt-in |
| **Default flip (memory win)** | Peak memory reduction backed by 95% CI + wall-time guard | `>= 10%` lower peak AND wall-time ratio `<= 1.02` | Keep opt-in |
| **GUI direct writer** | `UiSceneColumnArenaV2.commit_copy_bytes` | `== 0` | Hard fail |
| **Firmware fixed-pool** | Post-initialization allocation delta | `== 0` | Hard fail |
| **Spy active capture** | CPU overhead and ring-drop rate | Within declared workload budget; `Dropped` explicitly surfaced | Block PGO admission |
| **Static-off symbol closure** | Presence of Spy/profile/converter cold helpers in policy-off binary | Absent (0 symbols) | Block M3 exit |

---

## 4. Fault Calibration Matrix

Every critical oracle must be calibrated with an explicit injected-fault negative control (run in a private qualification check, observed RED for the exact intended assertion, restored, and rerun GREEN with both receipts archived):

| Calibration ID | Linked SSpec | Injected Fault / Negative Control | Expected Failing Assertion | Must Never Pass Silently |
|---|---|---|---|---|
| `FC-01` | `PTR-LIFE-01` | Disable `slot_generation` comparison in isolated test build | `retired_access == "stale"` turns RED | Stale copy reading replacement value `99` |
| `FC-02` | `PTR-LIFE-01` | Pass handle from Pool B with identical `(local_id=0, slot_gen=1)` to Pool A | `HandleRejectKindV1.WrongOwner` assertion | Cross-pool numeric collision |
| `FC-03` | `PTR-LIFE-01` | Inject `max_generation = 2` and retire/reuse slot twice | `GenerationExhausted` & slot excluded from `free_list` | Wrap-around reusing gen `1` |
| `FC-04` | `PTR-SWITCH-01` | Drop one row or swap two logical IDs during test conversion | Pre-publish validation returns `element-transfer-invariant-mismatch` | Corrupted root published |
| `FC-05` | `PTR-SWITCH-01` | Request switch while holding `ScopedPhysicalPin` | Refusal with `PinBlockReasonV1.PhysicalAddressPinActive` | Relocating pinned buffer |
| `FC-06` | `PTR-TX-01` | Inject OOM / cancel immediately before publish; separately attempt rollback after commit | Pre-publish keeps old epoch `E`; post-publish returns `post-publication-blind-rollback-forbidden` | Lost post-publish write |
| `FC-07` | `PTR-CACHE-01` | Inject unknown mandatory capability `"ptr.future_cap.v9"` or truncated manifest section | `data_policy_cache_admit_v2` returns `admitted == false` before activation | Silent capability ignore |
| `FC-08` | `PTR-SPY-01` | Overflow bounded ring (`cap = 2`) with 5 events; reload module with reused `site_id` | `DataMetricStateV1.Dropped` survives `.sprof` round-trip; old `code_generation` rejected | Silent drop (`0`) or cross-generation tuning |
| `FC-09` | `PTR-PERF-01` | Disable candidate path (missing provider / zero-sample control) | Plan receipt changes / zero-sample lane marked `BLOCKED`, never `PASS` | Silent fallback masquerading as speedup |
| `FC-10` | `PTR-GUI-01` / `PTR-FW-01` / `PTR-BUILD-01` | Deliver stale queued widget event / stale NVMe completion / stale worker attempt after reuse | Exact stale rejection; replacement state untouched | Event/completion aliasing new owner |

---

## 5. Qualification Ledger (All 16 SSpec IDs)

Status vocabulary: `PROPOSED` (planned here) · `AUTHORED_UNRUN` (executable spec committed) · `OBSERVED_FAILURE` (real red run) · `EXECUTED_PASS` (verified receipt on target lane) · `UNAVAILABLE` (missing target/board) · `EXCLUDED_BY_CONTRACT` (explicitly out-of-scope lane).

| SSpec ID | Milestone | Owner Lane | Target Executable Test Path | Production Action & Independent Oracle | Adverse Control / Distinguishing Check | Current Status |
|---|---|---|---|---|---|---|
| `PTR-POLICY-01` | M1–M2 | Lane 2 / Lane 6 | `test/01_unit/compiler/data/resolved_pointer_policy_spec.spl` | Compile/resolve `@node_tree` + `@pointer_impl` tag vs. equivalent SDN pin across site/type/module/project scopes (preserving mixed V1 + pointer SDN rule separation); verify identical `canonical_policy_digest` & `plan_digest`, execute accessors, verify receipt. | Conflicting hard pins fail closed with `PinConflict` before materialization; stale/low-cov/wrong-target profile falls back to deterministic default with `fallback_reason`. | `PROPOSED` |
| `PTR-LIFE-01` | M1 | Lane 1 / Lane 6 | `test/01_unit/lib/nogc_sync_mut/mem/gen_arena_hardened_spec.spl`<br>`test/01_unit/lib/common/structural/identity/stable_handle_v1_spec.spl` | Two distinct pools with identical first `(slot=0, gen=1)`; test growth, reset (`owner_incarnation` bump), group reuse, and generation exhaustion; verify foreign/stale rejection and unaffected value integrity. | Wrong-owner numeric-collision handle rejected with `WrongOwner`; injected small `max_generation` triggers permanent slot retirement; `get_frozen`/`get_readonly` mutates zero state. | `PROPOSED` |
| `PTR-SWITCH-01` | M2, M6 | Lane 3 / Lane 6 | `test/01_unit/compiler/data/stable_attr_store_v2_spec.spl` | Read, write, presence, clear, retire across `direct`, `column`, `array_index`, `sparse_hash`, `array_ptr`, `hash_ptr`; run actual mutable conversions vs. independent map oracle; validate AoS/SoA group rows & neighbors. | Deliberately drop a row or swap two IDs in test conversion (`FC-04`); switch while holding `ScopedPhysicalPinV1` yields reasoned refusal (`FC-05`). | `PROPOSED` |
| `PTR-TX-01` | M6 | Lane 3 / Lane 6 | `test/01_unit/compiler/data/stable_attr_store_v2_spec.spl` | Inject OOM and cancellation immediately before publish (assert unchanged root/epoch/contents); after publish, write through live handle while pinned revision reads old value. | Bound old-root retention and verify exact-once reclamation on final lease release; force competing writer, stale-epoch commit refusal, and post-publish rollback refusal (`FC-06`). | `PROPOSED` |
| `PTR-ENGINE-01` | M2–M3 | Lane 3 / Lane 6 | `test/03_system/compiler/data/adaptive_storage_stable_pointers_acceptance_spec.spl` | Run fixed binary-expression & handle-pool fixture across interpreter, JIT, and AOT (LLVM/Cranelift); assert exact observable values, diagnostics, and canonical logical IR parity. | Force backend refusal or fallback path; explicit placement lane rejects or surfaces fallback distinctly in execution receipt with backend ID & binary digest. | `PROPOSED` |
| `PTR-LOAD-01` | M3 | Lane 2 / Lane 6 | `test/01_unit/compiler/cache/data_policy_cache_identity_v2_spec.spl`<br>`test/02_integration/compiler/loader/ptr_artifact_reload_spec.spl` | Save artifact in Process 1, reload in Process 2, resolve durable `EntityKey`s into new owner with fresh `minted_incarnation`; hot-load new module generation while old revision stays leased. | Mutate schema/codec/ABI/target or truncate section; verify clean fail-closed rejection before activation, active root preserved, fresh local authority minted on valid reload. | `PROPOSED` |
| `PTR-SPY-01` | M4 | Lane 4 / Lane 6 | `test/01_unit/lib/common/trace/data/pointer_observation_v1_spec.spl` | Create pool under `Session` mode; run 3 reads inactive, 2 active, 4 post-stop; lossless un-sampled reader observes exact count `2` with matching `(site_id, session_generation, code_generation)` on tag `260`. | Restart session, reload module with reused `site_id`, overflow bounded capture ring (`Dropped` survives `.sprof`), and assert backing switch emits 1 transition & 0 synthetic field writes (`FC-08`). | `PROPOSED` |
| `PTR-GUI-01` | M5 | Lane 5 / Lane 6 | `test/02_integration/compiler/data/consumer_pointer_hardening_spec.spl` | Drive real input adapter to focus/activate nested control across scrolling animation & backing switch; assert target/focus ID, single callback, geometry/clip selectors, and `commit_copy_bytes == 0`. | Delete and recycle widget under queued input; stale event never reaches replacement widget (`FC-10`); software pixel check only on named renderer/viewport/font/scale. | `PROPOSED` |
| `PTR-WEB-01` | M5 | Lane 5 / Lane 6 | `test/02_integration/compiler/data/consumer_pointer_hardening_spec.spl` | Mutate, detach, and reinsert DOM nodes across `JsDomBridge` with atomic child-insert and sparse optional attribute store on new snapshot; verify object identity, document order, event target, and layout tree. | Navigate or close document while retaining wrapper; assert expired-wrapper rejection, unchanged old snapshot, and zero aliasing on recycled node IDs. | `PROPOSED` |
| `PTR-FW-01` | M5 | Lane 5 / Lane 6 | `test/01_unit/examples/nvme_fw_pool_hardened_spec.spl` | Saturate 16-slot `TaskPool`, queue handle, retire and reuse slot, deliver stale completion; assert exact status, completion count, cross-pool rejection (`h.pool` + `u == 1` + `FW_SAFE_I64_LIMIT`), `hil.spl` `pool.valid(h)` gate, and intact replacement task. | Verify post-init allocation delta `== 0` on instrumented build (`FC-10`); keep host simulation, QEMU, and board evidence as distinct rows. | `PROPOSED` |
| `PTR-PERF-01` | M2–M6 | Lane 4 / Lane 6 | `test/05_perf/compiler/data/ptr_adaptive_storage_perf_spec.spl` | Paired randomized A/B (`>= 10` pairs) comparing baseline, `direct`, `array_ptr`, `hash_ptr`, and adaptive mode; record correctness hashes, plan receipts, 95% bootstrap CI, and peak memory. | Disable candidate path (`FC-09`); receipt must change; invalid/reordered/missing samples or skipped ops invalidate comparison. | `PROPOSED` |
| `PTR-MODEL-01` | M1, M6 | Lane 3 / Lane 6 | `test/02_integration/compiler/data/ptr_state_machine_oracle_spec.spl` | Deterministic command sequences over `alloc`, `alias`, `get`, `set`, `remove`, `reuse`, `grow`, `rehash`, `switch`, `snapshot`, `reset`, `restore` checked after every step against independent monotonic-ID map oracle. | Persist any failing seed and minimized command sequence as permanent regression SSpec; verify zero divergence across all live/stale/presence/snapshot states. | `PROPOSED` |
| `PTR-RACE-01` | M7 | Lane 3 / Lane 6 | `test/02_integration/compiler/data/ptr_safepoint_race_spec.spl` | Deterministic scheduler interleavings: reader A on epoch `E`, exclusive writer staging, competing writer, captured callback, publish `E+1`, release in all orders; repeat with real threads on supported atomics targets. | Verify exact-once retire/drop count and time/memory-bounded refusal when reader stays pinned beyond `max_retained_epochs`. | `PROPOSED` |
| `PTR-CACHE-01` | M3 | Lane 2 / Lane 6 | `test/01_unit/compiler/cache/data_policy_cache_identity_v2_spec.spl` | Fresh-process builds of two callers with identical logical schema and different physical pointer plans; assert `semantic_digest` reuse, `physical_digest` miss, legacy V1 compat, and live JIT frame epoch safety. | Inject unknown mandatory capability bit (`FC-07`), empty `snapshot_id`, `generation <= 0`, truncated section, and replayed generation; assert fail-closed rejection and exact recorded cache keys. | `PROPOSED` |
| `PTR-API-01` | M1–M2 | Lane 1 (handle/arena) + Lane 3 (store/switch) — disjoint files | **Lane 1:** `test/01_unit/lib/nogc_sync_mut/mem/gen_arena_hardened_spec.spl`, `test/01_unit/lib/common/structural/identity/stable_handle_v1_spec.spl`<br>**Lane 3:** `test/01_unit/compiler/data/stable_attr_store_v2_spec.spl`, `test/02_integration/compiler/data/ptr_state_machine_oracle_spec.spl` | **Lane 1:** handle/arena zero-vs-absent, payload clearing on `free()`, epoch-invariant equality/hash. **Lane 3:** store-level handle-as-`Dict`-key across live backing switch, zero/empty vs. absent, zero synthetic setters, move-only drop counts & GC/no-GC ownership. | Verify handle hash/equality invariance across `representation_epoch` bumps; test GC and no-GC payload owners separately with exact deallocation count. | `PROPOSED` |
| `PTR-BUILD-01` | M5 | Lane 5 / Lane 6 | `test/02_integration/compiler/data/consumer_pointer_hardening_spec.spl` | Execute multi-worker build graph under two owner-private index policies, restart from journal, and forcibly deliver stale prior-attempt worker result; compare outputs & terminal states to oracle. | Prove zero cross-context policy contamination and rejection of surviving old worker attempt authority (`FC-10`). | `PROPOSED` |

---

## 6. Milestone Exit & Verification Checklist

Before any milestone PR is marked ready for merge:
1. Run `sh scripts/audit/direct-env-runtime-guard.shs --working` and `--staged` (zero new direct `rt_env_get` / `rt_process_run` outside owner facades).
2. Verify `find doc/06_spec -name '*_spec.spl' | wc -l` outputs `0` (generated manuals only in `doc/06_spec`, executable specs under `test/`).
3. Run required compiler/lib checks (`bin/simple check src/compiler`, `bin/simple check src/lib`) and every lane's executable SSpec suite without stubs (`pass_todo`, `expect(true).to_equal(true)`).
4. Record honest execution receipts (commit SHA, binary digest, executed plan receipt, backend/target, assertion counts) in the Qualification Ledger; never claim a pass on an unrun or fallback lane.
5. Pass mandatory Carbon (`pro`-model) final review with zero unresolved P0/P1 findings.
