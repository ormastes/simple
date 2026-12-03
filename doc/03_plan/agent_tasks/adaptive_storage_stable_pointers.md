# Adaptive Storage and Stable Pointers — Parallel Agent Task Breakdown

**Architecture Spec:** `doc/05_design/compiler/data/adaptive_storage_stable_pointers_2026-12-03.md`  
**Detail Engineering Plan:** `doc/03_plan/compiler/data/adaptive_storage_stable_pointers_detail_plan_2026-12-03.md`  
**Modern SSpec Test Plan:** `doc/03_plan/sys_test/adaptive_storage_stable_pointers.md`  
**Target Integration Branch:** `release/1.0.0` (rebased from `26f79399576`)  
**Merge Owner:** Parent Coordinator / Primary Integration Agent  
**Final Reviewer Gate:** Mandatory **Carbon (`pro`-model)** detail review per lane before any branch is pushed, PR-readied, or merged.

---

## 1. Execution Governance & Worktree Discipline

1. **Isolated `share` worktrees:** Every lane runs in its own isolated `share` git worktree on a dedicated `work/ptr-*` branch cut from `release/1.0.0` (`26f79399576` or the latest merged upstream contract SHA). No lane ever modifies `/home/yoon/dev/simple` directly or pushes to `main`/`release/*`.
2. **Disjoint file ownership:** Each file path has **exactly one** owning lane. Cross-lane dependencies are consumed strictly through the frozen shared interface contracts in §3; any needed change to another lane's contract is escalated to the Merge Owner rather than edited across boundaries.
3. **Sidecar policy:** Lower-model sidecars (`N/A` for core safety/tx/identity proofs; optional read-only inventory/boilerplate helpers only) may **never** approve done marks, exclusions, generated manuals, or Carbon review gates. Every lane output requires its designated Carbon (`pro`-model) reviewer sign-off.
4. **Honest qualification:** Authoring a spec sets status `AUTHORED_UNRUN`; only real execution receipts on the target engine/backend advance a row to `EXECUTED_PASS`. Placeholder passes (`pass_todo`, `expect(true).to_equal(true)`, empty bodies) are P0 rejection defects.
5. **Layout & runtime hygiene:** Every lane must verify `find doc/06_spec -name '*_spec.spl' | wc -l` == `0` and pass `sh scripts/audit/direct-env-runtime-guard.shs --working` / `--staged` before handoff.

---

## 2. Parallel Lanes (Lanes 0–6) & Disjoint File Ownership Matrix

| Lane | Work Branch | Milestones | Scope Summary | Disjoint Owned Paths (Write Authority) | Read-Only Dependencies | Assigned Carbon (`pro`) Reviewer |
|---|---|---|---|---|---|---|
| **Lane 0** | `work/ptr-docs-detail-plan` | M0 | Architecture copy, M0–M7 detail plan, Modern SSpec test plan, agent task breakdown, frozen shared interfaces | `doc/05_design/compiler/data/adaptive_storage_stable_pointers_2026-12-03.md`<br>`doc/03_plan/compiler/data/adaptive_storage_stable_pointers_detail_plan_2026-12-03.md`<br>`doc/03_plan/agent_tasks/adaptive_storage_stable_pointers.md`<br>`doc/03_plan/sys_test/adaptive_storage_stable_pointers.md` | All 15 baseline anchors in `26f79399576` | **Carbon-Arch-Plan (`pro`)** |
| **Lane 1** | `work/ptr-m1-identity-safety` | M0–M1 | Three-version `StableHandleV1`, `ScopedPhysicalPinV1` / `physical_pin_blocks_relocation_v1`, `CheckedGenArenaV1<T>` + `GenArena<T>` hardening (pure `get_frozen`/`get_readonly`, payload clearing, generation exhaustion retirement, epoch-invariant equality/hash); owns `PTR-LIFE-01` + handle/arena portion of `PTR-API-01` | `src/lib/common/structural/identity/stable_handle_v1.spl`<br>`src/lib/nogc_sync_mut/mem/checked_gen_arena_v1.spl`<br>`src/lib/nogc_sync_mut/mem/gen_arena.spl` (additive read-only/exhaustion/payload-clear bridge; preserves existing API)<br>`test/01_unit/lib/nogc_sync_mut/mem/gen_arena_hardened_spec.spl`<br>`test/01_unit/lib/common/structural/identity/stable_handle_v1_spec.spl` | `src/lib/common/structural/identity/entity_id.spl` (FROZEN v1 — read-only!) | **Carbon-Identity-Safety (`pro`)** |
| **Lane 2** | `work/ptr-m1-m3-policy-cache` | M1, M3 | `PointerPolicyRuleV1`, `ResolvedPointerPolicyV1`, `ResolvedSitePlanV1`, SPL vs. SDN canonical digest parity, mixed V1 (`Layout`/`Collection`) + pointer SDN rule separation, fail-closed `PinConflict`/profile rejection, `DataPolicyCacheIdentityV2` & unknown-capability fail-closed loader admission | `src/compiler/00.common/data/pointer_policy_contracts_v1.spl`<br>`src/compiler/00.common/data/data_policy_includes_v1.spl`<br>`src/compiler/35.semantics/perf/resolved_pointer_policy_v1.spl`<br>`src/compiler/35.semantics/perf/resolved_data_policy.spl`<br>`src/compiler/35.semantics/perf/data_policy_explain.spl`<br>`src/compiler/00.common/cache_contract/data_policy_cache_identity_v2.spl`<br>`test/01_unit/compiler/data/resolved_pointer_policy_spec.spl`<br>`test/01_unit/compiler/cache/data_policy_cache_identity_v2_spec.spl`<br>`test/02_integration/compiler/loader/ptr_artifact_reload_spec.spl` | `src/compiler/00.common/data/data_schema_contracts.spl` (FROZEN v1)<br>`src/compiler/00.common/cache_contract/data_policy_cache_identity_v1.spl` (FROZEN v1)<br>`src/compiler/35.semantics/perf/resolved_collection_policy.spl` | **Carbon-Policy-Cache (`pro`)** |
| **Lane 3** | `work/ptr-m2-m6-store-tx` | M2, M6–M7 | `StableAttrStoreV2<T>` & `StableAttrGroupStoreV2` (`array_ptr`, `hash_ptr`), `_AstExpr/expr_attr_switch.spl` opt-in modes `4`/`5` + `AttrExecutionReceiptV1`, `PtrMigrationCoordinatorV2` + `representation_migration.spl` commit epoch/pin hardening, M7 safe-point drain; owns `PTR-SWITCH-01`, `PTR-TX-01`, `PTR-MODEL-01`, `PTR-RACE-01`, and store-level portion of `PTR-API-01` (handle-as-`Dict`-key across live backing switch, zero/empty vs. absent, zero synthetic setters) | `src/compiler/00.common/data/stable_attr_store_v2.spl`<br>`src/compiler/00.common/data/ptr_migration_coordinator_v2.spl`<br>`src/compiler/00.common/data/representation_migration.spl` (commit epoch re-check + pin check)<br>`src/compiler/10.frontend/core/_AstExpr/expr_attr_switch.spl`<br>`test/01_unit/compiler/data/stable_attr_store_v2_spec.spl`<br>`test/02_integration/compiler/data/ptr_state_machine_oracle_spec.spl`<br>`test/02_integration/compiler/data/ptr_safepoint_race_spec.spl` | `src/compiler/00.common/data/attribute_schema_v1.spl` (FROZEN v1 default-fail)<br>`src/compiler/00.common/data/adaptation_hysteresis.spl`<br>Lane 1 & Lane 2 contracts | **Carbon-Store-Tx (`pro`)** |
| **Lane 4** | `work/ptr-m4-spy-perf` | M4, Perf | `PointerObservationV1` optional frame tag `260` (80B LE), `data_opt;tag=260` `sprof-v2` codec, `PointerSiteMapEntryV1` reload-isolated registry, `Dropped`/epoch propagation fixes across sink/aggregator/profile consumer, `XrayDataProfilingV1` pointer-owner wiring, §9 paired A/B benchmark & promotion gate harness | `src/lib/common/trace/data/pointer_observation_v1.spl`<br>`src/lib/common/trace/data/pointer_sprof_v1.spl`<br>`src/lib/common/trace/data/data_observation_sink_v1.spl` (`Dropped` propagation fix)<br>`src/lib/common/trace/data/data_observation_aggregator_v1.spl` (`representation_epoch` fix)<br>`src/lib/nogc_sync_mut/trace/pointer_spy_registry_v1.spl`<br>`src/lib/nogc_sync_mut/trace/xray_data_profiling_v1.spl`<br>`src/lib/nogc_sync_mut/src/collections/adaptive_trace_observation.spl` (`Dropped` fix)<br>`src/app/optimize/sprof_collection_profile.spl` (`Dropped` fix)<br>`test/01_unit/lib/common/trace/data/pointer_observation_v1_spec.spl`<br>`test/05_perf/compiler/data/ptr_adaptive_storage_perf_spec.spl` | `src/lib/common/trace/data/data_observation_contracts.spl` (FROZEN v1 64B)<br>`src/lib/common/trace/data/data_sprof_v1.spl` (FROZEN `ext;data_minor=1`)<br>Lane 1–3 contracts | **Carbon-Spy-Perf (`pro`)** |
| **Lane 5** | `work/ptr-m5-consumers` | M5 | Consumer pilot integrations: NVMe `fw_pool.spl` + `hil.spl` cross-pool checked handle & `pool.valid(h)` gate, GUI `UiSceneColumnArenaV2` side-index metadata (`commit_copy_bytes == 0`), Browser `JsDomBridge` atomic child-insert & sparse optional attributes on snapshot, BuildRunner `task_database.spl` per-run private index | `examples/09_embedded/simpleos_nvme_fw/fw/fw_pool.spl`<br>`examples/09_embedded/simpleos_nvme_fw/fw/hil.spl`<br>`src/lib/nogc_sync_mut/ui/ui_scene_column_arena_v2.spl` (or additive sibling `ui_scene_widget_meta_v1.spl`)<br>`src/lib/gc_async_mut/gpu/browser_engine/js/dom_bridge.spl` (or additive sibling `dom_sparse_attr_v1.spl`)<br>`src/app/buildrunner/task_database.spl` (or additive sibling `task_lookup_index_v1.spl`)<br>`test/01_unit/examples/nvme_fw_pool_hardened_spec.spl`<br>`test/02_integration/compiler/data/consumer_pointer_hardening_spec.spl` | Lane 1–4 contracts; frozen `DrawIR-v3` & durable BuildRunner journal codecs | **Carbon-Consumers-Acceptance (`pro`)** |
| **Lane 6** | `work/ptr-m2-m3-acceptance-suite` | M2–M7 Acceptance | Canonical end-to-end Modern SSpec acceptance suite (`simple.sspec.evidence.v1` closed typed evidence selectors), `ptr_switch_probe` fixture, fault-calibration negative controls (`FC-01`..`FC-10`), mirrored scenario manual under `doc/06_spec/` | `test/03_system/compiler/data/adaptive_storage_stable_pointers_acceptance_spec.spl`<br>`doc/06_spec/03_system/compiler/data/adaptive_storage_stable_pointers_acceptance_spec.md`<br>`test/03_system/compiler/data/fixtures/ptr_switch_probe.spl` | All Lanes 1–5 binaries & receipts; `std.common.spec.evidence.*` | **Carbon-Consumers-Acceptance (`pro`)** |

**Zero-overlap invariant:** No two lanes list the same file path in "Disjoint Owned Paths". `PTR-API-01` is explicitly split by layer across disjoint test files: Lane 1 owns handle/arena semantics (`gen_arena_hardened_spec.spl`, `stable_handle_v1_spec.spl`) and Lane 3 owns store/switch semantics (`stable_attr_store_v2_spec.spl`, `ptr_state_machine_oracle_spec.spl`). Any file under `doc/06_spec/` is strictly `.md` (manual) or evidence asset — never `.spl`.

---

## 3. Shared Interface Contracts (Frozen Before Implementation Lanes Start)

Lane 0 freezes the canonical names below so Lanes 1–6 compile cleanly against one vocabulary without drift:

1. **Identity & Checked Pool (Lane 1 exports):**
   - Module `std.common.structural.identity.stable_handle_v1`: `STABLE_HANDLE_CONTRACT_V1`, `SLOT_GEN_INITIAL_V1`, `SLOT_GEN_DEFAULT_MAX_V1`, `SLOT_GEN_EXHAUSTED_V1`, `HandleRejectKindV1`, `ExhaustionPolicyV1`, `HandleAuthorityV1`, `StableHandleV1`, `HandleLookupV1<T>`, `ScopedPhysicalPinV1`, `physical_pin_blocks_relocation_v1`, `stable_handle_equal_v1`, `stable_handle_hash_v1`.
   - Module `std.nogc_sync_mut.mem.checked_gen_arena_v1`: `CheckedGenArenaV1<T>` with `create(...)`, `alloc(value)`, `get_readonly(h) -> HandleLookupV1<T>` / `get_frozen(h)` (pure `fn`), `set(h, value) -> HandleRejectKindV1`, `retire(h) -> HandleRejectKindV1`, `reset() -> u64`, `pin_physical() -> ScopedPhysicalPinV1`, `unpin_physical(pin: ScopedPhysicalPinV1) -> bool`, `has_physical_pins() -> bool`, `representation_epoch() -> u32`, `owner_incarnation() -> u64`.
2. **Policy & Cache V2 (Lane 2 exports):**
   - Module `compiler.common.data.pointer_policy_contracts_v1`: `POINTER_POLICY_CONTRACT_V1`, `POINTER_POLICY_DIGEST_DOMAIN_V1`, `SITE_PLAN_DIGEST_DOMAIN_V1`, `PointerImplV1`, `PointerBackingFamilyV1`, `ApplicationModeV1`, `PointerPolicyRuleV1`, `ResolvedPointerPolicyV1`, `ResolvedSitePlanV1`.
   - Module `compiler.semantics.perf.resolved_pointer_policy_v1`: `pointer_source_rules_v1`, `pointer_sdn_rules_v1` (partitions pointer rules cleanly from legacy V1 `Layout`/`Collection` SDN rules so mixed SDN files never break V1-only consumers), `resolved_pointer_policy_v1`, `resolved_site_plan_v1`.
   - Module `compiler.common.cache_contract.data_policy_cache_identity_v2`: `DATA_POLICY_CACHE_CONTRACT_V2`, `DATA_POLICY_CACHE_DIGEST_DOMAIN_V2`, `DataPolicyCacheIdentityV2`, `DataPolicyArtifactScopeV2`, `DataCacheAdmissionV2`, `data_policy_cache_key_v2`, `data_policy_cache_admit_v2`.
3. **Store & Transactional Migration (Lane 3 exports):**
   - Module `compiler.common.data.stable_attr_store_v2`: `StableAttrStoreV2<T>`, `StableAttrGroupStoreV2`, `AttrExecutionReceiptV1`, `stable_attr_store_create_v2`, `stable_attr_store_convert_v2`.
   - Module `compiler.common.data.ptr_migration_coordinator_v2`: `PinBlockReasonV1`, `MigrationBudgetV2`, `PointerRootDescriptorV2`, `TransitionReceiptV2`, `PtrMigrationCoordinatorV2`.
4. **Dynamic Spy Tag 260 (Lane 4 exports):**
   - Module `std.common.trace.data.pointer_observation_v1`: `DATA_RECORD_TAG_POINTER_OBS_V1 = 260`, `POINTER_OBS_SCHEMA_V1 = 1`, `POINTER_OBS_RECORD_BYTES_V1 = 80`, `PointerObsKindV1`, `PointerObservationV1`, `pointer_observation_encode_v1`, `pointer_observation_decode_v1`.
   - Module `std.common.trace.data.pointer_sprof_v1`: `pointer_sprof_record_line_v1`, `pointer_sprof_load_v1`.
   - Module `std.nogc_sync_mut.trace.pointer_spy_registry_v1`: `PointerSiteMapEntryV1`, `PointerSpyRegistryV1`.
5. **Acceptance & Manual Helpers (Lane 6 exports / conventions):**
   - Manual-facing `step("...")` descriptions for all 16 `PTR-*` scenarios.
   - Evidence helper names: `ptr_evidence_capture_json(probe_path, subcmd, schema_id)`, `ptr_evidence_verify_closed(stdout, schema_id, checks)`.
   - Any unimplemented scenario helper prior to upstream lane integration MUST fail fast via `assert(false)` or `fail("unimplemented: <PTR-ID>")` — never `pass_todo` or `expect(true).to_equal(true)`.

---

## 4. Merge Owner & Dependency-Ordered Merge Train

**Merge Owner:** Parent Coordinator (`ed01ab12-58c3-4df8-89a5-9170800376c0`).

Each lane is pushed as `work/ptr-*`, opened as a non-draft PR targeting `release/1.0.0`, reviewed by its designated Carbon (`pro`) agent, and landed sequentially in dependency order:

```mermaid
flowchart LR
    L0["Lane 0: Docs & Plans\n(Carbon-Arch-Plan)"] --> L1["Lane 1: Identity & Safety\n(Carbon-Identity-Safety)"]
    L0 --> L2["Lane 2: Policy & Cache V2\n(Carbon-Policy-Cache)"]
    L1 --> L3["Lane 3: Store & Tx Migration\n(Carbon-Store-Tx)"]
    L2 --> L3
    L1 --> L4["Lane 4: Spy Tag 260 & Perf\n(Carbon-Spy-Perf)"]
    L2 --> L4
    L3 --> L4
    L1 --> L5["Lane 5: Consumers\n(Carbon-Consumers-Acceptance)"]
    L3 --> L5
    L4 --> L5
    L3 --> L6["Lane 6: System SSpec & FC\n(Carbon-Consumers-Acceptance)"]
    L4 --> L6
    L5 --> L6
```

**Merge Train Rules:**
- **Stage A (Foundation):** Lane 0 -> Lane 1 & Lane 2 (parallel, disjoint).
- **Stage B (Core Engine & Telemetry):** Lane 3 (rebased on L1+L2) -> Lane 4 (rebased on L1+L2+L3).
- **Stage C (Adoption & Qualification):** Lane 5 (rebased on L1–L4) & Lane 6 (integrates full suite + runs fault calibration on L1–L5).
- No lane may be merged while any blocking P0/P1 Carbon finding remains open, or while any check introduced by the lane is red.

---

## 5. Carbon (`pro`-model) Detail Agents & Verification Charter

Every lane MUST pass a dedicated **Carbon (`pro`-model)** final review gate before merge. A Carbon reviewer is an independent, adversarial auditor invoked at `pro` capability with read access to the lane's full diff, test outputs, and execution receipts.

### 5.1 Common Blocking P0/P1 Gates (All Carbon Agents)
- **P0 — Frozen V1 breakage:** Any mutation to frozen wire layouts, ordinals, or default-fail contracts (`entity_id.spl`, `attribute_schema_v1.spl` default-off, `data_schema_contracts.spl`, `data_policy_cache_identity_v1.spl`, `data_observation_contracts.spl` 64B layout, `DrawIR-v3`).
- **P0 — Silent fallback / fake PASS:** Any `pass_todo`, `expect(true).to_equal(true)`, empty test body, unrun lane claimed as `EXECUTED_PASS`, or requested backing silently falling back to `direct` without failing the qualified lane.
- **P0 — Runtime hygiene violation:** Direct `rt_env_get`, `rt_process_run`, or `rt_process_run_timeout` outside owner facades (`direct-env-runtime-guard.shs` failure), or any `*_spec.spl` placed under `doc/06_spec/`.
- **P1 — Missing adverse control or unverified boundary:** Any acceptance check lacking its corresponding negative/fault-calibration control or missing explicit error reason text.

### 5.2 Carbon Detail Agent Roster & Exact Audit Checklists

#### 1. `Carbon-Arch-Plan` (`pro`) — Audits Lane 0
- **Inputs:** `doc/05_design/compiler/data/adaptive_storage_stable_pointers_2026-12-03.md`, `doc/03_plan/compiler/data/adaptive_storage_stable_pointers_detail_plan_2026-12-03.md`, `doc/03_plan/agent_tasks/adaptive_storage_stable_pointers.md`, `doc/03_plan/sys_test/adaptive_storage_stable_pointers.md`, `git diff` against `26f79399576`.
- **Audit Checklist:**
  1. Architecture doc matches source byte-for-byte (`cmp` clean).
  2. Rebaseline inventory accurately cites all 15 real files in `26f79399576` with verified paths, line counts, and current implemented surfaces.
  3. M0–M7 specifications strictly preserve frozen V1 contracts (`entity_id.spl`, `attribute_schema_v1.spl`, `data_observation_contracts.spl`, `data_policy_cache_identity_v1.spl`).
  4. Three-version separation (`owner_incarnation`, `slot_generation`, `representation_epoch`) is unambiguous across identity, caching, migration, and telemetry sections.
  5. Disjoint file ownership matrix across Lanes 0–6 has zero overlaps and covers all 16 `PTR-*` SSpec IDs honestly as `PROPOSED`.
- **Blocking P0/P1 Gates:** Any conflicting symbol name between detail plan and agent tasks; any file claimed by two lanes; any frozen V1 contract marked for in-place wire mutation; any `doc/06_spec` `.spl` violation.
- **Required Evidence Receipt:** `cmp` exit 0, `find doc/06_spec -name '*_spec.spl' | wc -l` == `0`, exact commit SHA on `work/ptr-docs-detail-plan`, and Carbon review verdict (`APPROVE_CLEAN` / `BLOCKED`).

#### 2. `Carbon-Identity-Safety` (`pro`) — Audits Lane 1
- **Inputs:** Lane 1 diff (`stable_handle_v1.spl`, `checked_gen_arena_v1.spl`, `gen_arena.spl`, `gen_arena_hardened_spec.spl`, `stable_handle_v1_spec.spl`) + test execution logs.
- **Pre-Audit P0 Baseline Defects to Verify Fixed (`26f79399576`):** `gen_arena.spl:46-140` — `me get()` mutates `stale_count` (missing pure `fn get_frozen`/`get_readonly`), missing `i64::MAX`/bounded generation exhaustion check, missing `owner_id`/`owner_incarnation`, and `free()` does not clear slot payload.
- **Audit Checklist:**
  1. **Wrong-owner isolation:** Two arenas with identical `(local_id=0, slot_generation=1)` reject cross-pool handles with `HandleRejectKindV1.WrongOwner` (never `Ok` or `StaleSlot`).
  2. **Read-only frozen lookup zero-mutation guarantee:** `get_readonly` / `get_frozen` is a pure `fn` (not `me`), does not increment `stale_count`, does not read env vars, and does not print.
  3. **Generation exhaustion terminal retirement & payload clearing:** When `slot_generation` reaches `max_generation` (and bounded `i64::MAX` guard on `GenArena`), slot transitions to `SLOT_GEN_EXHAUSTED_V1` and is **never** returned to `free_list` (no wrap-around, no ABA), verified under injected small `max_generation` (`FC-03`); `free()`/`retire()` clears slot payload.
  4. **Epoch-invariant equality and hash:** `stable_handle_equal_v1` and `stable_handle_hash_v1` depend exclusively on `(owner_id, owner_incarnation, local_id, slot_generation)` and remain invariant across `representation_epoch` bumps.
  5. **Physical pin blocking:** Active `ScopedPhysicalPinV1` (`physical_pin_blocks_relocation_v1`) blocks relocation/reset until released; public `StableHandleV1` alone grants zero write authority.
- **Blocking P0/P1 Gates:** Any wrap-around on generation, any state mutation inside `get_readonly`/`get_frozen`, un-cleared payload on `free()`, any `entity_id.spl` wire mutation, or any missing `WrongOwner`/`RetiredOwner`/`StaleSlot`/`GenerationExhausted` distinction.
- **Required Evidence Receipt:** Passing `bin/simple test` output for `gen_arena_hardened_spec.spl` and `stable_handle_v1_spec.spl`, plus fault-calibration RED/GREEN receipts for `FC-01`, `FC-02`, `FC-03`.

#### 3. `Carbon-Policy-Cache` (`pro`) — Audits Lane 2
- **Inputs:** Lane 2 diff (`pointer_policy_contracts_v1.spl`, `data_policy_includes_v1.spl`, `resolved_pointer_policy_v1.spl`, `resolved_data_policy.spl`, `data_policy_explain.spl`, `data_policy_cache_identity_v2.spl`, `resolved_pointer_policy_spec.spl`, `data_policy_cache_identity_v2_spec.spl`, `ptr_artifact_reload_spec.spl`) + test execution logs.
- **Pre-Audit P0 Baseline Defects to Verify Fixed (`26f79399576`):** `data_policy_includes_v1.spl:92`, `resolved_data_policy.spl:22-34,128-132`, and `data_policy_explain.spl:8-34` hardcode 2-variant `Layout`/`Collection` lists/matches; `data_policy_cache_identity_v1.spl` uses un-length-prefixed hash concatenation and omits empty-`snapshot_id`, `generation <= 0`, and capability checks.
- **Audit Checklist:**
  1. **SPL vs. SDN canonical digest byte-equality & mixed V1/pointer SDN separation:** Equivalent `@pointer_impl(...)` source pins and SDN `data_policy.rules` rows yield byte-identical `canonical_policy_digest` and `plan_digest` (using unambiguous length-prefixed framing) while keeping both `DataDeclProvenanceV1` spans for diagnostics; mixed V1 (`Layout`/`Collection`) + pointer SDN files partition cleanly without dropping pointer rules or breaking V1-only configs.
  2. **Conflicting-pin fail-closed diagnostics:** Disagreeing hard pins across any scope (`ExactSite`, `OwningType`, `Module`, `ProjectDefault`) reject with `DataSchemaErrorKindV1.PinConflict` citing both spans before materialization.
  3. **Profile staleness/target/schema/coverage rejection:** Stale, low-coverage, wrong-target, wrong-schema, or `Dropped`-critical `.sprof` inputs never drive `auto` selection; resolver selects deterministic default and populates `fallback_reason`.
  4. **Cache V1 preservation & V2 partitioning:** `data_policy_cache_identity_v1.spl` is byte-untouched; V2 uses length-prefixed canonical hashing (`len:value`), rejects empty `snapshot_id` and `generation <= 0`, proves `semantic_digest` stability across pure layout/pointer changes while invalidating `physical_digest`, and keeps `instrumentation_digest` invariant across runtime Spy start/stop.
  5. **Unknown-capability loader fail-closed admission:** Unknown mandatory capability token in `DataPolicyArtifactScopeV2.required_capabilities`, truncated section, or ABI/endian/target mismatch fails closed before activation; valid reload mints fresh `minted_incarnation`.
- **Blocking P0/P1 Gates:** Provenance leaking into `canonical_policy_digest`; un-length-prefixed hash concatenation in V2; empty `snapshot_id` or `generation <= 0` admitted; silent fallback on conflicting pins; unknown capability ignored; V1 digest change.
- **Required Evidence Receipt:** Passing `bin/simple test` output for `resolved_pointer_policy_spec.spl`, `data_policy_cache_identity_v2_spec.spl`, `ptr_artifact_reload_spec.spl`, and `FC-07` RED/GREEN receipt.

#### 4. `Carbon-Store-Tx` (`pro`) — Audits Lane 3
- **Inputs:** Lane 3 diff (`stable_attr_store_v2.spl`, `ptr_migration_coordinator_v2.spl`, `representation_migration.spl`, `expr_attr_switch.spl`, `stable_attr_store_v2_spec.spl`, `ptr_state_machine_oracle_spec.spl`, `ptr_safepoint_race_spec.spl`) + test execution logs.
- **Pre-Audit P0 Baseline Defects to Verify Fixed (`26f79399576`):** `representation_migration.spl:70-74,165-195` — `_has_incompatible_lease` misses physical address pins, and `migration_commit_v1` fails to re-check `plan.proposal_epoch == coord.root.epoch` before publishing.
- **Audit Checklist:**
  1. **`array_ptr`/`hash_ptr` invariants & store-level `PTR-API-01`:** Live copied handles survive side-array growth, hash rehash, and `array_ptr <-> hash_ptr` switches (including handles used as `Dict` keys across live switch); retired slots fail stale even after slot reuse; valid scalar zero (`0`, `""`) stays distinct from absent; AoS/SoA group neighbors remain untouched.
  2. **Pre-publish rollback, commit epoch re-check & post-publish forward recovery:** OOM, cancellation, active physical pins (`ScopedPhysicalPinV1` / `physical_pin_blocks_relocation_v1`), stale proposal at commit (`plan.proposal_epoch != coord.root.epoch`), and corrupted candidate validation (`element-transfer-invariant-mismatch`) leave old root/epoch serving reads and writes; post-publish blind rollback returns `post-publication-blind-rollback-forbidden`.
  3. **Snapshot lease retention & drain:** Active readers pinned on epoch `E` continue reading `E` after `E+1` publishes; old root retires and destroys **exactly once** when the final lease on `E` releases; pinned readers exceeding `max_retained_epochs` trigger bounded refusal.
  4. **Zero synthetic user-setter calls:** Pure layout conversion bumps only `representation_epoch` (never `semantic_revision`), invokes `0` user setters (`synthetic_setter_calls == 0`), and fires `0` change events.
  5. **`PTR-MODEL-01` state-machine oracle completeness:** Covers all 12 operations (`alloc`, `alias`, `get`, `set`, `remove`, `reuse`, `grow`, `rehash`, `switch`, `snapshot`, `reset`, `restore`) against an independent monotonic-ID map oracle with reproducible seed logging.
  6. **AST default-OFF preservation:** Policy-unset `expr_attr_switch.spl` keeps `expr_attr_int_route[0] == 0` and rejects unadmitted `array_ptr`/`hash_ptr`.
- **Blocking P0/P1 Gates:** Commit path missing `plan.proposal_epoch == coord.root.epoch` re-check or physical pin refusal; any synthetic setter invocation during migration; any blind post-publish rollback; double-free or leak on deferred epoch retirement; silent fallback to `direct` on qualified AST switch routes.
- **Required Evidence Receipt:** Passing `bin/simple test` output for `stable_attr_store_v2_spec.spl`, `ptr_state_machine_oracle_spec.spl`, `ptr_safepoint_race_spec.spl`, legacy `ast_attr_apply_spec.spl`, and `FC-04`/`FC-05`/`FC-06` RED/GREEN receipts.

#### 5. `Carbon-Spy-Perf` (`pro`) — Audits Lane 4
- **Inputs:** Lane 4 diff (`pointer_observation_v1.spl`, `pointer_sprof_v1.spl`, `pointer_spy_registry_v1.spl`, `xray_data_profiling_v1.spl`, `data_observation_sink_v1.spl`, `data_observation_aggregator_v1.spl`, `src/lib/nogc_sync_mut/src/collections/adaptive_trace_observation.spl`, `sprof_collection_profile.spl`, `pointer_observation_v1_spec.spl`, `ptr_adaptive_storage_perf_spec.spl`) + `.sprof` fixtures & benchmark outputs.
- **Pre-Audit P0 Baseline Defects to Verify Fixed (`26f79399576`):** `src/lib/common/trace/data/data_observation_sink_v1.spl:52-54`, `src/lib/nogc_sync_mut/src/collections/adaptive_trace_observation.spl:78-83`, and `src/app/optimize/sprof_collection_profile.spl:797` exhibit 3 silent-`0`/`Dropped`-swallowing bugs; `src/lib/common/trace/data/data_observation_aggregator_v1.spl:320` hardcodes `representation_epoch: 0`.
- **Audit Checklist:**
  1. **V1 64-byte frame isolation (optional tag `260`):** `data_observation_contracts.spl` V1 64-byte layout and ordinals `1..9` are untouched; tag `260` uses the 8-byte common frame header (`magic = 17491`, `size = 80`, `tag = 260`, `version = 1`) and legacy V1 `data_record_frame_peek_v1` / `data_sprof_load_v1` frame-skips it cleanly.
  2. **`Dropped` survival & real `representation_epoch` end-to-end:** Forced ring overflow emits `DataMetricStateV1.Dropped` (`d` token in `sprof-v2`) that survives sink, aggregator drain, worker merge, `.sprof` export, and `.sprof` reload — never coerced to `0` or swallowed; emitted records carry real `representation_epoch` (never hardcoded `0`).
  3. **Module-reload generation isolation:** Reused numeric `site_id` after module hot-unload/reload resolves to the new `code_generation` map; old-generation events cannot tune the reloaded instance; in-flight records drain against their original map before retirement.
  4. **Static-off zero-dependency contract:** Static-off binary closure omits pointer Spy registry/codec symbols and reports data-site capability unavailable without breaking policy resolution.
  5. **§9 Paired benchmark & promotion gates:** `>= 10` randomized A/B pairs, median ratio + 95% bootstrap CI, builtin `Dict` control retained, unaffected overhead upper 95% CI `<= 1.02`, promotion requires `>= 5%` speed or `>= 10%` peak memory win (with `<= 1.02` time guard), and missing-provider/zero-sample control fails closed (`FC-09`).
- **Blocking P0/P1 Gates:** PII/raw addresses/payload keys inside `PointerObservationV1`; `Dropped` swallowed or turned into `m:0`; hardcoded `representation_epoch: 0`; unguarded Spy callback triggering live migration; inconclusive CI treated as promotion PASS.
- **Required Evidence Receipt:** Passing `bin/simple test` output for `xray_data_profiling_v1_spec.spl`, `pointer_observation_v1_spec.spl`, `ptr_adaptive_storage_perf_spec.spl`, symbol-closure check on static-off build, and `FC-08`/`FC-09` RED/GREEN receipts.

#### 6. `Carbon-Consumers-Acceptance` (`pro`) — Audits Lane 5 & Lane 6
- **Inputs:** Lane 5 consumer diffs (`fw_pool.spl`, `hil.spl`, `ui_scene_column_arena_v2.spl`, `dom_bridge.spl`, `task_database.spl`, `nvme_fw_pool_hardened_spec.spl`, `consumer_pointer_hardening_spec.spl`) and Lane 6 acceptance suite (`test/03_system/compiler/data/adaptive_storage_stable_pointers_acceptance_spec.spl`, `doc/06_spec/03_system/compiler/data/adaptive_storage_stable_pointers_acceptance_spec.md`, `ptr_switch_probe.spl`) + full Qualification Ledger.
- **Pre-Audit P0 Baseline Defects to Verify Fixed (`26f79399576`):** `fw_pool.spl:64-192` hardcodes `pool: 0`, ignores `h.pool`/`u == 1`/`FW_SAFE_I64_LIMIT`/`counted_live()`; `hil.spl:45-63` skips `pool.valid(h)`; `dom_bridge.spl:262-282` mutates `_root` non-atomically before `_insert_child_subtree`.
- **Audit Checklist:**
  1. **Consumer invariants:**
     - NVMe `fw_pool.spl` & `hil.spl`: cross-pool `pool_id` + `owner_incarnation` + `slot` + `u == 1` + `gen` + `FW_SAFE_I64_LIMIT` validated; `counted_live()` consistent; `hil.spl` gates all handle dereferences on `pool.valid(h)`; post-init allocation delta `== 0`; host sim / QEMU / board rows kept separate.
     - GUI `UiSceneColumnArenaV2`: `DrawIR-v3` frozen; `commit_copy_bytes == 0`; stale queued widget input rejected cleanly.
     - Browser `JsDomBridge`: `_root` and `_identity_index` child-insertion updates are atomic (no partial `_root` mutation before `_insert_child_subtree`); detached/closed wrapper expires cleanly; recycled node ID never aliases prior wrapper.
     - BuildRunner `task_database.spl`: durable `TaskRunnerIdentityV1`/`TaskRunnerAttemptV1` codecs untouched; stale worker attempt rejected cleanly.
  2. **Zero placeholder passes:** Zero occurrences of `pass_todo`, `expect(true).to_equal(true)`, skipped assertions, or empty `it` blocks across Lanes 5–6.
  3. **Closed typed evidence selectors (`simple.sspec.evidence.v1`):** Every system scenario verifies exact closed selectors and expected cardinality via `compare_evidence`, including route/plan/backend execution receipts so silent fallback fails.
  4. **Generated manual quality & layout:** `doc/06_spec/03_system/compiler/data/adaptive_storage_stable_pointers_acceptance_spec.md` is readable as a standalone scenario manual without opening the `.spl` source, and `find doc/06_spec -name '*_spec.spl' | wc -l` == `0`.
  5. **Honest Qualification Ledger verdicts:** Every row in the 16-ID Qualification Ledger uses exact status (`PROPOSED`, `AUTHORED_UNRUN`, `OBSERVED_FAILURE`, `EXECUTED_PASS`, `UNAVAILABLE`, `EXCLUDED_BY_CONTRACT`) backed by immutable commit SHA, binary digest, command, and assertion counts.
- **Blocking P0/P1 Gates:** Any unvalidated `hil.spl` handle dereference or ignored `h.pool`/`FW_SAFE_I64_LIMIT`; non-atomic `_root` mutation in `dom_bridge.spl`; any `commit_copy_bytes != 0` in GUI; any post-init allocation in NVMe fixed pool; any `pass_todo`/stub; any `.spl` under `doc/06_spec/`; any unexecuted or fallback lane marked `EXECUTED_PASS`.
- **Required Evidence Receipt:** Passing consumer & system acceptance test logs, archived `simple.sspec.evidence.v1` manifests, `FC-10` RED/GREEN receipts, `direct-env-runtime-guard.shs` PASS, and signed Qualification Ledger.
