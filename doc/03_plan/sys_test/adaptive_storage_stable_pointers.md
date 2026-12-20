# Modern SSpec Acceptance Test Plan — Adaptive Storage and Stable Pointers

**Architecture Spec:** `doc/05_design/compiler/data/adaptive_storage_stable_pointers_2026-12-03.md`  
**Detail Engineering Plan:** `doc/03_plan/compiler/data/adaptive_storage_stable_pointers_detail_plan_2026-12-03.md`  
**Parallel Agent Task Breakdown:** `doc/03_plan/agent_tasks/adaptive_storage_stable_pointers.md`  
**Canonical System Acceptance Spec (Lane 6):** `test/03_system/compiler/data/adaptive_storage_stable_pointers_acceptance_spec.spl`  
**Mirrored Scenario Manual (Lane 6):** `doc/06_spec/03_system/compiler/data/adaptive_storage_stable_pointers_acceptance_spec.md`  
**Rebaseline Commit:** `26f79399576` (`release/1.0.0`, 2026-12-03)

---

## 1. Acceptance Model & Qualification Status Taxonomy

The acceptance unit is one **production route × backend × target × scenario**. Parsing an attribute tag qualifies parsing only; runtime qualification requires the selected store, consumer, and real compiled/interpreted executable to run and emit an independently verified typed evidence payload under `simple.sspec.evidence.v1`.

### 1.1 Honest Qualification Status Values

| Status | Meaning | Allowed Transition |
|---|---|---|
| `PROPOSED` | Specified in plan; executable SSpec not yet committed. | Initial state for all 16 `PTR-*` rows at M0. |
| `AUTHORED_UNRUN` | Real executable SSpec with closed assertions committed (zero `pass_todo` / `expect(true).to_equal(true)`), awaiting target lane execution. | Set by owning lane on commit; never counts as PASS. |
| `OBSERVED_FAILURE` | Executed against real binary/runtime and failed (including pre-repair RED or regression). | Logged with exact command, exit code, and failing selector. |
| `EXECUTED_PASS` | Executed on named engine/backend/target with all closed typed evidence selectors passing, execution receipt proving non-fallback route, and Carbon (`pro`) review passed. | Requires archived manifest + commit/binary SHA-256. |
| `UNAVAILABLE` | Required target hardware, board, or backend toolchain absent on current host. | Explicit blocker; never coerced to PASS. |
| `EXCLUDED_BY_CONTRACT` | Explicitly out-of-scope for a given target/engine row (e.g., JIT on bare-metal RV32 NVMe). | Must cite architectural exclusion rule. |

### 1.2 Built-in Matcher & Evidence Rules
- Only built-in SSpec matchers are permitted: `to_equal`, `to_be`, `to_be_nil`, `to_contain`, `to_start_with`, `to_end_with`, `to_be_greater_than`, `to_be_less_than`.
- Closed typed evidence uses `std.common.spec.evidence.model.{check_exact_selector, selector_json_pointer, oracle_spec, EvidenceStatus}`, `std.common.spec.evidence.evidence_comparator.{compare_evidence}`, and `std.common.spec.evidence.format.json_document.{json_to_evidence}`.
- Every scenario binds `step("...")` prose directly to its typed evidence capture and comparison so the generated Markdown manual under `doc/06_spec/` is readable without opening the `.spl` source.
- Executable `.spl` specs live **strictly** under `test/`; `find doc/06_spec -name '*_spec.spl' | wc -l` MUST always equal `0`.

---

## 2. Closed Typed Evidence Schemas (`simple.sspec.evidence.v1`) & All 16 `PTR-*` Scenarios

Every schema below is **closed**: each `oracle_spec` MUST declare the **exact** set of JSON-pointer selectors emitted by its probe — including any execution-route witness pointers (`/route_executed`, `/plan_digest`, `/fallback_used`) emitted by that probe — with **zero undeclared or extra keys**. Any missing counter, extra undeclared key, unexpected fallback field, or cardinality mismatch fails `compare_evidence`.

### 2.1 `PTR-POLICY-01` — Tag vs. SDN Resolution & Digest Parity
- **Scope / Layer:** Unit + System (`test/01_unit/compiler/data/resolved_pointer_policy_spec.spl` + Lane 6 system spec)
- **Production Action & Oracle:** Resolve `@node_tree` + `@pointer_impl` SPL pin and equivalent SDN `data_policy.rules` pin across `ExactSite`, `OwningType`, `Module`, and `ProjectDefault` (with mixed V1 + pointer SDN rule separation); execute generated accessors and compare digests.
- **Closed Evidence Schema (`ptr/policy/resolve`):**
  - `/spl_policy_digest` (exact match with `/sdn_policy_digest`)
  - `/spl_plan_digest` (exact match with `/sdn_plan_digest`)
  - `/provenance_count` (`"2"` when both sources recorded)
  - `/selected_impl` (`"group_generational"`)
  - `/conflict_error_kind` (`"PinConflict"` on adverse control)
  - `/stale_profile_fallback_reason` (`"stale-or-mismatched-profile"` on adverse control)
- **Adverse Control:** Conflicting hard pins across SPL/SDN fail closed before materialization; stale/low-coverage/wrong-target profile falls back to deterministic default for `auto` with explicit `fallback_reason`.

### 2.2 `PTR-LIFE-01` — Three-Version Lifetime, Cross-Pool Isolation & Exhaustion
- **Scope / Layer:** Unit + System (`test/01_unit/lib/nogc_sync_mut/mem/gen_arena_hardened_spec.spl`, `test/01_unit/lib/common/structural/identity/stable_handle_v1_spec.spl` + Lane 6)
- **Production Action & Oracle:** Allocate Pool A and Pool B with identical initial `(local_id=0, slot_generation=1)`; exercise growth, pool reset (`owner_incarnation` bump), slot reuse, read-only lookup, and bounded generation saturation.
- **Closed Evidence Schema (`ptr/life/checked_pool`):**
  - `/wrong_owner_reject` (`"WrongOwner"`)
  - `/retired_owner_reject` (`"RetiredOwner"`)
  - `/stale_slot_reject` (`"StaleSlot"`)
  - `/exhausted_slot_reject` (`"GenerationExhausted"`)
  - `/exhausted_reused` (`"false"`)
  - `/readonly_mutated_counters` (`"false"`)
  - `/unaffected_value` (`"41"`)
- **Adverse Control:** Supply Pool B's handle `(0, 1)` to Pool A (`FC-02`); inject `max_generation = 2` and verify permanent slot retirement (`FC-03`); disable generation check in isolated build and observe RED (`FC-01`).

### 2.3 `PTR-SWITCH-01` — Backing Transitions, Copy Preservation & Group Parity
- **Scope / Layer:** Unit + System (`test/01_unit/compiler/data/stable_attr_store_v2_spec.spl` + `ptr_switch_probe` `grow-rehash-retire`)
- **Production Action & Oracle:** Execute read, write, presence, clear, and retire across `direct`, `column`, `array_index`, `sparse_hash`, `array_ptr`, `hash_ptr`; run `ptr_switch_probe grow-rehash-retire` (create node A=41, copy handle twice, grow + switch `array -> hash`, read copy 1, retire A, reuse slot for B=99, read copy 2); validate AoS/SoA grouped rows and neighbor preservation.
- **Closed Evidence Schema (`ptr/switch/reuse`):**
  - `/old_backing` (`"array"`)
  - `/new_backing` (`"hash"`)
  - `/live_value` (`"41"`)
  - `/same_slot` (`"true"`)
  - `/retired_access` (`"stale"`)
  - `/new_value` (`"99"`)
  - `/resize_rehash_count` (`>= 1`, exact fixture count)
  - `/publication_epoch` (`"2"`)
  - `/pin_refusal_reason` (`"PhysicalAddressPinActive"` on adverse control)
- **Adverse Control:** Deliberately drop one row or swap two IDs during test conversion (`FC-04`); attempt switch while holding `ScopedPhysicalPinV1` and require reasoned refusal (`FC-05`).

### 2.4 `PTR-TX-01` — Transactional Pre-Publish Rollback & Post-Publish Lease Retention
- **Scope / Layer:** Unit + System (`test/01_unit/compiler/data/stable_attr_store_v2_spec.spl` + Lane 6)
- **Production Action & Oracle:** Inject OOM and cancellation immediately before publication; verify unchanged root, epoch, and contents. After successful publish `E -> E+1`, write new value through live handle while pinned reader on epoch `E` reads old value; release lease and verify exact-once reclamation.
- **Closed Evidence Schema (`ptr/tx/migration`):**
  - `/pre_publish_oom_epoch` (`"1"`)
  - `/pre_publish_cancel_epoch` (`"1"`)
  - `/post_publish_epoch` (`"2"`)
  - `/semantic_revision_delta` (`"0"`)
  - `/synthetic_setter_calls` (`"0"`)
  - `/pinned_old_value` (`"41"`)
  - `/live_new_value` (`"77"`)
  - `/reclaimed_epochs_count` (`"1"`)
  - `/blind_rollback_error` (`"post-publication-blind-rollback-forbidden"`)
- **Adverse Control:** Force competing writer and attempt post-publish blind rollback (`FC-06`); hold lease past `max_retained_epochs` and assert bounded refusal.

### 2.5 `PTR-ENGINE-01` — Multi-Engine Parity (Interpreter, JIT, LLVM AOT, Cranelift AOT)
- **Scope / Layer:** System (`test/03_system/compiler/data/adaptive_storage_stable_pointers_acceptance_spec.spl`)
- **Production Action & Oracle:** Build and execute the fixed binary-expression + handle-pool fixture across interpreter, JIT, and enabled native AOT lanes; compare observable outputs, diagnostics, and canonical logical IR fingerprints.
- **Closed Evidence Schema (`ptr/engine/parity`):**
  - `/engine_id` (`"interpreter"` | `"jit"` | `"aot-llvm"` | `"aot-cranelift"`)
  - `/executed_placement` (`"array_ptr"` | `"hash_ptr"` | `"column"` | `"sparse_hash"`)
  - `/fallback_used` (`"false"`)
  - `/logical_ir_digest` (exact match with baseline `direct`)
  - `/observable_result` (exact hand-authored fixture value)
  - `/binary_digest` (non-empty SHA-256 of exercised executable)
- **Adverse Control:** Force backend refusal or fallback route; explicit placement lane must reject or surface `fallback_used == "true"` with distinct `fallback_reason`.

### 2.6 `PTR-LOAD-01` — Cross-Process Artifact Reload & Fresh Local Authority
- **Scope / Layer:** Unit + Integration + System (`test/01_unit/compiler/cache/data_policy_cache_identity_v2_spec.spl`, `test/02_integration/compiler/loader/ptr_artifact_reload_spec.spl` + Lane 6)
- **Production Action & Oracle:** Persist snapshot/artifact in Process 1, reload in fresh Process 2, resolve durable `EntityKey`s into new owner, verify topology/values and fresh `minted_incarnation`; load new module code generation while an old revision remains leased.
- **Closed Evidence Schema (`ptr/load/reload`):**
  - `/reloaded_topology_digest` (exact match with Process 1)
  - `/incarnation_fresh` (`"true"`)
  - `/serialized_raw_authority_rejected` (`"true"`)
  - `/old_lease_readable_after_code_reload` (`"true"`)
  - `/corrupt_reject_reason` (`"corrupt-artifact-rejected"`)
- **Adverse Control:** Mutate schema/codec/ABI/target or truncate section; assert clean rejection before publication and preservation of active root.

### 2.7 `PTR-SPY-01` — Dynamic Spy Tag `260`, Exact Unsampled Counts & Reload Isolation
- **Scope / Layer:** Unit + System (`test/01_unit/lib/common/trace/data/pointer_observation_v1_spec.spl` + Lane 6)
- **Production Action & Oracle:** Construct pool under `XrayDataProfilingModeV1.Session`; issue 3 reads while inactive, 2 while active, and 4 after stop (all 9 return fixed expected values); lossless unsampled reader verifies exact count `2` on optional tag `260` with matching `(site_id, session_generation, code_generation)`.
- **Closed Evidence Schema (`ptr/spy/dynamic`):**
  - `/all_nine_reads_ok` (`"true"`)
  - `/observed_active_reads` (`"2"`)
  - `/record_tag` (`"260"`)
  - `/v1_reader_skipped_optional` (`"true"`)
  - `/overflow_dropped_survived_sprof` (`"true"`)
  - `/reloaded_old_gen_isolated` (`"true"`)
  - `/switch_transitions_recorded` (`"1"`)
  - `/switch_synthetic_writes` (`"0"`)
- **Adverse Control:** Restart session, reload module reusing numeric `site_id`, overflow bounded capture ring (`FC-08`), and verify zero synthetic field writes on backing transition.

### 2.8 `PTR-GUI-01` — GUI Scene Arena Side-Index & Stale Input Rejection
- **Scope / Layer:** Integration + System (`test/02_integration/compiler/data/consumer_pointer_hardening_spec.spl` + Lane 6)
- **Production Action & Oracle:** Drive real input adapter to focus/activate nested control across scrolling animation and frame-boundary backing switch; assert target/focus ID, single callback, geometry/clip selectors, and `UiSceneColumnArenaV2.commit_copy_bytes == 0`.
- **Closed Evidence Schema (`ptr/gui/scene`):**
  - `/focus_target_id` (exact expected widget ID)
  - `/callback_count` (`"1"`)
  - `/commit_copy_bytes` (`"0"`)
  - `/stale_queued_input_rejected` (`"true"`)
  - `/replacement_widget_untouched` (`"true"`)
- **Adverse Control:** Delete and recycle widget while input event is queued (`FC-10`); stale event must never activate replacement widget. Pixel check restricted to named software renderer/viewport/font/scale.

### 2.9 `PTR-WEB-01` — Browser DOM Bridge Snapshot Attributes & Detached Wrapper Expiry
- **Scope / Layer:** Integration + System (`test/02_integration/compiler/data/consumer_pointer_hardening_spec.spl` + Lane 6)
- **Production Action & Oracle:** Mutate, detach, and reinsert DOM nodes across `JsDomBridge` with atomic child-insert and sparse optional attribute store on new snapshot; compare canonical DOM order, script reads/writes, event targets, and layout output against baseline.
- **Closed Evidence Schema (`ptr/web/dom`):**
  - `/canonical_dom_digest` (exact match with baseline)
  - `/document_order_preserved` (`"true"`)
  - `/expired_wrapper_rejected` (`"true"`)
  - `/old_snapshot_unchanged` (`"true"`)
  - `/recycled_id_aliased` (`"false"`)
- **Adverse Control:** Navigate/close document while retaining JS wrapper; assert expired-wrapper behavior, unchanged old snapshot, and zero redirection to a recycled DOM node.

### 2.10 `PTR-FW-01` — Embedded NVMe Bounded Pool Cross-Pool Check & Zero Post-Init Allocs
- **Scope / Layer:** Unit + System (`test/01_unit/examples/nvme_fw_pool_hardened_spec.spl` + Lane 6)
- **Production Action & Oracle:** Saturate 16-slot `TaskPool`, queue handle, retire and reuse slot, deliver stale completion; assert exact completion status/data, exact-once release, cross-pool rejection, `hil.spl` `pool.valid(h)` gate, and intact replacement task.
- **Closed Evidence Schema (`ptr/fw/nvme_pool`):**
  - `/execution_env` (`"host-sim"` | `"qemu-rv32"` | `"board"`)
  - `/stale_completion_rejected` (`"true"`)
  - `/cross_pool_handle_rejected` (`"true"`)
  - `/replacement_task_intact` (`"true"`)
  - `/post_init_alloc_delta` (`"0"`)
- **Adverse Control:** Instrumented build asserts `post_init_alloc_delta == 0` (`FC-10`); host simulation, QEMU, and hardware board receipts are recorded as distinct rows.

### 2.11 `PTR-PERF-01` — Paired A/B Performance Qualification & Promotion Gates
- **Scope / Layer:** Performance (`test/05_perf/compiler/data/ptr_adaptive_storage_perf_spec.spl`)
- **Production Action & Oracle:** Execute `>= 10` randomized paired A/B trials across baseline, `direct`, builtin `Dict`, `array_ptr`, `hash_ptr`, and adaptive mode on identical input manifests; record correctness hashes, plan receipts, median paired ratio, 95% bootstrap CI, and peak memory.
- **Closed Evidence Schema (`ptr/perf/paired`):**
  - `/pair_count` (`>= 10`)
  - `/correctness_hashes_equal` (`"true"`)
  - `/plan_receipt_changed_on_disable` (`"true"`)
  - `/static_off_upper_ci_ok` (`"true"`, `<= 1.02`)
  - `/missing_sample_count` (`"0"`)
  - `/verdict` (`"PROMOTE"` | `"OPT_IN_ONLY"` | `"INCONCLUSIVE"` | `"BLOCKED"`)
- **Adverse Control:** Disable candidate path (`FC-09`); receipt must visibly change; missing/reordered samples or zero-sample provider marks lane `BLOCKED`, never PASS.

### 2.12 `PTR-MODEL-01` — Deterministic State-Machine Model Checking
- **Scope / Layer:** Integration (`test/02_integration/compiler/data/ptr_state_machine_oracle_spec.spl`)
- **Production Action & Oracle:** Run deterministic command sequences covering all 12 state transitions (`alloc`, `alias`, `get`, `set`, `remove`, `reuse`, `grow`, `rehash`, `switch`, `snapshot`, `reset`, `restore`), checking every live value, stale outcome, presence bit, and snapshot after every command against an independent monotonic-ID map oracle.
- **Closed Evidence Schema (`ptr/model/sm`):**
  - `/seed` (exact deterministic seed)
  - `/commands_executed` (exact count)
  - `/oracle_mismatches` (`"0"`)
  - `/all_twelve_ops_covered` (`"true"`)
- **Adverse Control:** Any discovered failing seed is minimized and checked in as a permanent regression fixture.

### 2.13 `PTR-RACE-01` — Safe-Point Publication Concurrency & Exact-Once Reclamation
- **Scope / Layer:** Integration (`test/02_integration/compiler/data/ptr_safepoint_race_spec.spl`)
- **Production Action & Oracle:** Under deterministic interleaving scheduler (plus real threads on supported atomics targets), hold reader A on epoch `E`, stage writer, inject competing writer and captured callback, publish `E+1`, and release in every targeted order.
- **Closed Evidence Schema (`ptr/race/safepoint`):**
  - `/interleavings_tested` (exact count)
  - `/linearizable_all` (`"true"`)
  - `/exact_once_retire_drop` (`"true"`)
  - `/pinned_reader_cap_refusal` (`"MaxRetainedReadersExceeded"`)
- **Adverse Control:** Keep reader pinned past `max_retained_epochs` and assert time/memory-bounded refusal with zero leaks or double drops.

### 2.14 `PTR-CACHE-01` — Cache Partitioning V2, Capability Refusal & JIT Frame Safety
- **Scope / Layer:** Unit + System (`test/01_unit/compiler/cache/data_policy_cache_identity_v2_spec.spl` + Lane 6)
- **Production Action & Oracle:** In fresh processes, compile two callers against the same logical schema with different physical pointer plans; assert `semantic_digest` reuse, `physical_digest` miss, legacy V1 manifest compatibility, and live old JIT frame reading from its admitted generation.
- **Closed Evidence Schema (`ptr/cache/v2`):**
  - `/semantic_digest_reused` (`"true"`)
  - `/physical_digest_diverged` (`"true"`)
  - `/spy_session_toggle_key_invariant` (`"true"`)
  - `/legacy_v1_admitted` (`"true"`)
  - `/unknown_cap_rejected` (`"true"`)
  - `/old_jit_frame_isolated` (`"true"`)
- **Adverse Control:** Inject unknown mandatory capability `"ptr.future_cap.v9"`, empty `snapshot_id`, `generation <= 0`, truncated manifest section, and replayed generation (`FC-07`).

### 2.15 `PTR-API-01` — Semantic Edge Cases, Map-Key Invariance & GC/no-GC Ownership
- **Scope / Layer:** Disjoint split — **Lane 1 (handle/arena):** `test/01_unit/lib/nogc_sync_mut/mem/gen_arena_hardened_spec.spl`, `test/01_unit/lib/common/structural/identity/stable_handle_v1_spec.spl`; **Lane 3 (store/switch):** `test/01_unit/compiler/data/stable_attr_store_v2_spec.spl`, `test/02_integration/compiler/data/ptr_state_machine_oracle_spec.spl`
- **Production Action & Oracle:** **Lane 1:** zero-vs-absent, payload clearing on `free()`, epoch-invariant equality/hash. **Lane 3:** `StableHandleV1` inserted as a `Dict` key before and queried after a live backing switch, zero/empty vs. absent, zero synthetic setters, explicit `None`, `Pending` required fields, nested updates, move-only drop counts, ordered-map iteration, and GC vs. no-GC payload ownership.
- **Closed Evidence Schema (`ptr/api/semantics`):**
  - `/zero_vs_absent_distinct` (`"true"`)
  - `/handle_map_key_post_switch_hit` (`"true"`)
  - `/move_only_drop_count_exact` (`"true"`)
  - `/gc_and_nogc_dealloc_exact` (`"true"`)
- **Adverse Control:** Verify `representation_epoch` mutation does NOT alter `stable_handle_hash_v1` or `stable_handle_equal_v1`.

### 2.16 `PTR-BUILD-01` — BuildRunner Per-Run Private Index & Stale Attempt Isolation
- **Scope / Layer:** Integration + System (`test/02_integration/compiler/data/consumer_pointer_hardening_spec.spl` + Lane 6)
- **Production Action & Oracle:** Execute multi-worker build graph under two owner-private index policies, restart from journal, and forcibly deliver a stale prior-attempt worker result; compare admission, terminal states, and reproducible output digests against hand-authored dependency/attempt oracle.
- **Closed Evidence Schema (`ptr/build/runner`):**
  - `/output_digests_match_oracle` (`"true"`)
  - `/cross_context_contamination` (`"false"`)
  - `/stale_attempt_rejected` (`"true"`)
  - `/journal_codec_unchanged` (`"true"`)
- **Adverse Control:** Deliver previous-attempt worker result after retry and assert exact rejection without mutating committed attempt ledger (`FC-10`).

---

## 3. Fault-Calibration Red/Green Protocol (`FC-01`..`FC-10`)

Before marking any milestone `EXECUTED_PASS`, Lane 6 (with owning implementation lanes) runs the mandatory fault-calibration protocol in an isolated throwaway build:

1. **Inject single scoped fault** (per `FC-01`..`FC-10` in the Detail Plan §4: e.g., disable `slot_generation` compare, drop a migrated row, inject unknown mandatory capability, disable candidate perf path, overflow Spy ring).
2. **Execute target SSpec** and confirm the **designated assertion turns RED** for the exact expected selector/reason (save RED receipt).
3. **Restore production code**, re-run the identical SSpec command on the identical fixture, and confirm **GREEN** (save GREEN receipt).
4. **Archive both receipts** alongside commit SHA and executable SHA-256. Any oracle that remains GREEN under its injected fault is a P0 test-suite defect and blocks Carbon sign-off.

---

## 4. Canonical Runner Commands

All commands run against the self-hosted `bin/simple` binary (never falling back to the Rust bootstrap seed):

```sh
# M0 baseline verification (existing specs in 26f79399576)
bin/simple test test/01_unit/compiler/data/attribute_layouts_spec.spl
bin/simple test test/01_unit/compiler/data/attribute_schema_v1_spec.spl
bin/simple test test/01_unit/compiler/data/representation_migration_spec.spl
bin/simple test test/02_integration/compiler/data/ast_attr_apply_spec.spl
bin/simple test test/01_unit/lib/nogc_sync_mut/trace/xray_data_profiling_v1_spec.spl

# Lane 1–5 targeted unit, integration & perf suites (disjoint paths)
bin/simple test test/01_unit/lib/nogc_sync_mut/mem/gen_arena_hardened_spec.spl
bin/simple test test/01_unit/lib/common/structural/identity/stable_handle_v1_spec.spl
bin/simple test test/01_unit/compiler/data/resolved_pointer_policy_spec.spl
bin/simple test test/01_unit/compiler/cache/data_policy_cache_identity_v2_spec.spl
bin/simple test test/02_integration/compiler/loader/ptr_artifact_reload_spec.spl
bin/simple test test/01_unit/compiler/data/stable_attr_store_v2_spec.spl
bin/simple test test/02_integration/compiler/data/ptr_state_machine_oracle_spec.spl
bin/simple test test/02_integration/compiler/data/ptr_safepoint_race_spec.spl
bin/simple test test/01_unit/lib/common/trace/data/pointer_observation_v1_spec.spl
bin/simple test test/05_perf/compiler/data/ptr_adaptive_storage_perf_spec.spl
bin/simple test test/01_unit/examples/nvme_fw_pool_hardened_spec.spl
bin/simple test test/02_integration/compiler/data/consumer_pointer_hardening_spec.spl

# Lane 6 canonical system acceptance suite
bin/simple test test/03_system/compiler/data/adaptive_storage_stable_pointers_acceptance_spec.spl

# Mandatory hygiene & typecheck gates
sh scripts/audit/direct-env-runtime-guard.shs --working
sh scripts/audit/direct-env-runtime-guard.shs --staged
find doc/06_spec -name '*_spec.spl' | wc -l   # MUST print 0
```

---

## 5. Qualification Ledger Summary (Baseline at `26f79399576`)

| SSpec ID | Evidence Schema ID | Owner Lane | Carbon Reviewer | Fault Calibration | Status (at `26f79399576`) |
|---|---|---|---|---|---|
| `PTR-POLICY-01` | `ptr/policy/resolve` | Lane 2 / Lane 6 | `Carbon-Policy-Cache` | Pin conflict & stale profile | `PROPOSED` |
| `PTR-LIFE-01` | `ptr/life/checked_pool` | Lane 1 / Lane 6 | `Carbon-Identity-Safety` | `FC-01`, `FC-02`, `FC-03` | `PROPOSED` |
| `PTR-SWITCH-01` | `ptr/switch/reuse` | Lane 3 / Lane 6 | `Carbon-Store-Tx` | `FC-04`, `FC-05` | `PROPOSED` |
| `PTR-TX-01` | `ptr/tx/migration` | Lane 3 / Lane 6 | `Carbon-Store-Tx` | `FC-06` | `PROPOSED` |
| `PTR-ENGINE-01` | `ptr/engine/parity` | Lane 3 / Lane 6 | `Carbon-Consumers-Acceptance` | Forced fallback / refusal | `PROPOSED` |
| `PTR-LOAD-01` | `ptr/load/reload` | Lane 2 / Lane 6 | `Carbon-Policy-Cache` | Truncated / schema mismatch | `PROPOSED` |
| `PTR-SPY-01` | `ptr/spy/dynamic` | Lane 4 / Lane 6 | `Carbon-Spy-Perf` | `FC-08` | `PROPOSED` |
| `PTR-GUI-01` | `ptr/gui/scene` | Lane 5 / Lane 6 | `Carbon-Consumers-Acceptance` | `FC-10` (stale widget event) | `PROPOSED` |
| `PTR-WEB-01` | `ptr/web/dom` | Lane 5 / Lane 6 | `Carbon-Consumers-Acceptance` | Expired detached wrapper | `PROPOSED` |
| `PTR-FW-01` | `ptr/fw/nvme_pool` | Lane 5 / Lane 6 | `Carbon-Consumers-Acceptance` | `FC-10` (stale completion / 0 alloc) | `PROPOSED` |
| `PTR-PERF-01` | `ptr/perf/paired` | Lane 4 / Lane 6 | `Carbon-Spy-Perf` | `FC-09` (disabled candidate) | `PROPOSED` |
| `PTR-MODEL-01` | `ptr/model/sm` | Lane 3 / Lane 6 | `Carbon-Store-Tx` | Minimized failing seed fixture | `PROPOSED` |
| `PTR-RACE-01` | `ptr/race/safepoint` | Lane 3 / Lane 6 | `Carbon-Store-Tx` | Pinned reader cap refusal | `PROPOSED` |
| `PTR-CACHE-01` | `ptr/cache/v2` | Lane 2 / Lane 6 | `Carbon-Policy-Cache` | `FC-07` | `PROPOSED` |
| `PTR-API-01` | `ptr/api/semantics` | Lane 1 (handle/arena) + Lane 3 (store/switch) | `Carbon-Identity-Safety` + `Carbon-Store-Tx` | Epoch-invariant key hash | `PROPOSED` |
| `PTR-BUILD-01` | `ptr/build/runner` | Lane 5 / Lane 6 | `Carbon-Consumers-Acceptance` | `FC-10` (stale worker attempt) | `PROPOSED` |
