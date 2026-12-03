# Adaptive Storage and Stable Pointers — Release Acceptance Scenario Manual

> **Manual Provenance:** Hand-authored scenario manual mirror of
> `test/03_system/compiler/data/adaptive_storage_stable_pointers_acceptance_spec.spl`
> (SHA-256: `88ab8bc0eef0835154cf59cb15ee4b08d0fbe796b274ffd140f2d20de35491db`,
> base revision `26f793995767fc468798aa3ebf8731f29bcd783c`).
> This file is Markdown documentation only; executable `.spl` specs live
> strictly under `test/`.
>
> **Admitted Pure-Simple Stage 4 SSpec Status:** **`AUTHORED_UNRUN` / `TEST_BLOCKED`**
> (awaiting deployed pure-Simple Stage 4 `bin/simple` and
> `scripts/check/check-sspec-count-truthful.shs` admission). Branch/MC/DC
> coverage is `UNMEASURED`; native AOT/JIT and `spipe-docgen` runs remain
> separate release-lane receipts.
>
> **Diagnostic Bootstrap-Seed Run (non-admitting, Rust seed `stage2-runtime-authority/simple`):**
> Pre-landing diagnostic verification executed **10/10 PASS** (`outcome=OK`,
> `declared>=10 executed=10 passed=10 failed=0 skipped=0 blocked=0 dropped=0`,
> 0 spec warnings, `MC/DC: unavailable`). This diagnostic seed run confirms the
> spec executes cleanly against current `release/1.0.0` modules; it is **not**
> admitted self-hosted product evidence.

## Purpose and Audience

This scenario manual documents the release acceptance contract for Adaptive
Storage and Stable Pointers (§6, §7, §9, §10, §11 of the 2026-12-03
architecture and acceptance plan) over the real production owners landed on
`release/1.0.0`. It is intended for compiler, runtime, browser-engine, and
release-qualification engineers reviewing end-to-end storage selection, AST
vertical-slice execution, cache and loader admission, DOM identity isolation,
epoch-safe migration interleaving, and fault-calibrated receipt verification.

```mermaid
flowchart TD
    Policy["PTR-POLICY-01: SPL/SDN Policy & M0 Diagnostics"] --> Engine["PTR-ENGINE-01: AST Storage Switch Vertical Slice"]
    Engine --> Load["PTR-LOAD-01: Cache Keys, Admission & Hot-Swap Rollback"]
    Engine --> Web["PTR-WEB-01: DOM Arena & JS Bridge Isolation"]
    Engine --> Race["PTR-RACE-01: Epoch Lease & Transactional Migration"]
    Engine --> Perf["PTR-PERF-01: Controlled Receipts & Fault Calibration"]
    Policy --> Oracle["Closed RFC 6901 JSON Evidence Oracle"]
    Load --> Oracle
    Web --> Oracle
    Race --> Oracle
    Perf --> Oracle
```

## Operator Runner Commands

Run the executable acceptance suite with the deployed pure-Simple CLI:

```bash
bin/simple test test/03_system/compiler/data/adaptive_storage_stable_pointers_acceptance_spec.spl --mode=interpreter
```

For admitted release-gate evidence, run the spec through the fail-closed count
and self-hosted identity gate:

```bash
sh scripts/check/check-sspec-count-truthful.shs test/03_system/compiler/data/adaptive_storage_stable_pointers_acceptance_spec.spl
```

## Requirement Traceability Matrix

| `@req` ID | Scenarios | Exercised Production Scope & Owners | Closed Evidence Profile IDs | Adverse Controls / Fault Calibration |
|---|---|---|---|---|
| `PTR-POLICY-01` | 2 | Resolver API (`data_schema_resolver.spl`, `resolved_collection_policy.spl`, `attribute_schema_v1.spl`) | `ptr/policy/parity/1` (7 checks), `ptr/policy/adverse/1` (6 checks) | Conflicting SPL vs SDN hard pins rejected on both collection and AST attribute resolvers; legacy `array_ptr` / `hash_ptr` emit M0 fail-closed diagnostics |
| `PTR-ENGINE-01` | 1 | `expr_attr_switch` API & store API (`expr_attr_switch.spl`, `attribute_schema_v1.spl`) | `ptr/engine/slice/1` (18 checks) | Unsupported `array_ptr` and `hash_ptr` rejected independently by V1 switch, resetting active placement to `direct` for both `extra` and `s_val` |
| `PTR-LOAD-01` | 2 | In-process cache identity & hot-swap API (`data_policy_cache_identity_v1.spl`, `hot_swap_pin.spl`, `smf_writer.spl`, `unit_identity.spl`) | `ptr/load/cache/1` (10 checks), `ptr/load/hotswap/1` (8 checks) | Wrong contract version, corrupt artifact, incomplete RR, wrong snapshot, replayed generation all rejected; stale hot-swap rollback rejected with `SMF-E-HOTSWAP-STALE` |
| `PTR-WEB-01` | 1 | DOM arena & script bridge API (`dom_arena_types.spl`, `dom_arena_build.spl`, `dom_identity_index.spl`, `dom_bridge.spl`) | `ptr/web/dom/1` (15 checks) | Stale node generation and out-of-range `DomNodeId` rejected; detached route loses lookup and listeners; foreign generation-99 route rejected for read, write, and listener registration |
| `PTR-RACE-01` | 2 | Migration coordinator API (`representation_migration.spl`) | `ptr/race/lease/1` (8 checks), `ptr/race/aborts/1` (7 checks) | Post-publication blind rollback forbidden (`post-publication-blind-rollback-forbidden`); exclusive lease blocks staging; OOM, cancel, stale epoch, and checksum mismatch abort pre-publish leaving epoch 1 intact |
| `PTR-PERF-01` | 2 | Attribute store API & typed evidence comparator (`attribute_schema_v1.spl`, `std.common.spec.evidence.*`) | `ptr/perf/receipt/1` (10 checks), `ptr/perf/fault/1` (4 RED probes) | Live 4-fault calibration: mutated selector, dropped closed-oracle check, corrupted live `AttrI64StoreV1` element, and truncated JSON all return `EvidenceStatus.failed` |

Total declared examples: **10** (89 closed RFC 6901 JSON Pointer checks across 9 green evidence verifications + 4 explicit RED fault-calibration verifications).

---

## Scenario Walkthroughs

### 1. `PTR-POLICY-01` — Adaptive Storage Policy Resolution and Fail-Closed Diagnostics

#### 1.1 Equivalent SPL and SDN pins resolve to identical canonical digests across AST and collection sites

- **Requirements:** `PTR-POLICY-01`
- **Ordered Operator Steps:**
  1. `Resolve equivalent SPL and SDN collection pins on an AST binary-expression site`
     - Builds `CollectionOriginV1` (`ast://compiler/ast/binary_expr#ops#1`) and resolves `"hash"` once from `collection_source_rules_v1` (SPL) and once from `data_policy_rules_from_sdn_v1` (SDN) via `resolved_collection_policy_for_site_v1(..., "new_snapshot")`.
  2. `Resolve @node_tree attribute storage precedence across site, type, module, and project rules`
     - Resolves `compiler.ast.BinaryExpr.extra` through `data_attr_storage_resolve_v1` with all four specificity levels — project (`direct`), module (`column`), owning type (`array_index`), and exact site (`sparse_hash`) — alongside an equivalent SPL pin.
  3. `Verify SPL vs SDN parity and provenance preservation via closed JSON evidence`
     - **Profile:** `ptr/policy/parity/1` (closed `oracle_spec`, 7 checks).

| JSON Pointer | Expected Value | Meaning |
|---|---|---|
| `/collection_choice` | `"hash"` | Resolved collection algorithm token |
| `/digests_equal` | `"true"` | SPL and SDN pins yield byte-identical canonical digests |
| `/digest_len` | `"64"` | Full SHA-256 hex digest width |
| `/spl_origin_path` | `"src/compiler/ast/binary_expr.spl"` | SPL rule provenance preserved separately from digest |
| `/sdn_origin_path` | `"config/data_policy/compiler_ast_binary_expr.sdn"` | SDN rule provenance preserved separately from digest |
| `/attr_sdn_choice` | `"sparse_hash"` | Exact-site SDN rule wins over type, module, and project defaults |
| `/attr_spl_choice` | `"sparse_hash"` | Equivalent SPL pin resolves identically |

#### 1.2 Adverse Controls — Conflicting hard pins and M0 legacy `array_ptr`/`hash_ptr` diagnostics

- **Requirements:** `PTR-POLICY-01`
- **Ordered Operator Steps:**
  1. `Submit conflicting SPL and SDN hard pins to both collection and AST attribute resolvers`
     - Combines SPL `"hash"` vs SDN `"ordered"` on the collection origin and SPL `"column"` vs SDN `"sparse_hash"` on `compiler.ast.BinaryExpr.extra`.
  2. `Verify M0 legacy pointer tokens parse and fail closed with documented diagnostics`
     - Parses `"array_ptr"` and `"hash_ptr"` via `attr_placement_from_token_v1` and verifies `attr_store_detached_v1` rejects both with `"is unsupported: no safe element reference survives side-array growth or hash rehash"`.
  3. `Verify all four fail-closed policy adverse controls via closed JSON evidence`
     - **Profile:** `ptr/policy/adverse/1` (closed `oracle_spec`, 6 checks: `/collection_conflict_rejected`, `/attr_conflict_rejected`, `/array_ptr_rejected`, `/hash_ptr_rejected`, `/array_ptr_m0_diag`, `/hash_ptr_m0_diag` all `"true"`).

---

### 2. `PTR-ENGINE-01` — AST Storage Switch Vertical Slice

#### 2.1 Round-trip values, valid zero vs absent, retirement, and pointer-token rejection on the V1 switch

- **Requirements:** `PTR-ENGINE-01`
- **Ordered Operator Steps:**
  1. `Exercise AttributeStoreV1 across direct, column, array_index, and sparse_hash`
     - Writes `0`, `9000000000`, `-5`, and `3`; verifies valid zero `0` stays present and distinct from absent node `11`; retires node `9` and verifies idempotent second retire returns `false` and entry is gone (`len() == 3`).
  2. `Switch real expr_attr_switch across direct, column, array_index, sparse_hash, and SDN rules`
     - Verifies default-off state (`direct`, present `-1`), applies `"extra=array_index,s_val=sparse_hash,op=column,layout=aos"`, exercises `expr_attr_extra_write`/`read`, `expr_attr_s_val_write`/`read`, `expr_attr_op_write`/`read`/`retire`, and switches `extra` to `sparse_hash` via `expr_attr_switch_apply_sdn`.
  3. `Verify adverse control: V1 switch rejects array_ptr and hash_ptr and resets to direct`
     - Applies `"extra=array_ptr"` (asserting `Err` and reset of `extra` to `"direct"`), explicitly re-enables `"s_val=sparse_hash"`, and then applies `"s_val=hash_ptr"` (asserting `Err` and independent reset of `s_val` to `"direct"`).
  4. `Verify all engine vertical-slice invariants via closed JSON evidence`
     - **Profile:** `ptr/engine/slice/1` (closed `oracle_spec`, 18 checks):
       `/placements_passed` (`"4"`), `/zero_vs_absent_all` (`"true"`), `/retired_gone_all` (`"true"`), `/off_placement` (`"direct"`), `/off_present` (`"-1"`), `/active_extra` (`"array_index"`), `/active_sval` (`"sparse_hash"`), `/active_op` (`"column"`), `/active_layout` (`"aos"`), `/extra_zero_read` (`"0"`), `/extra_absent_read` (`"-1"`), `/extra_after_retire` (`"1"`), `/sval_read` (`"bin_add"`), `/op_read` (`"17"`), `/op_after_retire` (`"0"`), `/sdn_extra` (`"sparse_hash"`), `/array_ptr_rejected` (`"true"`), `/hash_ptr_rejected` (`"true"`).

---

### 3. `PTR-LOAD-01` — Cache Identity Partitioning, Admission, and Hot-Swap Rollback

#### 3.1 Semantic vs physical cache key separation, fresh owner IDs, and fail-closed admission

- **Requirements:** `PTR-LOAD-01`
- **Ordered Operator Steps:**
  1. `Compute partitioned cache keys across layout, instrumentation, and schema edits`
     - Calls `data_policy_cache_key_v1` across baseline, layout-only switch, XRay instrumentation toggle, and semantic schema edit.
  2. `Admit one valid artifact twice and verify fresh strictly increasing owner_instance_id`
     - Calls `data_policy_cache_admit_v1` twice on the same valid `DataPolicyArtifactScopeV1`, asserting `admitted == true` and `a2.owner_instance_id > a1.owner_instance_id`.
  3. `Exercise all five fail-closed admission rejection gates`
     - Verifies exact refusal reasons for contract version mismatch (`"cache-version-mismatch"`), corruption (`"corrupt-artifact-rejected"`), incomplete RR (`"incomplete-rr-requires-rebuild"`), wrong snapshot (`"wrong-snapshot-reference"`), and replayed generation (`"replayed-generation-rejected"`).
  4. `Verify cache identity and admission verdicts via closed JSON evidence`
     - **Profile:** `ptr/load/cache/1` (closed `oracle_spec`, 10 checks).

#### 3.2 Hot-swap rollback preserving active root and pinned reader reclamation

- **Requirements:** `PTR-LOAD-01`
- **Ordered Operator Steps:**
  1. `Load generation 0 SMF image, stage generation 1, pin a reader, and roll back`
     - Uses `hot_swap_slot_load`, `hot_swap_try`, `hot_swap_read_begin`, and `hot_swap_rollback`.
  2. `Verify new reader sees generation 0 active root and pinned generation 1 reclaims after release`
     - Asserts fresh reader gets generation `0` with original `v0` bytes, rolled-back generation `1` stays live while pinned, then `hot_swap_read_end` + `hot_swap_reclaim` reclaims `1` entry and marks generation `1` no longer live.
  3. `Verify adverse control: rolling back a stale non-current generation fails closed`
     - Asserts `hot_swap_rollback(slot, 99)` returns `Err` containing `"SMF-E-HOTSWAP-STALE"`.
     - **Profile:** `ptr/load/hotswap/1` (closed `oracle_spec`, 8 checks: `/pinned_gen`, `/rolled_gen`, `/live_while_pinned`, `/active_gen`, `/active_bytes_match`, `/reclaimed`, `/live_after_reclaim`, `/stale_rollback_rejected`).

---

### 4. `PTR-WEB-01` — Browser DOM Arena and Script Bridge Identity Isolation

#### 4.1 Canonical DOM/attribute order, detach/reparent identity, and expired/unknown node rejection

- **Requirements:** `PTR-WEB-01`
- **Ordered Operator Steps:**
  1. `Build two identical GPU-web DOM arenas and verify canonical order, attributes, and snapshot epochs`
     - Verifies identical `dom_arena_canonical_text`, exact attributes (`id="app"`, `data-role="root"`), absent attribute (`DOM_NO_ID_I64`), epoch supersession (`snap2` supersedes `snap1`), live `DomNodeId` accepted, stale generation `dom_node_id(2u32, 9u32)` rejected, and out-of-range `dom_node_id(99u32, 0u32)` rejected.
  2. `Detach and reparent a node through JsDomBridge while isolating expired and cross-generation routes`
     - Registers a `"click"` listener on `child-a`, detaches `child-a` from `src-box` via `remove_child` (asserting detached route lookup returns `None` and listeners return empty), reparents under `dst-box` via `append_child` (preserving `data-token="alpha"`), and proves a fabricated foreign generation-99 `DomNodeRoute` is rejected by `node_for_route`, `set_attribute`, and `add_event_listener`.
  3. `Verify DOM arena and bridge isolation outcomes via closed JSON evidence`
     - **Profile:** `ptr/web/dom/1` (closed `oracle_spec`, 15 checks).

---

### 5. `PTR-RACE-01` — Deterministic Epoch Lease and Transactional Migration Interleaving

#### 5.1 Reader lease on epoch E defers retirement across E+1 commit until release; post-publish blind rollback forbidden

- **Requirements:** `PTR-RACE-01`
- **Ordered Operator Steps:**
  1. `Hold a shared reader lease on epoch 1 while staging, validating, and committing epoch 2`
     - Transitions `MigrationCoordinatorV1` from `"array_index"` (epoch 1) to `"sparse_hash"` (epoch 2) while holding a shared reader lease on epoch 1; asserts `pending_retirement_epochs.len() == 1` and `retired_epochs.len() == 0`.
  2. `Release reader lease and verify epoch 1 transitions from pending to retired`
     - Releases reader lease and verifies `pending_retirement_epochs.len() == 0`, `retired_epochs.len() == 1`, and `retired_epochs[0] == 1`.
  3. `Verify post-publication blind rollback is explicitly forbidden`
     - Asserts `migration_rollback_v1` returns `Err("post-publication-blind-rollback-forbidden")`.
     - **Profile:** `ptr/race/lease/1` (closed `oracle_spec`, 8 checks).

#### 5.2 Adverse Controls — Exclusive lease blocking and pre-publish aborts preserve epoch 1 intact

- **Requirements:** `PTR-RACE-01`
- **Ordered Operator Steps:**
  1. `Hold exclusive lease and confirm migration staging is blocked`
     - Asserts `migration_stage_v1` returns `Err("incompatible-exclusive-lease-blocks-migration")` while exclusive lease is held.
  2. `Inject OOM, cancellation, stale proposal epoch, and checksum mismatch before publication`
     - Verifies exact error codes: `"oom-during-stage"`, `"cancelled-before-publish"`, `"stale-migration-proposal"`, and `"element-transfer-invariant-mismatch"`, followed by clean pre-publish `migration_rollback_v1`.
  3. `Verify epoch 1 remained authoritative across every pre-publish abort via closed JSON evidence`
     - **Profile:** `ptr/race/aborts/1` (closed `oracle_spec`, 7 checks confirming `/preserved_epoch == "1"` and `/preserved_repr == "array_index"`).

---

### 6. `PTR-PERF-01` — Controlled Baseline vs Candidate Receipt Validation and Live Fault Calibration

#### 6.1 Closed JSON receipt comparing `AttributeStoreV1`, `AttrI64StoreV1`, and AoS vs SoA `AttrGroupStoreV1`

- **Requirements:** `PTR-PERF-01`
- **Ordered Operator Steps:**
  1. `Execute identical sparse workload across baseline column, AttrI64StoreV1, and AoS/SoA AttrGroupStoreV1`
     - Runs 120 sparse node IDs (`i * 4`, max ID `476`), retiring every 4th node (`30` retired, `90` live) across baseline dense `AttributeStoreV1<i64>` (`Column`, 477 allocated slots), compact `AttrI64StoreV1` (`ArrayIndex` and `SparseHash`), and 3-field `AttrGroupStoreV1<i64>` (`ArrayIndex`, AoS vs SoA: `grp_soa.rows() == 90` live rows, `grp_soa.live.len() == 120` allocated row slots vs `477` dense slots).
  2. `Verify all ten closed receipt selectors against independent expected counts and parity invariants`
     - **Profile:** `ptr/perf/receipt/1` (closed `oracle_spec`, 10 checks):

| JSON Pointer | Expected Value | Meaning |
|---|---|---|
| `/baseline_live` | `"90"` | Baseline dense column live count after retirements |
| `/candidate_i64_live` | `"90"` | Concrete `AttrI64StoreV1` (`array_index`) live count |
| `/candidate_hash_live` | `"90"` | Concrete `AttrI64StoreV1` (`sparse_hash`) live count |
| `/aos_rows` | `"90"` | Multi-field AoS `AttrGroupStoreV1` live rows (`grp_aos.rows()`) |
| `/soa_rows` | `"90"` | Multi-field SoA `AttrGroupStoreV1` live rows (`grp_soa.rows()`) |
| `/compact_allocated` | `"120"` | Compact side-array allocated row capacity (`grp_soa.live.len()`) |
| `/checksum_parity` | `"true"` | Exact value sum agreement across all five stores |
| `/compact_footprint_lt_dense` | `"true"` | Allocated compact capacity (`120`) strictly below dense column slots (`477`) |
| `/aos_layout` | `"aos"` | AoS group store layout token |
| `/soa_layout` | `"soa"` | SoA group store layout token |

#### 6.2 Live Fault Calibration — Adverse Oracle Sensitivity Proof

- **Requirements:** `PTR-PERF-01`
- **Ordered Operator Steps:**
  1. `Capture the live green receipt, then inject four adverse oracle and producer faults`
     - **Fault 1 (Mutated selector):** flips expected `/compact_footprint_lt_dense` from `"true"` to `"false"`.
     - **Fault 2 (Dropped closed check):** removes `/soa_layout` from the closed `oracle_spec` so an undeclared field remains in the receipt.
     - **Fault 3 (Corrupted live producer store):** mutates one live element (`node 4 -> -999999`) inside the real `AttrI64StoreV1` producer (`_emit_perf_receipt_json(true)`) and compares the resulting real receipt against the strict oracle.
     - **Fault 4 (Truncated receipt):** passes malformed JSON `{"baseline_live":90` into `json_to_evidence`.
  2. `Confirm all four fault-calibration probes produce EvidenceStatus.failed`
     - Verifies `fault1.status == EvidenceStatus.failed`, `fault2.status == EvidenceStatus.failed`, `fault3.status == EvidenceStatus.failed`, `truncated_evidence.parse_ok == false`, and `fault4.status == EvidenceStatus.failed`.

---

## Execution Receipt & Audit Summary

- **Executable Spec:** `test/03_system/compiler/data/adaptive_storage_stable_pointers_acceptance_spec.spl`
- **Spec SHA-256:** `88ab8bc0eef0835154cf59cb15ee4b08d0fbe796b274ffd140f2d20de35491db`
- **Admitted Pure-Simple Stage 4 SSpec Status:** `AUTHORED_UNRUN` / `TEST_BLOCKED` (awaiting deployed pure-Simple Stage 4 `bin/simple` + `scripts/check/check-sspec-count-truthful.shs`)
- **Diagnostic Bootstrap-Seed Run (non-admitting, Rust seed `stage2-runtime-authority/simple`, `--mode=interpreter`):**
  - Spec Compiler Warnings: `0`
  - MC/DC Coverage: `UNMEASURED` (`MC/DC: unavailable` on Rust bootstrap seed)
  - Exact Diagnostic Verdict:
    ```text
    SPEC FILE VERDICT: test/03_system/compiler/data/adaptive_storage_stable_pointers_acceptance_spec.spl outcome=OK declared>=10 executed=10 passed=10 failed=0 skipped=0 blocked=0 dropped=0
    Results: 10 total, 10 passed, 0 failed
    ```
- **Policy Guard Checks:**
  - `find doc/06_spec -name '*_spec.spl' | wc -l` == `0`
  - `sh scripts/audit/direct-env-runtime-guard.shs --working` == PASS
  - `sh scripts/audit/direct-env-runtime-guard.shs --staged` == PASS
