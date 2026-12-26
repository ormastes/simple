# JIT & Shared Cache Carbon Parallel Execution Plan (`release/1.0.0`)

**Date:** 2026-12-26
**Design proposal:** [compiled_libs_shared_interp_jit_cache_2026-12-26.md](../../../05_design/compiled_libs_shared_interp_jit_cache_2026-12-26.md) (authored at `cc07a827c07e530db73dcbf2239ae27eb9a07f51`)
**Refreshed baseline:** `origin/release/1.0.0` at `5e35b028e59348d98a967664c0fe81a711300a71`
**Branch policy:** All changes land through reviewed PRs targeting `release/1.0.0` after independent read-only Carbon review (`0 P0, 0 P1`).

---

## 1. Release-Branch Safety Rules

`release/1.0.0` is the audit and stabilization baseline. Every Wave 1 change in this plan obeys:

1. **Preserve legacy readers & defaults.** Keep existing `release/1.0.0` public function signatures, SMF readers, default CLI behavior, and the explicit rejection of unproven offset-zero entries in `CodegenPipeline.load_smf_and_execute` (consistent with `doc/08_tracking/bug/db/smf_interpret_cache_never_admits_default_writer_rows_2026-12-12.sdn`).
2. **Additive, opt-in, fail-closed.** All new contracts (`candidate_index_v1`, `VerifiedSourceRefV1`, `EntryDescriptorV1`, `JitPersistentArtifactWitnessV2`, `ExecutionCacheReceiptV1`, `interpreter_load_package_retained_v1`, `SmfCachedOutcomeV1`) are additive and fail closed on missing, mismatched, or corrupt metadata.
3. **No vacuous evidence.** Every lane ships real unit/contract specs run under the seed interpreter (`SIMPLE_LIB=src`, `--mode=interpreter`). Stubs, metadata-only acceptance, or source-fallback answers never count as native/JIT execution receipts.
4. **Disjoint ownership & single-writer tracking DB.** Parallel lanes `J0`–`J4` edit strictly disjoint file sets and MUST NOT modify `doc/08_tracking/todo/todo_db.sdn`.
5. **Host resource budget.** While MSVC Phase 2 bootstrap (`task-559`, 32 GiB job limit) runs on the 64 GiB Windows host, keep concurrent subagents `<= 4` and run only lightweight `--mode=interpreter` specs (`< 1 GiB` RAM).

---

## 2. Roadmap Mapping (W0–W7)

| Workstream | Scope | Exit Gate | Wave Status |
|---|---|---|---|
| **W0 · Baseline** | Trace CLI, interpreter, JIT, and loader routes; distinguish admitted stub, failed native load, and source fallback receipts. | T04–T07, T10 shadow receipts | Covered by design audit + `J4` typed `SmfCachedOutcomeV1` / `ExecutionCacheReceiptV1` |
| **W1 · Shared contract** | Typed keys, candidate manifests, mode policy unification, verified source refs, verified L2 publish, structured failure reasons. | Canonical key vectors A–E; cross-domain rejection | **Wave 1 (`J1`, `J2`, `J3`, `J4`)** |
| **W2 · Executable proof** | Emit real relocatable object + `EntryDescriptorV1`; verified bind for one integer fn then minimal script entry. | T08–T13 with real backend & codegen disabled | Descriptor contract in `J4`; backend emit/load queued for **Wave 2** |
| **W3 · Interpreter reuse** | Ordinary & standalone CLI lookup adapter, syntax/interp codecs, origin rebinding, dependency replay, SCV digest reuse. | T03–T07, T15 (moved tree after deleting original) | Candidate index (`J2`) + `VerifiedSourceRefV1` (`J3`) ready; CLI wiring queued for **Wave 2** |
| **W4 · Compiled library pilot** | `simple-libs-bundle/2`, SPM generation switching, typed interface reads, source-free install/call/rollback. | T01, T02, T09, T12 | Retained section facade in `J4`; SPM bundle/loader queued for **Wave 2** |
| **W5 · Persistent JIT** | Integrate cached objects with strict JIT & tiered promotion; shipped writer + execution evidence for TODO 1213. | Shipped SMF writer + admitted manifest + callable SMF entry | Queued for **Wave 2** (after W2/W3) |
| **W6 · Scale** | Specialization, hot-reload retirement, bounded profile reuse, general invocation ABI, binary CAS mapping. | All T01–T15 + perf/RSS gates per target | Post-Wave 2 |
| **W7 · Default switch** | Coverage inventory, enable proven readers, remove duplicate legacy policy after rollback window. | Every advertised target has real receipts | Next development line |

---

## 3. Wave 1 Disjoint Parallel Lanes (`J0`–`J4`)

| Lane | Branch / Worktree | Owned Files (disjoint) | Concrete Defects Fixed & Additions | Status |
|---|---|---|---|---|
| **J0** | `work/jit-cache-carbon-plan-20261226` (`C:\dev\wt-jitcache-plan`) | `doc/05_design/compiled_libs_shared_interp_jit_cache_2026-12-26.md`<br>`doc/03_plan/release/1.0.0/jit_and_cache_carbon_plan_2026-12-26.md` | Check in 12-section design proposal (with paste-seam note) and Carbon parallel execution plan. | PR pending Carbon review |
| **J1** | `work/jitcache-j1-script-policy-and-member-verify` (`C:\dev\wt-jitcache-j1`) | `src/lib/nogc_sync_mut/script_cache/bg_cache_builder.spl`<br>`src/lib/nogc_sync_mut/script_cache/packed_lib_builder.spl`<br>paired specs | Replace duplicated string-based policy in `bg_cache_builder.spl:127-143` with `script_compile_resolve_format`; add payload SHA-256 verification to `script_cache_lookup_v1`; tighten `packed_lib_builder.spl:319-334` member reuse sidecar checks (target, ABI, deps, producer, payload digest). | Running (`jitcache_worker`) |
| **J2** | `work/jitcache-j2-tier-l2-and-candidate-index` (`C:\dev\wt-jitcache-j2`) | `src/compiler/80.driver/cache/tier_router/tier_router.spl`<br>`src/compiler/80.driver/cache/candidate_index_v1.spl` (new)<br>paired specs | Fix fail-open bug at `tier_router.spl:142-145` (respect `tier_router_backfill` `bool` return instead of returning `HitL2Backfilled` on failure); add verified `tier_router_publish_l2`; add bounded (8-variant) path-independent `candidate_index_v1.spl` with ordered probe replay and Vectors A–E. | Running (`jitcache_worker`) |
| **J3** | `work/jitcache-j3-scv-verified-source-ref` (`C:\dev\wt-jitcache-j3`) | `src/compiler/80.driver/scv/source_witness_v1.spl`<br>`src/compiler/80.driver/cache/scv_semantic_validation_v1.spl` (if needed, disjoint)<br>paired specs | Eliminate repeated byte rehashing in `scv_snapshot_lookup_v2` via `VerifiedSourceRefV1`, `PinnedSnapshotHandleV1`, `scv_pin_and_verify_snapshot_v1`, and `scv_pinned_lookup_v1` (`source_bytes_hashed == 0` on valid pinned hits, reject wrong generation / corrupt inventory / unpinned loose files, catch mutations under `strict_rehash`). | Running (`jitcache_worker`) |
| **J4** | `work/jitcache-j4-jit-entry-descriptor-and-retained-facade` (`C:\dev\wt-jitcache-j4`) | `src/compiler/95.interp/execution/jit_cache_witness_v1.spl`<br>`src/compiler/95.interp/load_facade/interpreter_load_facade_v1.spl`<br>`src/compiler/80.driver/driver_api_interpret.spl`<br>paired specs + shell contract test | Add `EntryDescriptorV1` (rejecting unproven offset-zero, bounds overflow, ABI mismatch pre-entry), `JitPersistentArtifactWitnessV2`, `ExecutionCacheReceiptV1` / `ExecutionFailurePhaseV1` (no fallback after `PostEntry` / `entry_calls > 0`); add `interpreter_load_package_retained_v1` retaining real section bytes; replace string-prefix error parsing in `driver_api_interpret.spl` with typed `SmfCachedOutcomeV1`. | Running (`jitcache_worker`) |

---

## 4. Wave 2 Candidate Lanes (Queued After Wave 1 Merges)

Do not start Wave 2 until `J0`–`J4` are merged and reviewed:

1. **`W2` (Cranelift Relocatable Object Emit/Load Adapter):** Emit one typed, noncapturing integer function via `ObjectModule` with `EntryDescriptorV1`, verify and load in a second process with codegen disabled (T08, T12, T13).
2. **`W3` (Interpreter Reuse & Standalone Lookup Adapter):** Connect `driver_api_interpret.spl`, `standalone_run.spl`, and `driver_api_compile_single.spl` to `candidate_index_v1` + `VerifiedSourceRefV1`, preserve standalone boundaries, and verify moved-tree reuse after deleting source dir A (T03–T07, T15).
3. **`W4` (SPM `simple-libs-bundle/2` Pilot):** Extend `package-libs-rc.shs`, `tools_gh.spl`, and `qualify-sdk-install.shs` with atomic generation switching, typed interface reads, and source-free import/call/rollback tests (T01, T02, T09, T12).
4. **`W5` (Persistent JIT & TODO 1213 Evidence):** Wire a shipped SMF writer through a supported command, integrate cached objects with strict JIT and tiered promotion, and record independent execution receipts (T08–T13). Do **not** close TODO 1213 with a non-SMF JIT hit.

---

## 5. Verification & T01–T15 Gate Matrix

| Gate | Description | Wave 1 Coverage | Target Wave |
|---|---|---|---|
| T01 | Source-free library install, upgrade, rollback | `J4` retained section reader contract | W4 |
| T02 | SDK generic specialization reuse across projects | — | W4 / W6 |
| T03 | Warm A -> copy B -> delete A & L1 -> L2 hit | `J2` `candidate_index_v1` + `tier_router_publish_l2` | W3 |
| T04 | Changed imports / earlier shadow / symlink / optional module | `J2` ordered probe replay (Vector C) | W1 / W3 |
| T05 | Private body / public layout / macro / compile-time env change | `J1` sidecar deps + `J2` action key | W1 / W3 |
| T06 | Pinned SCV reuse, unrelated revision, dirty overlay, corrupt inventory | `J3` `VerifiedSourceRefV1` & `strict_rehash` | W1 / W3 |
| T07 | Same fast hash / length / coarse mtime, different bytes | `J1` SHA-256 payload check + `J3` strong digest | W1 / W3 |
| T08 | Restart under different address layout with codegen disabled | `J4` `EntryDescriptorV1` validation | W2 / W5 |
| T09 | CPU / ABI / GC / runtime / provider / opt mismatch | `J1` member reuse + `J4` descriptor ABI | W1 / W2 / W4 |
| T10 | Explicit interp, strict JIT without provider, debug, sandbox | `J1` typed policy resolver + `J4` receipt | W1 / W3 |
| T11 | 32 concurrent processes, kill builder mid-publish | — | W5 / W6 |
| T12 | Corrupt/truncated artifact, fake entry, untrusted index | `J1` SHA-256 + `J2` backfill fail-closed + `J4` pre-entry reject | W1 / W2 / W4 |
| T13 | Initializer writes marker then fails; failing `main`; nonzero exit | `J4` `ExecutionFailurePhaseV1` (no post-entry fallback) | W1 / W2 / W5 |
| T14 | Hot reload during active calls, low disk eviction, pinned GC race | — | W6 |
| T15 | Cold vs interp-hit vs native-hit vs cache-off parity | `J4` receipt contract | W3 / W6 |

---

## 6. Mandatory Carbon Review Gate

Every PR (`J0` and `J1`–`J4`) must pass before merge:

1. Non-draft PR targeting `release/1.0.0`, LF-only files, `find doc/06_spec -name '*_spec.spl' | wc -l` == `0`.
2. `sh scripts/audit/direct-env-runtime-guard.shs --working` and `--staged` exit `0`.
3. All new and touched specs pass under `--mode=interpreter` with non-vacuous assertions (output reported in PR comment).
4. Independent read-only Carbon review (`research` subagent) of `gh pr diff <n>` confirms **`0 P0, 0 P1`**.
5. Inspect `gh pr checks <n>` and `gh pr view <n> --comments` (never `--admin` over a genuine failure caused by the PR).
6. Post `gh pr review <n> --comment -F <file>` (avoid inline shell quote escaping), merge via `gh pr merge <n> --admin --merge`, delete remote branch, remove worktree, and kill finished subagent handles.

---

## 7. Wave 1 Merge Log (`release/1.0.0`)

| Lane | PR | Head SHA | Merge SHA | Merged (UTC) | Carbon Review | Notes |
|---|---|---|---|---|---|---|
| J0 | `#21116` | `514b06b7eda` | `eecef9d725a0e78ebdc165bfb3431dd2e9ec0e56` | `2026-12-26T06:19:11Z` | Round 1 fixed EOF wrapper tags; Round 2 `APPROVE (0 P0, 0 P1)` | Design proposal + Carbon parallel plan |
| J1 | `#21122` | `c08089318be` | `e371793dd04a3a54593ec7590f52ffd2bc28144a` | `2026-12-26T06:19:53Z` | `APPROVE (0 P0, 0 P1, 5 P2, 4 P3)` | Script cache policy unification & member verify (`script_cache_facade_spec.spl:133` updated) |
| J2 | `#21118` | `e3d6c451cb7` | `1b209edc287ce4315c8560685e35b1259414984c` | `2026-12-26T06:21:21Z` | Round 1 fixed 2 P1s + 3 P2s; Round 2 `APPROVE (0 P0, 0 P1, 0 P2, 4 P3)` | TierRouter L2 backfill fix, `publish_l2`, `candidate_index_v1` |
| J3 | `#21117` | `301f643dc14` | `fdd34adb53308867771ac9c16b6de5e8058f3d3a` | `2026-12-26T06:15:33Z` | `APPROVE (0 P0, 0 P1, 3 P2/P3 notes)` | SCV `VerifiedSourceRefV1` & pinned zero-rehash lookup |
| J4 | `#21123` | `b842ae5d0bf` | `f5706936007d1222cb8421285e69e0b5e02ccc39` | `2026-12-26T06:20:50Z` | `APPROVE (0 P0, 0 P1, 4 P2, 5 P3)` | `EntryDescriptorV1`, `ExecutionFailurePhaseV1`, retained facade, `SmfCachedOutcomeV1` |

---

## 8. Wave 2 Disjoint Parallel Lanes (`K0`–`K4`, base `d443ce77ce9`)

Wave 2 closes every non-blocking P2 follow-up from Wave 1 and delivers the W2 relocatable-object pre-entry contract, pinned SCV semantic validation bridge, portable `FileAstV1` origin rebinding, and unified `ExecutionCache` cross-directory adapter — all strictly disjoint with zero cross-lane struct coupling (`K4` does not import `jit_cache_witness_v1.spl`).

| Lane | Branch / Worktree | Owned Files (disjoint) | Scope & P2 Closures | Status |
|---|---|---|---|---|
| **K0** | `work/jit-cache-carbon-plan-wave2-20261226` (`C:\dev\wt-jitcache-plan2`) | `doc/03_plan/release/1.0.0/jit_and_cache_carbon_plan_2026-12-26.md` | Record Wave 1 merge SHAs and track Wave 2 (`K1`–`K4`) + P2 closures. | PR pending Carbon review |
| **K1** | `work/jitcache-k1-script-cache-hardening` (`C:\dev\wt-jitcache-k1`) | `src/lib/nogc_sync_mut/script_cache/bg_cache_builder.spl`<br>`src/lib/nogc_sync_mut/script_cache/packed_lib_builder.spl`<br>`test/01_unit/lib/nogc_sync_mut/script_cache/script_cache_payload_and_policy_parity_spec.spl` | Closes `#21122` P2s #1–#5 + key P3s: `_sdn_quote` `\r`/`\n`/`\t` escaping, `strict_payload_hash` optional param, trim + fail-closed unknown format strings, `enqueue_bg_v1` lower-hex + `$META_PATH` rename-failure cleanup, `dep_digest`/`producer_digest` in `script_lib_compute_digest_v1`, `script_lib_pack_v1` `"jir_smf"`. | Running (`jitcache_worker`) |
| **K2** | `work/jitcache-k2-scv-semantic-pinned-bridge` (`C:\dev\wt-jitcache-k2`) | `src/compiler/80.driver/scv/source_witness_v1.spl`<br>`src/compiler/80.driver/cache/scv_semantic_validation_v1.spl`<br>`test/01_unit/lib/scv/verified_source_ref_v1_spec.spl`<br>`test/01_unit/compiler/cache/scv_semantic_validation_pinned_v1_spec.spl` (new) | Closes `#21117` notes (remove double-hash in `scv_pin_and_verify_snapshot_v1`, tighten `object_id` and non-empty field checks) and adds `scv_semantic_validation_pinned_v1` zero-rehash bridge (`source_bytes_hashed == 0` on valid pinned hit). | Running (`jitcache_worker`) |
| **K3** | `work/jitcache-k3-jit-entry-alignment-and-retained-roundtrip` (`C:\dev\wt-jitcache-k3`) | `src/compiler/95.interp/execution/jit_cache_witness_v1.spl`<br>`src/compiler/95.interp/load_facade/interpreter_load_facade_v1.spl`<br>`src/compiler/80.driver/driver_api_interpret.spl`<br>`test/01_unit/compiler/interp/jit_entry_descriptor_and_receipt_v1_spec.spl`<br>`test/01_unit/compiler/80.driver/execution_cache_receipt_and_pre_entry_v1_spec.spl` | Closes `#21123` P2s #1–#4: `EntryDescriptorV1.alignment` + blank `init_symbols` check, `ExecutionCacheReceiptV1.init_calls` (T13), `smf_cached_classify_typed_outcome_v1` (no string parsing on `PostEntry`), duplicate `selected_sections` rejection, happy-path pinned-archive roundtrip test, plus pure W2 `ExecutableObjectContractV1` pre-entry validator. | Running (`jitcache_worker`) |
| **K4** | `work/jitcache-k4-origin-rebinding-and-exec-cache-adapter` (`C:\dev\wt-jitcache-k4`) | `src/compiler/10.frontend/cache_artifact/file_ast_origin_rebind_v1.spl` (new)<br>`src/compiler/80.driver/cache/execution_cache_adapter_v1.spl` (new)<br>`test/01_unit/compiler/frontend/file_ast_origin_rebind_v1_spec.spl` (new)<br>`test/01_unit/compiler/cache/execution_cache_adapter_v1_spec.spl` (new) | Pure frontend `FileAstV1` origin rebinding + unified `ExecutionCache` cross-directory adapter composing `TierRouter`, `candidate_index_v1`, `source_witness_v1`, and origin rebinding (exercising T03/T04/T06/T10/T12 with `no_compile_guard`, `ReadOnly`/`Off`, and `source_bytes_hashed == 0`). | Running (`jitcache_worker`) |

### Wave 2 Merge Log (`release/1.0.0`)

| Lane | PR | Head SHA | Merge SHA | Merged (UTC) | Carbon Review | Notes |
|---|---|---|---|---|---|---|
| K0 | `#21131` | `58188e1ff03` | `55365ace920d1eff287f92b6ce0e3a72f89a74c9` | `2026-12-26T06:32:57Z` | `APPROVE (0 P0, 0 P1, 0 P2, 2 P3)` | Wave 1 merge log + Wave 2 plan |
| K1 | `#21135` | `6faa65a953a` | `636ff8bbbd9e5f7b3a3b89f8195946afc8904428` | `2026-12-26T06:29:40Z` | `APPROVE (0 P0, 0 P1, 0 P2, 1 P3)` | Script cache P2 hardening |
| K2 | `#21136` | `dbee357c8ad` | `6d9ebbb6ad97cc2c7d4461a56c0459da3104548e` | `2026-12-26T06:33:06Z` | `APPROVE (0 P0, 0 P1, 2 P2, 3 P3)` | SCV pinned zero-rehash semantic bridge |
| K3 | `#21139` | `4eef251dcdb` | `44f8e9155548be96ff3048414f6db896f8c479a4` | `2026-12-26T06:33:24Z` | `APPROVE (0 P0, 0 P1, 1 P2, 3 P3)` | Entry alignment, T13 `init_calls`, W2 object contract, retained roundtrip |
| K4 | `#21133` | `10d88d2b541` | `2cc28937e7db0ef6f457463eeef369e9cd182b38` | `2026-12-26T06:33:15Z` | Round 1 fixed 2 P1s; Round 2 `APPROVE (0 P0, 0 P1, 2 P2, 4 P3)` | `FileAstV1` origin rebinding + `ExecutionCache` cross-dir adapter |

---

## 9. Wave 3 Disjoint Parallel Lanes (`M0`–`M4`, base `78771eabf8b`)

Wave 3 closes every non-blocking Wave 2 P2 follow-up and delivers the tiered JIT persistent probe + safe generation retirement, SCV/ExecutionCache hardening + `explain`, SPM `simple-libs-bundle/2` pilot, and pure CLI cache controls contract (zero cross-lane coupling; `M2`/`M3`/`M4` do not import `jit_cache_witness_v1.spl` or `tiered_jit_manager.spl`).

| Lane | Branch / Worktree | Owned Files (disjoint) | Scope & Wave 2 P2 Closures | Status |
|---|---|---|---|---|
| **M0** | `work/jit-cache-carbon-plan-wave3-20261226` (`C:\dev\wt-jitcache-plan3`) | `doc/03_plan/release/1.0.0/jit_and_cache_carbon_plan_2026-12-26.md` | Record Wave 2 merge SHAs and track Wave 3 (`M1`–`M4`). | PR pending Carbon review |
| **M1** | `work/jitcache-m1-tiered-jit-persistent-probe` (`C:\dev\wt-jitcache-m1`) | `src/compiler/95.interp/execution/jit_cache_witness_v1.spl`<br>`src/compiler/95.interp/execution/tiered_jit_manager.spl`<br>`test/01_unit/compiler/interp/jit_entry_descriptor_and_receipt_v1_spec.spl`<br>`test/01_unit/compiler/interp/tiered_jit_persistent_probe_v1_spec.spl` (new) | Closes `#21139` P2 #1 (`entry_sec.offset % alignment == 0`) & trimmed duplicate section names; adds `probe_persistent_candidate_v1` (before `_ensure_jit()`), honest `admit_profile_promotion_v1`, T14 `retire_generation_v1`, and action+provider failure tracking. | Running (`jitcache_worker`) |
| **M2** | `work/jitcache-m2-scv-and-exec-cache-hardening` (`C:\dev\wt-jitcache-m2`) | `src/compiler/80.driver/cache/scv_semantic_validation_v1.spl`<br>`src/compiler/80.driver/cache/execution_cache_adapter_v1.spl`<br>`test/01_unit/compiler/cache/scv_semantic_validation_pinned_v1_spec.spl`<br>`test/01_unit/compiler/cache/execution_cache_adapter_v1_spec.spl` | Closes `#21136` P2s #1–#2 (substitute `pinned.snapshot` to provider + forged-handle checks) and `#21133` P2s #1–#2 (pre-write 8 MiB payload cap + `candidate-index-v1.lock` T11 coordination); adds read-only `execution_cache_explain_v1` + SDN renderer. | Running (`jitcache_worker`) |
| **M3** | `work/jitcache-m3-spm-compiled-bundle-v2` (`C:\dev\wt-jitcache-m3`) | `src/app/spm/compiled_bundle_v2.spl` (new)<br>`test/01_unit/app/spm/compiled_bundle_v2_spec.spl` (new) | Design §7 `simple-libs-bundle/2` manifest validation, 8-field variant matching, atomic generation install/rollback, and source-free import resolution (T01/T09/T12). | Running (`jitcache_worker`) |
| **M4** | `work/jitcache-m4-cli-cache-controls-contract` (`C:\dev\wt-jitcache-m4`) | `src/app/cli/cache_cli_contract_v1.spl` (new)<br>`test/01_unit/app/cli/cache_cli_contract_v1_spec.spl` (new) | Pure CLI cache controls contract (`--cache=read-write\|read-only\|off`, `--cache-no-compile-guard`, `--engine=auto\|interp\|jit\|native`, `explain/warm/stats/verify`, SDN default / JSON opt-in, T10/T15). | Running (`jitcache_worker`) |

### Wave 3 Merge Log

| Lane | PR | Merge SHA | Carbon Review | Notes |
|---|---|---|---|---|
| M0 | TBD | TBD | Pending | Wave 2 merge log + Wave 3 plan |
| M1 | TBD | TBD | Pending | Tiered JIT persistent probe, T14 retirement, `K3` P2 closure |
| M2 | TBD | TBD | Pending | SCV/ExecutionCache P2 hardening + `explain` |
| M3 | TBD | TBD | Pending | SPM `simple-libs-bundle/2` pilot |
| M4 | TBD | TBD | Pending | Pure CLI cache controls contract |

### Remaining Wave 4 Queue (After Wave 3 Merges)
- Real Cranelift `ObjectModule` emission & single-integer-fn execution with codegen disabled (T08, T12, T13).
- CLI `driver_api_interpret.spl` / `standalone_run.spl` / `driver_api_compile_single.spl` opt-in wiring to `execution_cache_adapter_v1` & `cache_cli_contract_v1`.
- SPM `tools_gh.spl` / `package-libs-rc.shs` / `qualify-sdk-install.shs` wiring to `compiled_bundle_v2`.
- Shipped SMF writer + admitted manifest + callable SMF entry for TODO 1213 (do not close with non-SMF JIT hits).
- Address pre-existing `src/compiler/95.interp/load_facade/facade.spl` gap (`interpreter_load_facade_spec.spl` / `interpreter_load_facade_contract_test.shs`).
- Optional P3 items: manifest-digest manifest addressing in `cas_store.spl` (atomic index-last publish), `sha256_lower_hex_valid` on `producer_digest`, `candidate_probe_valid_v1` NUL/`.`/`//` checks, best partial-reuse return in `candidate_index_replay_v1`, and `source_inventory.lock` refresh.
