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
6. Post `gh pr review <n> --comment -b "<verified summary>"`, merge via `gh pr merge <n> --admin --merge`, delete remote branch, remove worktree, and kill finished subagent handles.

---

## 7. Merge Log (Updated as Lanes Land)

| Lane | PR | Merge SHA | Carbon Review | Notes |
|---|---|---|---|---|
| J0 | TBD | TBD | Pending | Design proposal + Carbon parallel plan |
| J1 | TBD | TBD | Pending | Script cache policy unification & member verify |
| J2 | TBD | TBD | Pending | TierRouter L2 backfill fix, `publish_l2`, `candidate_index_v1` |
| J3 | TBD | TBD | Pending | SCV `VerifiedSourceRefV1` & pinned zero-rehash lookup |
| J4 | TBD | TBD | Pending | `EntryDescriptorV1`, `ExecutionFailurePhaseV1`, retained facade, `SmfCachedOutcomeV1` |
