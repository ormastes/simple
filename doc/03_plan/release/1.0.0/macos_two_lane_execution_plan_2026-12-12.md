# Simple release/1.0.0 — macOS two-lane execution plan

**Pinned snapshot:** 2026-12-12 09:08 KST — [c466f9d0](https://github.com/ormastes/simple/commit/c466f9d06e9a8eff7805dc4d562f39845fc06db1).
**Primary owner:** Native macOS ARM64 / M4 lead.
**Status:** Proposed assignment, not an active claim. No tracker edits, acceptance execution or release approval are implied.

## 1. Scope and counts
Own Darwin/Mach-O, Apple ARM64 producer, native process policy and system APIs, Metal and Mac GUI acceptance. Use shared fixes from Linux and keep native Mac evidence on Mac.
**30 unresolved records: 18 bugs + 12 TODOs.** Each assigned record appears exactly once in one of two lanes. The 46 residual special/multi-host items are excluded; see the Linux plan appendix for the exact coordination register. Linked TODO and bug records remain separate IDs but share implementation and acceptance evidence where applicable.

| Lane | Bugs | TODOs | Total | Purpose |
|---|---:|---:|---:|---|
| A | 12 | 6 | 18 | Fix with bootstrap / matching producer |
| B | 6 | 6 | 12 | Parallel fix or evidence-backed done |
| Total | 18 | 12 | 30 | |

| Priority | A bugs | A TODOs | B bugs | B TODOs | Total |
|---|---:|---:|---:|---:|---:|
| P0 | 1 | 1 | 0 | 0 | 2 |
| P1 | 4 | 3 | 0 | 2 | 9 |
| P2 | 2 | 2 | 3 | 2 | 9 |
| P3 | 5 | 0 | 3 | 2 | 10 |
| Other | 0 | 0 | 0 | 0 | 0 |

| Status | A bugs | A TODOs | B bugs | B TODOs | Total |
|---|---:|---:|---:|---:|---:|
| Open | 2 | 1 | 4 | 2 | 9 |
| Blocked | 1 | 5 | 0 | 4 | 10 |
| Wait verification | 9 | 0 | 2 | 0 | 11 |
| In progress | 0 | 0 | 0 | 0 | 0 |
| Other | 0 | 0 | 0 | 0 | 0 |

### Assignment rules and limitations
Host assignment uses explicit scopes, host tags, platform-debt index, current acceptance notes and targeted review of mixed-host records; common work defaults to Linux. Lane A captures explicit stage/seed/qualified-producer gates, producer-affecting source fixes, and native acceptance requiring a matching artifact. Lane B is parallel source work, independent verification, closure review or dependency follow-up where no confirmed bootstrap gate was identified. This is conservative text-and-scope routing; some historical stage references may no longer be necessary. It is not proof of minimum stage or closure readiness. Review each owning tracker/report and current artifact. Transfer a record exactly once when a new gate is confirmed; never claim both lanes.

## 2. Host preflight
Native macOS ARM64/M4; exact Apple toolchain and SDK; actual Metal/UI environment and authorized signing identities/entitlements where required. No Linux/QEMU or seed substitution for native Mac acceptance.

- Start with source-matched Phase 2/3/4 evidence. Identify the minimum affected stage before rebuilding any earlier stage.
- Keep Mach-O and Apple ARM64 ABI artifacts isolated from Linux/Windows. Metal and live Mac process/GUI acceptance run on the actual Mac.
- Signing-dependent criteria remain blocked until the correct authorized identity or entitlement is available.
- P0 TODO #320: jobs=8, peak RSS below 1,000,000,000 bytes on the source-matched producer. The paired Stage-3 full-graph HIR bug requires native Mac verification.

Capture host/triple, pinned Git SHA, compiler/backend/SDK identities, exact artifact digests, profile/mode, CPU, free memory/disk and resource budgets. Baseline build time, peak RSS, storage and correctness. Reuse repository bootstrap, build runner, SCV/SPipe, Carbon owner packs, SSpec and traceability; no duplicate infrastructure. Do not regress performance, memory, storage or reliability.

## 3. Lane A — fix with bootstrap
**One bootstrap controller per environment.** Parallel source repair within the lane must use disjoint claimed scopes and freeze producer source before admission. Use the canonical approved bootstrap path, dry-run and identity checks. Do not bypass protected gates or use stale/substitute binaries.

| Wave | Work and exit gate |
|---|---|
| A0 — reconcile | Refresh release pin, canonical merged tracker, reports, current PRs and live claims. Reuse admissible source-matched stage artifacts; identify earliest affected stage and shared dependencies. |
| A1 — seed / front-end | Batch compatible claimed Rust seed or producer fixes before one pinned Phase 1 admission. Run focused differentiating tests and independent regression controls; Phase 1 only if required. |
| A2 — Phase 2 | Qualify the required trusted compiler; run relevant existing stage/compiler matrix, compile/link/runtime checks and identity gates. Stop on actual blockers and repair the accountable owner. |
| A3 — Phase 3 | Qualify source-matched self-hosted debug/native compiler, applicable backend, object/link and runtime paths. Record timing, peak RSS, artifact identities and cache receipts. |
| A4 — Phase 4 | Admit release compiler/full CLI/test runner. Batch compatible native and verification-pending work against the qualified producer; evaluate every original criterion independently. |
| A5 — conditional later stages | Phase 5 tools and Phase 6/7 only for items requiring those artifacts, linkers or backends. Reuse only provenance-matched cache objects. |
| A6 — close or hold | Record each actual PASS/FAIL/BLOCKED outcome and evidence; synchronize canonical report and tracker via approved owner tooling. Failed or incomplete criteria remain non-terminal. |

Incoming shared source changes during a build must not alter the frozen producer. Evaluate receipt invalidation and stage them for the next pinned wave. Reuse unaffected qualified artifacts and do not repeat successful tests solely for duplicate receipts. Bound recovery cycles and escalate persistent blockers to the owner.

## 4. Lane B — parallel fix or done
Operate on an isolated worktree and disjoint source scope while Lane A builds. Prefer P0/P1, existing landed-fix verification, and straightforward independent fixes. Use a pre-existing qualified product artifact if permitted by the acceptance contract; seed evidence only for a test that explicitly accepts it.

| Status | Parallel action | Closure / handoff rule |
|---|---|---|
| Open | Triage actual source and acceptance; claim; implement root correction and repair/add differentiating regression. | Close only after all original criteria pass. If a producer rebuild is necessary, transfer ID and source commit to A. |
| In progress | Honor live claims and resolve current PR/owner/evidence first. | No duplicate implementation, premature takeover or repeated PASS. |
| Wait verification | Check landed fix, artifact/source identity, and existing evidence; run only missing accepted validation. | Close only with qualifying evidence; if relevant producer unavailable, transfer to A. |
| Blocked | Resolve named dependency or record concrete owner, resume gate and remaining criterion. | Retain blocked status until prerequisite actually exists; transfer only for producer gate. |
| Other | Review deferred, cannot-reproduce, duplicate or obsolete candidates with owner. | No automatic close/delete; approved retirement requires documented disposition and linked obligations preserved. |

Lane B must not steal the bootstrap memory reservation. Keep independent source, test, documentation and metadata work moving; source fixes may land before A but cannot be called done when native proof is missing. Maintain transfer records (ID, old/new lane, reason, source commit, remaining criterion).

## 5. Priority and scheduling
Start the P0 Stage-3 full-graph HIR bug and TODO #320 first, then P1 native process, Metal and other Mac host gates.

1. Preflight: refresh counts, live claims, stage provenance, toolchains and external prerequisites.
2. P0: execute both lanes concurrently within resource limits; reconcile P1 dependency owners during bootstrap.
3. P1: batch compatible producer changes/native tests; parallel lane verifies landed fixes and source-independent work.
4. P2/P3: order by dependency fan-out, subsystem and acceptance compatibility; share test campaigns without duplicate builds.
5. Daily checkpoint: report actual terminal transitions by verified/obsolete/duplicate reason; new/reopened, blocked, pending verification and active claims; stage time/RSS/disk and regression results. Do not count a source-only change as closure.

### Coordination across the three environment plans
- Generic source fixes are implemented once in the common owner, default Linux. Windows and Mac own platform-specific sources and native qualification. Share source commits and artifact-bound evidence, not parallel forks.
- Each acceptance has a primary owner, exact source SHA and host/target/backend. Use a handoff ledger keyed by tracker, ID, acceptance ID, target and source SHA. Confirm active PR/claim before starting.
- Multi-platform parent records (including TODO #725) remain in the residual coordination queue. Each host supplies its required receipts; the parent closes only after the full original matrix qualifies. Special physical boards, TRACE32 and GPU/display criteria are not substituted.
- The assignment is primary host routing, not exclusive acceptance authority for portable code. Preserve other target-consumer obligations.

## 6. Definition of done and tracker integrity
Record tracker ID, owner, priority, canonical status, original acceptance criterion, producer stage, source SHA, host/triple, backend/profile, artifact digest, test identity, real exit status, assertion counts, logs/receipt and reviewer. Preserve original differentiating acceptance and distinct prevention evidence where closure policy requires them. Never use source-text proxy PASS, unrelated green test, skipped assertions, fallback engine or stale binary as product evidence. For security-sensitive records use authorized defensive remediation and safe validation; do not initiate attack or exploit reproduction workflows.

Bug DB: legacy file is frozen under shard mode; use official read-only merged/count reporting, approved claim/shard/closure tools, and integrity checks for writes. TODO DB: retain stable numeric IDs and valid flags; synchronize owning report/source marker. Disappearing source text is not closure evidence. Only actual terminal transitions count as done. No physical purge without separately proven data-error authorization.

## 7. Exact primary work registers
IDs below are assignments, not active claims. Last claim-state is historical at this pin, not proof of liveness. Gate text is routing guidance, not new acceptance criteria. Titles are shortened only for navigation; refer to the original owning record.

### Lane A — fix with bootstrap (18 records)

| Tracker | ID | Priority | Status at pin | Routing reason / minimum-gate review | Last claim | Title / locator |
|---|---|---:|---|---|---|---|
| bug | `stage3_macos_full_graph_hir_sigsegv_2026_09_21` | P0 | fix-implemented-verification-pending | staged bootstrap evidence; minimum referenced Phase 2–7; confirm | released | macOS Stage3 full-graph HIR crashes with SIGSEGV after 104 of 848 modules |
| todo | `320` | P0 | blocked | staged bootstrap evidence; minimum referenced Phase 2–7; confirm | none | Qualify macOS jobs=8 below 1000000000 bytes: SCV scratch/cold-batch fixes reduced the focused compile t… |
| bug | `macos_bootstrap_capsule_duplicate_native_all_exports_2026_10_12` | P1 | verification_pending | seed / Phase 1 producer; Phase 1 plus affected downstream stages | none | macOS Stage2 bootstrap capsule duplicates native-all ABI file and snapshot providers |
| bug | `phase1_test_monitor_session_escape_2026_10_05` | P1 | verification_pending | seed / Phase 1 producer; Phase 1 plus affected downstream stages | none | Phase1 seed test monitor escapes admitted bootstrap resource session \| 2026-11-09: D… |
| bug | `process_session_enumeration_errors_report_empty_2026_11_15` | P1 | verification_pending | native qualification / producer; qualified native artifact; rebuild only if absent or stale | waiting_verify | Session enumeration discards inspection errors and can report an empty session |
| bug | `test_runner_ulimit_caps_unusable_on_macos_2026-09-05` | P1 | fix-implemented-verification-pending | staged bootstrap evidence; minimum referenced Phase 2–7; confirm | none | macOS safe-mode per-UID process cap starves child forks; source policy fixed and Phase 2 … |
| todo | `1103` | P1 | open | qualified producer / self-hosted CLI; earliest affected stage; admitted artifact | none | (macos-arm64-slim-rc) Run remaining macOS darwin-arm64 11-binary core-host-slim RC build + local deploy… |
| todo | `321` | P1 | blocked | staged bootstrap evidence; minimum referenced Phase 2–7; confirm | none | Verify macOS default and explicit max-procs policy plus safe-mode no-limits with source-matched Phase 2… |
| todo | `415` | P1 | blocked | staged bootstrap evidence; minimum referenced Phase 2–7; confirm | none | Run macos_process_live_spec.spl and the Phase2-produced native process-live fixture with absent and pre… |
| bug | `llm_caret_native_closure_admission_2026-08-11` | P2 | verification_pending | staged bootstrap evidence; minimum referenced Phase 2–7; confirm | released | Pure-Simple simple_core FS/terminal/thread ABI gaps and gui_metal import fixed with fail-… |
| bug | `stage3_resume_darwin_rss_cap_and_self_count_admission_traps_2026-11-13` | P2 | fix-implemented-verification-pending | staged bootstrap evidence; minimum referenced Phase 2–7; confirm | none | Stage-3 resume on macOS: hardcoded 6.5 GiB tree-RSS default (resume-stage3-from-admitted.… |
| todo | `342` | P2 | blocked | staged bootstrap evidence; minimum referenced Phase 2–7; confirm | none | Qualify profile-switchable container semantics, target-matched feedback, and NFRs on macOS |
| todo | `868` | P2 | blocked | staged bootstrap evidence; minimum referenced Phase 2–7; confirm | none | macOS: reproduce the self-hosted Stage-2 symbol-table HirType use-after-free during MIR lowering on aar… |
| bug | `bootstrap_macos_blocked_seed_compile_and_linux_only_stage3_authority_2026-09-06` | P3 | verification_pending | seed / Phase 1 producer; Phase 1 plus affected downstream stages | waiting_verify | macOS bootstrap blocked at origin/main: seed compile break + Linux-only Stage-3 authority… |
| bug | `macos_test_runner_blocked_inline_unsafe_and_wrong_deploy_slot_2026-08-31` | P3 | verification_pending | staged bootstrap evidence; minimum referenced Phase 2–7; confirm | waiting_verify | CORRECTION (2026-08-31, after this record was drafted) |
| bug | `stage2_link_undefined_cpu_probe_and_surface_symbols_2026-09-13` | P3 | open | staged bootstrap evidence; minimum referenced Phase 2–7; confirm | released | Site 17: Stage 2 fails to LINK — 6 undefined symbols on aarch64-apple-darwin |
| bug | `stage3_selfhost_zerokind_compile_specialized_template_release_macos_2026-09-05` | P3 | open | staged bootstrap evidence; minimum referenced Phase 2–7; confirm | released | Stage 3 self-host fails: E-MIR-TYPE-ZeroKind on 'compile_specialized_template_release' sc… |
| bug | `self_hosted_symbol_table_hirtype_garbage_at_rest_2026-08-31` | P3 | blocked | staged bootstrap evidence; minimum referenced Phase 2–7; confirm | released | blocked: macOS-aarch64 use-after-free during lowering; classify-fail-open hypothesis refu… |

### Lane B — parallel fix or done (12 records)

| Tracker | ID | Priority | Status at pin | Routing reason / minimum-gate review | Last claim | Title / locator |
|---|---|---:|---|---|---|---|
| todo | `292` | P1 | blocked | dependency follow-up; resolve named blocker; transfer if producer gate found | none | NO Metal device evidence exists on this machine, so no |
| todo | `960` | P1 | deferred (post-1.0.0, owner 2026-12-13) | dependency follow-up; resolve named blocker; transfer if producer gate found | none | Qualify macOS release maintenance matrix |
| bug | `macos_vulkan_2d_vector_font_empty_batch_native_fault_2026-07-26` | P2 | verification_pending | verification / closure review; existing qualified artifact; transfer if rebuild needed | none | Vulkan 2D vector-font path faults natively on an empty draw batch |
| bug | `gui_winit_window_not_registered_window_server_2026-07-06` | P2 | open | parallel source / triage; focused SSpec; confirm no producer gate | released | winit window composites on macOS but has no Aqua activation so clicks and drags never land |
| bug | `native_backend_spec_compile_killed_wall_timeout_macos_2026-10-30` | P2 | open | parallel source / triage; focused SSpec; confirm no producer gate | none | test_runner_native_backend_spec: native compile hits the 120 s test deadline on macOS (20… |
| todo | `1157` | P2 | open | parallel source / triage; focused SSpec; confirm no producer gate | none | [host: macos] re-run test_runner_native_backend_spec on macOS for the original wall-timeout acceptance;… |
| todo | `507` | P2 | blocked | dependency follow-up; resolve named blocker; transfer if producer gate found | none | BLOCKED: 28 still-red assertions in gui_renderdoc_feature_coverage_status_spec.spl await owner decision… |
| bug | `wm_scene_css_render_perf` | P3 | verification_pending | verification / closure review; existing qualified artifact; transfer if rebuild needed | waiting_verify | WM scene CSS pixel render too slow above 10000 px; path capped by |
| bug | `gpu_glyph_rasterization_gpu_deferred_no_device_2026-09-06` | P3 | open | parallel source / triage; focused SSpec; confirm no producer gate | none | GPU glyph rasterization is NOT-STARTED on Vulkan and Metal; deferred for want of a device |
| bug | `macos_full_cli_gui_admission_process_proof_2026-07-27` | P3 | open | parallel source / triage; focused SSpec; confirm no producer gate | released | macOS GUI admission source contracts pass; live Endpoint Security signing evidence remain… |
| todo | `1150` | P3 | open | parallel source / triage; focused SSpec; confirm no producer gate | none | Implement and qualify the macOS CRT lifecycle: dyld owns __mod_init_func/__mod_term_func, __spl_exit ca… |
| todo | `325` | P3 | blocked | dependency follow-up; resolve named blocker; transfer if producer gate found | none | TODO 652 — Admit Metal MSL ProcessingIR and Drawing Readback on macOS [registration priority untriaged;… |

## Sources and reconciliation
- Pinned sharded bug DB `doc/08_tracking/bug/db`, legacy `doc/08_tracking/bug/bug_db.sdn`, and the official read-only merged/count script `scripts/check/bug-db-shard.shs` (all at `c466f9d06e9`): both status tables counted with shard overlays.
- Pinned TODO DB `doc/08_tracking/todo/todo_db.sdn`.
- `unresolved_todo_bug_resolution_plan_2026-12-11.md`, `inputs_2026-12-07/platform_debt_index.sdn`, `unresolved_todo_bug_verification_review_2026-12-11.md` (this directory). Planning context is subordinate to pinned tracker and owner criteria.
- Full snapshot: 938 bugs + 416 TODOs = 1,354 unresolved. Primary assignments: Linux 841 bugs/347 TODOs; Windows 58/32; macOS 18/12; residual 21/25. Refresh against current release before execution; reconcile every new/removed/reopened or status-changed ID and preserve live ownership.
