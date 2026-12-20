# Simple release/1.0.0 — Windows two-lane execution plan

**Pinned snapshot:** 2026-12-12 09:08 KST — commit `c466f9d06e9a8eff7805dc4d562f39845fc06db1`.
**Primary owner:** Native Windows x86-64 lead.
**Status:** Proposed assignment, not an active claim. No tracker edits, acceptance execution or release approval are implied.
Sibling plans: `plan2_p0_p1_release_priority_parallel_2026-12-11.md`, `plan3_special_environment_bootstrap_2026-12-11.md`, `plan4_common_bootstrap_linux_plan_2026-12-11.md`, `macos_two_lane_execution_plan_2026-12-12.md`.

## 1. Scope and counts
Own Win32 process/filesystem behavior, Windows path normalization, COFF, native startup/performance, host-specific build/toolchain failures and Windows acceptance. Consume shared fixes rather than forking common logic.

**89 unresolved records: 57 bugs + 32 TODOs.** Each record appears exactly once in one of two lanes. The 46 residual special/multi-host items are excluded; reconcile them with the Linux/common owner before execution. One status-open but `valid=false` T32 record at the pin is also excluded. Linked TODO and bug records remain separate IDs but share implementation and acceptance evidence where applicable.

| Lane | Bugs | TODOs | Total | Purpose |
|---|---:|---:|---:|---|
| A | 30 | 14 | 44 | Fix with bootstrap / matching producer |
| B | 27 | 18 | 45 | Parallel fix or evidence-backed done |
| Total | 57 | 32 | 89 | |

| Priority | A bugs | A TODOs | B bugs | B TODOs | Total |
|---|---:|---:|---:|---:|---:|
| P0 | 0 | 0 | 0 | 0 | 0 |
| P1 | 11 | 10 | 7 | 4 | 32 |
| P2 | 16 | 2 | 15 | 9 | 42 |
| P3 | 3 | 2 | 5 | 5 | 15 |

| Status | A bugs | A TODOs | B bugs | B TODOs | Total |
|---|---:|---:|---:|---:|---:|
| Open | 5 | 1 | 8 | 2 | 16 |
| Blocked | 0 | 12 | 1 | 16 | 29 |
| Wait verification | 25 | 0 | 18 | 0 | 43 |
| In progress | 0 | 1 | 0 | 0 | 1 |

### Assignment rules and limitations
Host assignment uses explicit scopes, host tags, platform-debt index, current acceptance notes and targeted review of mixed-host records; common work defaults to Linux. Lane A = explicit stage/seed/qualified-producer gates, producer-affecting source fixes, native acceptance needing a matching artifact. Lane B = parallel source work, independent verification, closure review or dependency follow-up with no confirmed bootstrap gate. This is conservative text-and-scope routing, not proof of minimum stage or closure readiness. Review each owning tracker/report and current artifact. Transfer a record exactly once when a new gate is confirmed; never claim both lanes.

## 2. Host preflight
Native Windows x86-64; LLVM-MinGW UCRT/GNU and MSVC toolchains if required; separate native PowerShell and Git Bash/MSYS paths; WSL only for explicitly WSL-specific criteria. Separate producer/evidence roots.

- Do not mix GNU/LLVM-MinGW and MSVC object/cache/runtime ABI artifacts. Pin exact triple, SDK, compiler and linker.
- Exercise Windows native path, process, filesystem, permissions, packaging, GUI and startup acceptance on Windows. Use Git Bash/MSYS where criteria demand its boundary behavior.
- Do not substitute WSL or a cross-compiled COFF artifact for native Windows execution.
- #986 WSL recovery: coordinate operator and host recovery; no destructive repair without authorization. #1136 requires its reserved native Windows producer and evidence lane.

Capture host/triple, pinned Git SHA, compiler/backend/SDK identities, artifact digests, profile/mode, CPU, free memory/disk and resource budgets. Baseline build time, peak RSS, storage and correctness. Reuse repository bootstrap, build runner, SCV/SPipe, Carbon owner packs, SSpec and traceability; no duplicate infrastructure. Do not regress performance, memory, storage or reliability.

## 3. Lane A — fix with bootstrap
**One bootstrap controller per environment.** Parallel source repair within the lane uses disjoint claimed scopes and freezes producer source before admission. Use the canonical approved bootstrap path, dry-run and identity checks. No bypassing protected gates, no stale/substitute binaries.

| Wave | Work and exit gate |
|---|---|
| A0 — reconcile | Refresh release pin, canonical merged tracker, reports, PRs and live claims. Reuse admissible source-matched stage artifacts; identify earliest affected stage and shared dependencies. |
| A1 — seed / front-end | Batch compatible claimed Rust seed/producer fixes before one pinned Phase 1 admission. Focused differentiating tests + independent regression controls; Phase 1 only if required. |
| A2 — Phase 2 | Qualify the required trusted compiler; run relevant stage/compiler matrix, compile/link/runtime checks and identity gates. Stop on actual blockers; repair the accountable owner. |
| A3 — Phase 3 | Qualify source-matched self-hosted debug/native compiler, backend, object/link and runtime paths. Record timing, peak RSS, artifact identities, cache receipts. |
| A4 — Phase 4 | Admit release compiler/full CLI/test runner. Batch compatible native and verification-pending work against the qualified producer; evaluate every original criterion independently. |
| A5 — conditional later stages | Phase 5 tools and Phase 6/7 only for items requiring those artifacts/linkers/backends. Reuse only provenance-matched cache objects. |
| A6 — close or hold | Record each PASS/FAIL/BLOCKED outcome with evidence; sync canonical report and tracker via approved owner tooling. Failed/incomplete criteria stay non-terminal. |

Incoming shared source changes during a build must not alter the frozen producer. Evaluate receipt invalidation; stage them for the next pinned wave. Reuse unaffected qualified artifacts; do not repeat successful tests solely for duplicate receipts. Bound recovery cycles; escalate persistent blockers to the owner.

## 4. Lane B — parallel fix or done
Isolated worktree, disjoint source scope, while Lane A builds. Prefer P0/P1, landed-fix verification, and straightforward independent fixes. Use a pre-existing qualified product artifact if the acceptance contract permits; seed evidence only where the test explicitly accepts it.

| Status | Parallel action | Closure / handoff rule |
|---|---|---|
| Open | Triage actual source and acceptance; claim; implement root correction; repair/add differentiating regression. | Close only after all original criteria pass. If a producer rebuild is needed, transfer ID + source commit to A. |
| In progress | Honor live claims; resolve current PR/owner/evidence first. | No duplicate implementation, premature takeover or repeated PASS. |
| Wait verification | Check landed fix, artifact/source identity, existing evidence; run only missing accepted validation. | Close only with qualifying evidence; if producer unavailable, transfer to A. |
| Blocked | Resolve named dependency or record concrete owner, resume gate and remaining criterion. | Stay blocked until prerequisite exists; transfer only for a producer gate. |
| Other | Review deferred/cannot-reproduce/duplicate/obsolete candidates with owner. | No automatic close/delete; retirement needs documented disposition, linked obligations preserved. |

Lane B must not steal the bootstrap memory reservation. Source fixes may land before A but are not done without native proof. Keep transfer records (ID, old/new lane, reason, source commit, remaining criterion).

## 5. Priority and scheduling
No P0 exclusively Windows at the pin; prioritize P1 native producer and platform-only gates. Preserve existing owner claims and the reserved Windows campaign.

1. Preflight: refresh counts, live claims, stage provenance, toolchains, external prerequisites.
2. P0: both lanes concurrently within resource limits; reconcile P1 dependency owners during bootstrap.
3. P1: batch compatible producer changes/native tests; parallel lane verifies landed fixes and source-independent work.
4. P2/P3: order by dependency fan-out, subsystem and acceptance compatibility; share test campaigns without duplicate builds.
5. Daily checkpoint: actual terminal transitions by verified/obsolete/duplicate reason; new/reopened, blocked, pending verification, active claims; stage time/RSS/disk; regressions. Source-only change is not closure.

### Coordination across the three environment plans
- Generic fixes are implemented once in the common owner (default Linux). Windows/Mac own platform-specific sources and native qualification. Share source commits and artifact-bound evidence, not forks.
- Each acceptance has a primary owner, exact source SHA and host/target/backend. Handoff ledger keyed by tracker, ID, acceptance ID, target, source SHA. Confirm active PR/claim before starting.
- Multi-platform parent records (incl. TODO #725) stay in the residual coordination queue; each host supplies its receipts; the parent closes only after the full original matrix qualifies. Boards, TRACE32, GPU/display criteria are not substituted.
- Assignment is primary host routing, not exclusive acceptance authority for portable code.

## 6. Definition of done and tracker integrity
Record tracker ID, owner, priority, canonical status, original acceptance criterion, producer stage, source SHA, host/triple, backend/profile, artifact digest, test identity, real exit status, assertion counts, logs/receipt, reviewer. Preserve original differentiating acceptance and distinct prevention evidence where closure policy requires. Never use source-text proxy PASS, unrelated green test, skipped assertions, fallback engine or stale binary as product evidence. Security-sensitive records: authorized defensive remediation and safe validation only.

Bug DB: legacy file is frozen under shard mode; use `scripts/check/bug-db-shard.shs` read-only merged/count reporting, approved claim/shard/closure tools, integrity checks for writes. TODO DB: stable numeric IDs, valid flags; sync owning report/source marker. Disappearing source text is not closure evidence. Only actual terminal transitions count. No physical purge without separately proven data-error authorization.

## 7. Work registers
IDs are assignments, not active claims. Last-claim is historical at the pin. Titles shortened; refer to the owning record. Gate abbreviations: **S** = staged bootstrap evidence (min Phase 2–7, confirm); **Q** = qualified producer / self-hosted CLI (earliest affected stage, admitted artifact); **N** = native qualification (rebuild only if absent/stale); **P1s** = seed / Phase 1 + downstream; **PSF** = producer-affecting source fix.

### Lane A — fix with bootstrap (44)

| Tr | ID | Pri | Status | Gate | Claim | Title |
|---|---|---|---|---|---|---|
| bug | `BUG-STAGE3-RESUME-SOURCE-POLICY-20261011` | P1 | verif_pending | S | released | Stage3 resume discards authenticated source composition and entry-closure policy |
| bug | `bootstrap_rust_toolchain_sysroot_resolution_2026-09-08` | P1 | verif_pending | Q | none | Windows bootstrap binds Rust/Cargo metadata to admitted toolchain sysroot |
| bug | `native_noop_receipt_misses_windows_exe_suffix_2026-11-14` | P1 | verif_pending | S | none | Windows GNU link `-o <path>` writes `<path>.exe`; publish/admit resolution |
| bug | `stage2_compiler_tests_matrix_rejected_pin_18a1f28937c2_2026-11-14` | P1 | verif_pending | S | none | Stage 2 compiler-test matrix rejected on pin 18a1f28937c2 (x86_64-pc-windows-gnu) |
| bug | `stage2_new3_native_build_worker_av_c01_2026-11-07` | P1 | verif_pending | P1s | waiting_verify | Rebuilt stage2 native-build worker AV c0000005 |
| bug | `stage3_policy_handoff_native_corrupt_exact8b_2026-09-23` | P1 | verif_pending | S | none | Windows Stage3 coordinator rejects its own policy handoff on exact 8b131cb |
| bug | `windows_bootstrap_cmp_authority_missing` | P1 | verif_pending | Q | released | Windows bootstrap admission lacks bound cmp authority |
| bug | `windows_native_checkout_symlinks_materializer_contract_2026_10_12` | P1 | fix-impl-verif-pending | Q | none | Windows native checkout violates materializer placeholder contract |
| bug | `windows_redirected_stack_marker_inheritance_2026_12_01` | P1 | verif_pending | Q | waiting_verify | Redirected Windows child inherits process-local stack trampoline marker |
| bug | `windows_runtime_file_publish_noreplace_long_path_2026-09-14` | P1 | verif_pending | S | waiting_verify | Windows runtime publishes AOT objects through extended-length wide paths |
| bug | `msvc_multidrive_retention_loses_stage2_evidence_2026_11_30` | P1 | open | PSF | released | MSVC multi-drive artifact retention loses native compiler and matrix evidence |
| todo | `347` | P1 | in_progress | S | working | Reduce source snapshot admission/materialization cost, keep dependency invalidation |
| todo | `1136` | P1 | blocked | S | none | r100-bootstrap-p2-p5: R0-R5 of bootstrap benchmark handover 2026-12-10 |
| todo | `1137` | P1 | blocked | Q | none | r100-bootstrap-benchmark-r6-r7 of the same handover |
| todo | `726` | P1 | blocked | N | working | Qualify native-build MinGW runtime archive and CRT formatter path on rebuilt release compiler |
| todo | `767` | P1 | blocked | Q | none | COFF weak fallback acceptance cases on admitted FullCLI |
| todo | `862` | P1 | blocked | S | working | Qualify Windows Phase 3a/3b with .shs static host backend build and XRay |
| todo | `919` | P1 | blocked | S | working | Windows native self-hosted P3a->P3b->P4a->P4b build, deploy to bin/release |
| todo | `929` | P1 | blocked | S | working | Real Windows P2->P3->P4 build with main.spl entry (llvm-mingw UCRT, LLVM backend) |
| todo | `931` | P1 | blocked | S | none | Windows full test sweep on new P4 binary: zero SHARED-SCHEDULER-FAILED / OWNED-COMPLETION-M… |
| todo | `998` | P1 | blocked | Q | none | RC75 bootstrap-only producer compatibility with current P3b entry route |
| bug | `armv7_windows_backend_plugin_target_rejected_2026_10_26` | P2 | verif_pending | N | released | armv7-w64-mingw32 native-build: BACKEND_SESSION_AUTHORITY load rejected |
| bug | `bootstrap-builder-owner-native-string-methods-2026-09-30` | P2 | verif_pending | S | waiting_verify | bootstrap builder owner native string methods |
| bug | `cross_target_link_no_runtime_2026_10_26` | P2 | verif_pending | N | none | Cross-target link has no runtime/entry |
| bug | `mem_infra_parity_specs_cranelift_arm_demotes_to_interpreter_2026-08-09` | P2 | verif_pending | P1s | waiting_verify | Parity specs: engine_probe + SIMPLE_JIT_STRICT=1 |
| bug | `native_build_entry_main_undefined_when_source_path_has_dot_2026_10_20` | P2 | verif_pending | N | none | native-build under dotted directory links without __simple_main |
| bug | `native_build_inprocess_link_access_violation_2026-11-05` | P2 | verif_pending | S | fixing | Windows native-build worker 0xC0000005 in link step when src/runtime absent |
| bug | `native_codegen_scope_frees_bootstrap_llvm_name_index_2026-11-09` | P2 | verif_pending | S | waiting_verify | Native codegen scope frees bootstrap LLVM name index |
| bug | `schema_exact_binding_admits_implicit_any_erasure_2026-11-07` | P2 | fix-impl-verif-pending | Q | waiting_verify | Exact type binding must not accept unknown names through implicit Any erasure |
| bug | `self_error_used_where_error_fatal_intended_family_2026-08-08` | P2 | verif_pending | S | waiting_verify | MirLowering.error() sites intended fatal stay non-fatal (rc=0) |
| bug | `smux_owner_jit_file_read_empty_2026-11-04` | P2 | verif_pending | P1s | fixing | if-val binding of [u8]? extern result untyped |
| bug | `stage2_parent_runtime_inheritance_fails_under_parallel_load_2026-11-14` | P2 | verif_pending | S | none | push-stage2-parent-runtime-inheritance FAILs under parallel load (Windows) |
| bug | `tcp_accept_timeout_nonblocking_stream_windows_2026-10-31` | P2 | fix-impl-verif-pending | S | waiting_verify | TCP accept with timeout returns non-blocking stream on Windows |
| bug | `cargo_test_lib_129_failures_triage_2026-08-10` | P2 | open | P1s | fixing | cargo test -p simple-compiler --lib: 129 remaining failures |
| bug | `interp_private_names_selfhost_check_2026-11-09` | P2 | fix-implemented-verification-pending | Q | waiting_verify | Rescoped 2026-12-16: strict-mode glob import leaked private fns (fixed in source; needs qualified native run) |
| bug | `windows_p4_scv_admission_compiler_import_rss_2026_11_30` | P2 | open | PSF | released | Immutable P4 cold source admission >1021s then compiler import >6GiB |
| bug | `windows_scv_inventory_cold_init_memory_2026-11-07` | P2 | open | S | released | native-build child JIT-loads compiler closure from source: ~4.9 GB / ~125 s |
| todo | `934` | P2 | blocked | P1s | none | Rust seed gaps — per-item status 2026-12-07 (lane work/seed-gaps-934-20261206) |
| todo | `941` | P2 | blocked | S | working | Warm Windows SCV check_windows_bytes re-hashes tracked src/ bytes every run |
| bug | `native_cache_misses_identical_second_build_2026-09-13` | P3 | verif_pending | P1s | waiting_verify | Rust native-build never cached the entry module |
| bug | `seed_f64_option_inline_pass_compile_cost_on_option_dense_input_2026-11-28` | P3 | verif_pending | P1s | waiting_verify | Seed f64? inline-layout pass +12.8% peak RSS on option-dense input |
| bug | `unwrap_still_rebinds_to_poll_unwrap_at_closure_scale_2026-09-13` | P3 | verif_pending | P1s | waiting_verify | LLVM stage-2 self-host: unwrap rebinds to poll_unwrap at closure scale |
| todo | `973` | P3 | open | Q | none | Complete secure host identity storage qualification |
| todo | `904` | P3 | blocked | Q | none | hir_origin_table_spec multi-hop scenarios + integration |

### Lane B — parallel fix or done (45)

| Tr | ID | Pri | Status | Claim | Title |
|---|---|---|---|---|---|
| bug | `BUG-WIN-HIR-WORKER-DIAGNOSTICS-20261010` | P1 | verif_pending | none | Windows HIR worker exits before inventory without retained child diagnostics |
| bug | `bootstrap_scv_literal_brace_source_identity_2026_10_12` | P1 | verif_pending | none | SCV guard rejects literal tracked brace filenames |
| bug | `windows_core_http_client_unavailable_2026_10_27` | P1 | fix-impl-verif-pending | none | Windows core runtime native HTTP client provider unavailable |
| bug | `windows_materialized_consumer_head_inventory_bound_2026-11-08` | P1 | fix-impl-verif-pending | none | Materialized consumer rejects valid full HEAD inventory above 16MiB |
| bug | `windows_scv_inventory_cold_init_untracked_walk_slow_2026-09-13` | P1 | verif_pending | released | SCV cold init untracked walk slow |
| bug | `windows_symlink_stub_app_dirs_break_cli_closure_2026-11-14` | P1 | verif_pending | none | git symlinks src/app/{t32_cli,mcp_t32,cmm_lsp,t32_lsp_mcp} check out as text stubs |
| bug | `msvc_private_pin_gitlink_native_reparse_2026_11_30` | P1 | open | released | Private gitlink checkout permits native aliases rejected by source guard |
| todo | `373` | P1 | blocked | none | Windows Server HCS Simple Container lifecycle |
| todo | `500` | P1 | blocked | none | Admit CUDA-to-DirectX HLSL ProcessingIR and Drawing Readback on Windows |
| todo | `783` | P1 | blocked | none | Qualify exact-byte candidate-to-release promotion |
| todo | `986` | P1 | blocked | none | Restore WSL ubuntu-p2 filesystem health (operator-coordinated, non-destructive) |
| bug | `BUG-RT-TUPLE-LEN-UNBACKED-SEED-20261102` | P2 | verif_pending | fixing | Deployed Windows seed lacks rt_tuple_len/rt_tuple_get |
| bug | `BUG-WIN-PROCESS-IS-RUNNING-FALSE-LIVE-PID-20261209` | P2 | verif_pending | none | process_is_running false for live pids on Windows |
| bug | `bug_claim_cross_namespace_lock_recovery_2026_11_29` | P2 | verif_pending | waiting_verify | Bug-claim lock recovery evicts owners from another PID namespace |
| bug | `cli_run_interpreting_compiler_frontend_fails_2026-11-23` | P2 | verif_pending | done | `simple run` cannot interpret program importing compiler frontend |
| bug | `mcp_lazy_query_tools_shell_injection_2026-11-30` | P2 | verif_pending | none | MCP lazy tools spliced client fields into shell (defensive fix only) |
| bug | `test_single_spec_dir_mcdc_manifest_contract_panic_2026-11-07` | P2 | fix-impl-verif-pending | waiting_verify | 1-spec dir panics: invalid MC/DC manifest contract |
| bug | `windows_env_snapshot_drops_explicit_empty_2026_11_10` | P2 | verif_pending | none | Env snapshots omit explicitly empty values |
| bug | `windows_extern_census_symbol_sources_2026-11-07` | P2 | fix-impl-verif-pending | waiting_verify | Extern census needs selected COFF symbols and Windows CRT sources |
| bug | `windows_stage_runnable_pe_admission_2026-11-07` | P2 | fix-impl-verif-pending | waiting_verify | Stage runnable guard requires real host PE executable |
| bug | `windows_unresolved_runtime_guard_ignores_pe_import_owners_2026-11-07` | P2 | fix-impl-verif-pending | waiting_verify | Unresolved-runtime guard ignored PE import owners |
| bug | `2026-11-15_ctx_capture_truncation_windows_bounded_run_timeout` | P2 | open | none | ctx_capture_truncation_spec fails 2 of 4 on Windows |
| bug | `caret_workbench_e2e_seam2_send_text_fails_windows_2026_11_10` | P2 | open | none | caret_workbench_e2e seam 2: smux_send_text fails on Windows |
| bug | `sdoctest_windows_ignore_separator_normalization_2026_11_30` | P2 | open | released | Native path separators bypass Markdown ignore patterns |
| bug | `windows_bug_shard_owner_check_perf_2026_12_07` | P2 | open | none | Full bug-shard owner verification takes hours of per-shard hashing |
| bug | `windows_llvm_activation_msvc_clang_shadows_llvm_mingw_i686_2026-11-22` | P2 | open | none | LLVM activation puts MSVC-target clang ahead of llvm-mingw |
| todo | `1152` | P2 | open | none | [host: windows] run caret_workbench_e2e_spec, read smux_send_text error |
| todo | `297` | P2 | blocked | none | D3D12 provider absent; add rt_d3d12_* externs before conformance claims |
| todo | `299` | P2 | blocked | none | fence_token_available once rt_directx_create/wait_fence land |
| todo | `300` | P2 | blocked | none | device_timestamps_available once D3D11 timestamp externs land (no fabricated ticks) |
| todo | `344` | P2 | blocked | none | Profile-switchable container semantics, feedback, NFRs on Windows |
| todo | `494` | P2 | blocked | none | Genuine Windows Controller/Host qualification fixtures |
| todo | `936` | P2 | blocked | none | B6-05 Windows HIR V4 Job Object live acceptance |
| todo | `948` | P2 | blocked | none | B7-05 Windows host v2/v3/v4 + primary service v5 live acceptance |
| todo | `949` | P2 | blocked | none | p3_entry_groups_contract_spec exceeds 930 s outer bound on slow hosts |
| bug | `pure_simple_ctype_perf_gap_2026-05-18` | P3 | verif_pending | waiting_verify | Pure-Simple ctype predicates 0.07x-0.46x of C under Cranelift |
| bug | `trace_owned_process_windows_adapter_no_c_unit_test_2026-11-06` | P3 | verif_pending | waiting_verify | No C-level unit test for Windows owned-process handle adapter |
| bug | `posix_gated_runtime_symbols_invisible_on_windows_2026-08-31` | P3 | open | none | POSIX-gated symbols "invisible on Windows" — the 90 is refuted; real gap differs |
| bug | `windows_path_duality_native_vs_shell_tmp_2026-09-18` | P3 | open | none | owner-decided 2026-11-29: /tmp -> %TEMP% |
| todo | `1156` | P3 | open | none | [host: windows] Windows-only seed rt_file_* path normaliser |
| bug | `windows_mcp_native_build_blocked_at_hir_entry_2026-09-01` | P3 | blocked | none | main_dispatch.spl hir 284-348s at 32 workers (42s at --threads 4) |
| todo | `1098` | P3 | blocked | none | HOST-BLOCKED caret_desktop_ssh_gateway_spec (CARET-01/02) |
| todo | `332` | P3 | blocked | none | Windows Job Object Resource Receipt |
| todo | `475` | P3 | blocked | none | Windows tooling limits: single-file check cannot resolve std surfaces |
| todo | `984` | P3 | blocked | none | Owner-selected Windows process capsule ABI option A |

## Sources and reconciliation
- Pinned sharded bug DB `doc/08_tracking/bug/db`, legacy `bug_db.sdn`, official counter `scripts/check/bug-db-shard.shs`; TODO DB `doc/08_tracking/todo/todo_db.sdn`.
- `unresolved_todo_bug_resolution_plan_2026-12-11.md`, `inputs_2026-12-07/platform_debt_index.sdn`, `unresolved_todo_bug_verification_review_2026-12-11.md`, `unresolved_todo_bug_register_current_2026-12-12.sdn`. Planning context is subordinate to pinned tracker and owner criteria.
- Full status-nonterminal snapshot before validity filtering: 938 bugs + 416 TODOs = 1,354 rows. Reported primary assignments after excluding the invalid Windows T32 row: Linux 841/347; Windows 57/32; macOS 18/12; residual 21/25; excluded invalid Windows row 1/0. Refresh against current release before execution; reconcile every new/removed/reopened/status-changed ID and preserve live ownership.

## Status 2026-12-13

PR states verified merged via `gh pr view` (#16506, #16517, #16529, #16530, #16566, #16570, #16574, #16577, #16580, #16588).

**Closed by evidence:** 15 of the plan's 57 bug rows: 14 via PRs #16506 (5, prevention specs), #16517 (7), #16529 (1), #16530 (1), plus the sdoctest bug closed by another session. TODOs closed: 0 of 32.

**Landed, verification-pending** (no qualified native artifact yet):
- #16566: TODO 1156 path normaliser tests.
- #16574: six seed externs map MSYS `/tmp`; repro 1/1 and prevention 2/2 pass on a Rust seed (debug build) at `d5727477eb79`, recorded by #16577.
- #16580: TODO 934(d) Windows cache-host authority, 10 of 22 functions (the other 12 are -1 in C too); 934(c) still open.
- #16588: TODO 984 re-scoped: ABI already fixed 2026-10-20; owned-capsule Windows test 1/1; Rust twins and fallback removal remain.

**Re-scoped:** #16570 `cargo_test_lib_129` umbrella -> 8 new open bugs (fresh Windows run: 5852 pass / 11 fail); umbrella left open.

**TODO 949:** measured 354 s / 343 s, 4/4 pass. PowerShell launches are only ~28% of script time (61 launches, ~89 s); the rest is the MSYS fork-heavy merge loop. No safe speedup; no change; left open.

**Blocker:** Phase 2 (qualified Stage 2) is refused by tree-RSS admission (needs ~85 GB available; host has ~50 GB because a kernel paged-pool leak holds ~50 GB). Needs a host reboot (not yet authorized). Unblocks ~12 TODOs (936, 948, 347, 726, 767, 862, 919, 929, 931, 941, 904, 1152) and ~10 native-evidence bugs.

**Owner/hardware items:** 973, 297, 299, 300, 475 (D3D adapter, SSH grant, credential store), timing-budget bugs, 934(c) compiler owner, 984 Rust-twin design.

**Next steps (estimates):**
| Step | Estimate |
|---|---|
| Host reboot | ~5 min |
| Phase 2 build | hours (unmeasured) |
| TODO closes after Phase 2 | ~1-2 h |
| Native bug closes | ~10 min each |

## Status 2026-12-13 (rc.71 native verification pass)

Binary: `build/rc-qualified/rc71/simple-stage4-1.0.0-rc.71-windows-x86_64-msvc.exe`, sha256 `3cc67ee38ab1fdf46576b671f47ae6fa429f18d30dd8dc2dacc66ff4490b183f` (matches PROVENANCE), source `8d226d6a95bd`. Spec files were read from worktree `f19f55e68616` (origin/release/1.0.0). Note: `8d226d6a95bd` is not an ancestor of origin/release/1.0.0; it is on `work/*` branches only.

**Closed: 0.** 30 bug rows were still `verification_pending` or `fix-implemented-verification-pending`.

Ran under rc.71, one spec at a time:
- `schema_exact_binding_admits_implicit_any_erasure_2026-11-07` (fix e4a2595a08ea is in rc.71). `data_schema_unbound_name_erasure_prevention_spec.spl`: exit 1, 0 passed / 1 failed (file-level, child exit 1, 630 s). `data_semantic_type_identity_v1_spec.spl`: exit 1, 0/1 (525 s). Not green; stays pending. New finding: under the rc.71 interpreter route, the spec child exits 1 without recording any assertion.

Skipped, by reason:
- Need Stage 2 or bootstrap evidence (cannot run): BUG-STAGE3-RESUME-SOURCE-POLICY-20261011, windows_bootstrap_cmp_authority_missing, bootstrap_rust_toolchain_sysroot_resolution_2026-09-08, stage2_new3_native_build_worker_av_c01_2026-11-07, stage2_parent_runtime_inheritance_fails_under_parallel_load_2026-11-14, windows_runtime_file_publish_noreplace_long_path_2026-09-14, bootstrap_scv_literal_brace_source_identity_2026_10_12, windows_materialized_consumer_head_inventory_bound_2026-11-08, windows_native_checkout_symlinks_materializer_contract_2026_10_12, unwrap_still_rebinds_to_poll_unwrap_at_closure_scale_2026-09-13, BUG-WIN-HIR-WORKER-DIAGNOSTICS-20261010, armv7_windows_backend_plugin_target_rejected_2026_10_26, cross_target_link_no_runtime_2026_10_26, native_build_inprocess_link_access_violation_2026-11-05, bootstrap-builder-owner-native-string-methods-2026-09-30.
- Fix not in rc.71: 2026-11-15_ctx_capture_truncation_windows_bounded_run_timeout (456376805ce4); seed_f64_option_inline_pass_compile_cost_on_option_dense_input_2026-11-28 (db894161b67).
- Fix lives in the Rust seed, not the stage4: smux_owner_jit_file_read_empty_2026-11-04, native_cache_misses_identical_second_build_2026-09-13.
- Closure criterion is not a spec run: pure_simple_ctype_perf_gap_2026-05-18 (perf floor); bug_claim_cross_namespace_lock_recovery_2026_11_29 (needs WSL writers, see TODO 986); mem_infra_parity_specs_cranelift_arm_demotes_to_interpreter_2026-08-09 (needs native-build cranelift parity); windows_extern_census_symbol_sources_2026-11-07, windows_stage_runnable_pe_admission_2026-11-07 and windows_unresolved_runtime_guard_ignores_pe_import_owners_2026-11-07 (need deployed-compiler census or stage guard plus frozen symbol artifacts).
- C selfcheck only, no SSpec pair: windows_env_snapshot_drops_explicit_empty_2026_11_10, trace_owned_process_windows_adapter_no_c_unit_test_2026-11-06, windows_core_http_client_unavailable_2026_10_27.
  - Follow-up 2026-12-13: each now has a Simple repro + prevention spec pair: `test/01_unit/runtime/env/windows_env_snapshot_explicit_empty_spec.spl`, `test/01_unit/runtime/process/windows_owned_process_adapter_facade_spec.spl`, `test/01_unit/runtime/http/windows_core_http_client_provider_spec.spl`. None could execute an assertion: `bin/simple.exe` (Dec-7 seed) rejects the current test runner source (`unknown decorator @representation_boundary`), and the rc.71 stage4 fails every spec file-level (0/1) with `invalid operands for <=` in `test_db_lane_main.spl`; a trivial `1 + 1` spec fails the same way under `run`. Statuses kept.
- Seed fixes, unit-level native check 2026-12-13 (llvm-mingw clang 23.1.2, `x86_64-pc-windows-gnullvm`, `cargo test --lib`, own target dir): `if_val_binds_optional_array_inner_and_keeps_len_i64_inside_guard` 1/0 (smux_owner_jit_file_read_empty) and `test_cache_admits_entry_and_excludes_inline_asm_objects` 1/0 (native_cache_misses_identical_second_build). End-to-end checks on a rebuilt seed still pending; statuses kept.
- test_single_spec_dir_mcdc_manifest_contract_panic_2026-11-07: needs 4 explicit acceptance scenarios; not run because the rc.71 interpreter spec route failed above.
- Closure gate: `bug-resolve` also requires `--pre-fix-run`, a TestDB run that proves the reproducer failed before the fix. No pre-fix producer run exists for any of these rows.
- TODOs: none closable. 767, 904 and 998 need FullCLI or P3/P4 admission; 1156 and 934 are seed work; the rest are blocked on Phase 2, hardware or the owner.
- 2026-12-16 closed-toolchain-deferred (owner decision; table rows above stay as pinned): `cross_target_link_no_runtime_2026_10_26` and `armv7_windows_backend_plugin_target_rejected_2026_10_26` set to status `deferred` (closed-toolchain-deferred; `closed` would need reproducer/prevention close evidence). `scripts/check/check-cross-target-link.shs` now probes the cross C toolchain and an llc with the target first and reports `SKIP-TOOLCHAIN-ABSENT` (exit 0, compiler not invoked) when absent; it still FAILs on a real defect when the toolchain is present (9 selftest fixtures). Reopen when that check reports FAIL or once the toolchain is activated and a rebuilt compiler is available. Swept for other purely toolchain-gated rows: none (`windows_llvm_activation_msvc_clang_shadows_llvm_mingw_i686_2026-11-22` is an activation-order defect, 297/500/726/929 are provider- or rebuild-gated). Deferred separately: `trace32_tools_src_app_symlink_coupling_scv_admission_2026_12_16` (open, waits on repo split cohort 2b).
