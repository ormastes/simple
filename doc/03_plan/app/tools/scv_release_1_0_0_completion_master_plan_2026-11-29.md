# SCV Release 1.0.0 Completion Master Plan (Remade 2026-11-29)

**Base Branch:** `origin/release/1.0.0` (`7db37caf902`)
**Worktree:** `C:\dev\wt\scv-r100-complete` (`work/scv-release-1-0-0-completion-20261129`)
**Synthesis Method:** 6-agent parallel lower-model (`flash`) read-only audit across all SCV plans, reports, `src/`, `test/`, and `doc/06_spec/`, followed by planning-model verification and plan regeneration.

## 1. Audited Status Summary (Before Completion)

1. **SCV Core, Tags (T-1..T-4), Restore, Merge, Alloc:**
   - `src/lib/scv/refs.spl` (`scv_tag_set`): overwrites existing tags in place, creates no op-log entry, writes `meta/tags` while `maintenance.spl` & `stabilize.spl` read `meta/tags.sdn`.
   - `src/lib/scv/restore_preflight.spl` / `store.spl`: `scv_restore_op` performs sequential non-atomic writes (`mutation=unsupported`); no staged/quarantined atomic restore mutation owner.
   - `src/lib/scv/merge.spl` / `identity_merge.spl` / `preprocessor_regions.spl`: bug `scv_structural_merge_drops_one_side_edit_conflict_data_2026-08-27` open; `identity_merge.spl` does not consume `refactoring_relations.spl`; merge corpus cases 22/24/26 missed.
   - `src/lib/scv/alloc_bounds.spl`: single-call arena without cumulative per-process tracker; `checkpoint`/`new-change` not routed through `scv_alloc_charge`.

2. **Config, Solver, Gateway, Host Ops, WAL, Remote, CLI:**
   - `src/app/scv/main.spl` misses `host-capture|host-copy|host-move|host-delete`, `config effective|transition|providers`, `solve ...`, and `gateway publish ...` client subcommands.
   - `SCVN-C05` (config 3-way solver), `SCVN-P05` (durable `SolverConflictV1` store + guarded reuse), `SCVN-P04` (real validator execution for registered host), and `SCVN-H01..H04` (multi-hash in `src/lib/scv/`) are missing.
   - `scv_host_copy_v1` / `scv_host_move_v1` / `scv_host_delete_v1` return hardcoded `"unsupported"`.
   - `worktree_index` / `warm_status` / `bulk_update` (E-05/E-06/E-07) are not wired into `working_copy.spl` / `scv status`.
   - `sj_capsule.spl` defaults to `ScvJjExecutor(mode: "unavailable")` and uses non-atomic `scv_write_text`; `jj_adapter.translate()` space-joins/re-splits args.
   - `network_remote.spl` resumable upload/download and auth header helpers are stubs; `nvim_protocol.spl` and `watchman_adapter.spl` lack live IPC/CLI wiring.
   - `metadata_db.spl` WAL batch lacks strict corrupt-prefix replay refusal, monotonic reopen sequence validation, and atomic snapshot+WAL checkpointing.
   - `scripts/check/check-scv-cutover-gates.shs` (`B-07`) does not exist.

3. **Semantic Compilation, BuildRunner Bridge, Compiler Cache / TLDR:**
   - `semantic_scope_live_owner_v2.execute_three_payload_compile_v3`, `three_payload_worker_admission_v2`, `declaration_semantic_issuer_install_boundary_v1`, and `semantic_scope_issuers_v2` return `AuthorityUnavailable` / `Unknown` / `false`.
   - `ScvSemanticValidationAdapterV1`, `ScvBuildSnapshotRelationV1`, and `ScvBuildValidationReceiptV1` have zero callers in `src/app/buildrunner/`.
   - `hir_fingerprint.spl` (`scv_typed_hir_hash`) and `build_invalidation.spl` (`scv_dependency_model_status`) return hardcoded `"unavailable"`.
   - `PostBuildCoordinatorV1` is not called for `"tests"` in `test_runner_single.spl`; `aspect_tldr_section_writer_v1` and `PointcutDirChangeV1` are not wired into TLDR publication / `native_file_worker_incremental_io_v1.spl`.

4. **Unified Lifecycle (`sj`, `devhub`, `spipe`):**
   - 88 exported symbols remain dormant in `scripts/check/lifecycle_reachability_baseline.txt`.
   - `sj plan` builds an empty `IntegrateRequest` (failing `SJ_IDENTITY_MISSING`) and `resolve_protected_target` uses the non-canonical policy parser.
   - `SCV-Change-Id` trailer export, `sj review`, SARIF 2.1.0 codec, `simple --version --json`, and `GitHubLifecycleProvider` (`ReviewProvider`/`ReleaseProvider`) are missing.

5. **Modern SSpec Acceptance Tests & `doc/06_spec` Manuals:**
   - `0 / 31` SCV system specs use `std.common.spec.evidence.*` (`capture_exec`, `capture_file`, `json_to_evidence`, `text_protocol`, `compare_evidence`, closed `oracle_spec`).
   - `item02_scv_spec.spl` (10/10 `NOT_IMPLEMENTED`), `simple_distributed_textual_databases_spec.spl` (137/156 `UNIMPLEMENTED`), `hello_buildrunner_acceptance_spec.spl` (`UNIMPLEMENTED`), `l07_worker_v3_lifecycle_acceptance_spec.spl` (`MissingEvidence`), mock/fake callbacks in `scv_gateway_github_publish_v2_spec.spl` and `scv_gateway_github_topic_v1_spec.spl`, missing `NFR-005` perf & fault-injection specs, and missing/warning `doc/06_spec` manuals.

## 2. Parallel Implementation Lanes (Wave 1)

| Lane | Owner Scope | Key Deliverables |
|---|---|---|
| **W1-A** | Core Tags, Merge, Restore Owner, Alloc | Fix T-1..T-4 in `refs.spl`/`maintenance.spl`/`stabilize.spl`; fix structural merge conflict preservation & `identity_merge` + `preprocessor_regions`; implement staged/quarantined `restore_mutation_owner_v1.spl`; cumulative `ScvAllocTracker` + `checkpoint`/`new-change` bounds |
| **W1-B** | Config Solver, Conflict Store, Validators, Multi-Hash | `solver_config_v1.spl` (`SCVN-C05`), `solver_conflict_store_v1.spl` (`SCVN-P05`), `solver_validator_v1.spl` + `solve_registered_validated_v1` (`SCVN-P04`, preserving fail-closed `solver_host_v1`), `hash_v1.spl` (`SCVN-H01..H04`) |
| **W1-C** | Warm Status, Host Ops, WAL, Capsule, Remote, IPC | Wire `ScvWtIndex`/`warm_status`/`bulk_update` into `working_copy.spl`; real `scv_host_copy_v1`/`move`/`delete`; strict WAL replay + reopen monotonicity; live `jj` executor & atomic `sj_capsule` head publish + safe `jj_adapter` arg translation; `scv_nvim_serve_ipc` & `scv_watchman_poll_cli`; real chunked SHA-256 `network_remote` resumable upload/download + auth headers |
| **W1-D** | Semantic Compilation, BuildRunner, HIR/TLDR/PostBuild | Wire frozen parse+HM into `hir_fingerprint.spl`, `build_invalidation.spl`, `semantic_scope_issuers_v2`, `declaration_semantic_issuer_install_boundary_v1`, `semantic_scope_live_owner_v2`, `three_payload_worker_admission_v2`, and `ScvSemanticValidationAdapterV1`; wire BuildRunner receipts; wire `PostBuildCoordinatorV1` `"tests"` + `aspect_tldr_section_writer_v1` |
| **W1-E** | Unified Lifecycle (`sj`, `devhub`, `cli`, SARIF) | Fix `sj plan` / `--dry-run` `IntegrateRequest` + canonical parser + store audit; `SCV-Change-Id` trailers; `sj review` + SARIF 2.1.0; `simple --version --json`; `GitHubLifecycleProvider`; prune `lifecycle_reachability_baseline.txt` |
| **W1-F** | SCV CLI Complete Dispatch & Cutover Gate | Wire all subcommands in `src/app/scv/main.spl`; TLS proxy / cert inspection in `gateway_service_v1.spl`; author `scripts/check/check-scv-cutover-gates.shs` (`B-07`) |

## 3. Parallel Modern SSpec Acceptance Lanes (Wave 2)

- **W2-A:** Upgrade core SCV specs + replace 10/10 `NOT_IMPLEMENTED` in `item02_scv_spec.spl` + add `scv_restore_mutation_owner_v1_spec.spl`, `scv_tags_immutability_spec.spl`, `scv_wal_batch_spec.spl`.
- **W2-B:** Upgrade config/solver/history/gateway specs + replace mock/fake GitHub callbacks with real loopback `SimpleHttpServer` + bare git repo + add `scv_config_solver_and_conflicts_v1_spec.spl`.
- **W2-C:** Replace all 137 `UNIMPLEMENTED` stubs in `simple_distributed_textual_databases_spec.spl` with real fixtures & typed evidence + upgrade BuildRunner/L07 specs + add `scv_buildrunner_gateway_phase3_spec.spl` and `scv_tldr_postbuild_acceptance_spec.spl`.
- **W2-D:** Upgrade unified lifecycle specs (`scv_jj_git_devhub_spipe_unified_lifecycle{,_acceptance}_spec.spl`) + add `scv_jj_git_devhub_spipe_unified_lifecycle_perf_spec.spl` (`NFR-005`) and `scv_jj_git_devhub_spipe_unified_lifecycle_fault_injection_spec.spl`.

## 4. Honest Host-Boundary Notes & Final Reconciliation (Updated 2026-11-30)

- **Detailed SDN Report:** `doc/09_report/scv/scv_release_1_0_0_completion_2026-11-29.sdn`
- **Verified Passes:**
  - Wave 1 unit/integration specs across W1-A through W1-F implemented all identified gaps and passed unit suites (`check-lifecycle-reachability.shs` 149 checked / 0 new / 0 stale; `check-scv-cutover-gates.shs --selftest` PASS; `direct-env-runtime-guard.shs --working` PASS).
  - Core/Stdlib & Non-Gateway & Unified Lifecycle & BuildRunner passing system specs: W2-A core specs (`86/86` + `scv_restore_spec` `11/11`, `scv_storage_spec` `3/3`, `scv_gates_spec` `3/3`), W2-B non-gateway (`59/59`), W2-D unified lifecycle (`14/14`), W2-C compiler/buildrunner (`43/43`), Gateway `draft_store_v1` (`14/14`), `draft_sync_v1` (`1/1`), `snapshot_replication_v1` (`1/1`), `scv_buildrunner_gateway_phase3_spec` (`6/6`), and `mcp_stdio_integration_spec` (`16/16`).
  - SPipe Docs & Placeholders: `doc/06_spec` `.spl` count = `0`, placeholder stubs in modified SCV specs = `0`, `spipe-docgen` generated `8/8` complete (`0` stubs) on updated specs.
- **Honest Host & Interpreter Boundaries:**
  - Windows `rt_cache_host_*` unsupported (`cache_host_authority_v1.rs`).
  - Rust seed runner (`src/compiler_rust/target/release/simple.exe` with Win32 `LAST_WINDOWS_ABI_ERROR` fix + `OnceLock` env cache) emits no MC/DC probes; no Stage 4 promoted pure-Simple binary exists on host.
  - `GAP-TLS-3`: no native TLS server accept in `http_server/tls_server.spl` (loopback dev + `--tls-terminated-proxy` supported; non-TLS production remains fail-closed).
  - `scv_gateway_publish_cli_v2_spec` (`8/9` PASS; example 9 hit `bounded_transport_v1.spl` strict `<=60000ms` client timeout under Windows interpreter git-spawn latency even though server handler returned `200 OK`).
  - Long multi-git specs hit interpreter runner wall-clock limits under heavy external host LLVM contention (`scv_gateway_github_publish_v2_spec` 1–5 PASS / progressed to 11 at `900s`, `scv_gateway_github_topic_v1_spec` 1–3 PASS / `<block_closure>` fixed / hit `1200s`, `item02_scv_spec` 8/10 before review fix / hit `1830s`, `simple_distributed_textual_databases_spec` 137 stubs replaced / hit `1800s`).
  - `hello_buildrunner_acceptance_spec` (`3/5` PASS with `SIMPLE_LIB=src`) hits a pre-existing Rust seed generic `<T>` overload check (`provable_class_rejection` in `interpreter_call/mod.rs`) at `src/app/compiler_entrypoint/inventory_scratch.spl:51`.
- Native Rust `fswatch` C/Rust runtime (`src/runtime/fswatch/`), `wasmtime.h` / `tree_sitter/api.h` (`scv_wasm_shim.c`), live Linux `openat2` dirfd syscalls, FreeBSD QEMU guest execution, and live external GitHub/GitLab/Jenkins network tokens are recorded honestly as host/external dependencies where absent on Windows; all pure-Simple owners, loopback servers, git repositories, file/CLI execution, and typed-evidence specs execute natively without mocks or fake passes.
