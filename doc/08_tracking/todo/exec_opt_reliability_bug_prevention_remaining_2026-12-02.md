# Execution Optimization, Long-Run Reliability, and Bug Prevention Remaining Backlog

**Status:** OPEN; implementation PRs landed (`#13634`, `#13663`, `#13664`, `#13668`, `#13707`, `#13708`, `#13709`), downstream Stage 4 runtime qualification and P4–P6 milestones remain open.
**Date:** 2026-12-02, Asia/Seoul.
**Plan authority:** [`execution_optimization_long_run_reliability_bug_prevention_2026-12-02.md`](../../03_plan/compiler/optimization/execution_optimization_long_run_reliability_bug_prevention_2026-12-02.md)

This record registers the 6 remaining Stage 4 qualification and P4–P6 milestones in `todo_db.sdn` after landing Wave 1 and Wave 2 implementations. Wave 2 modules passed static gates (`check-primitive-api-added.shs` 0 added, `direct-env-runtime-guard.shs` PASS) and sequential `simple-bootstrap compile --format=smf` (`RC=0`), and `check-mcp-lsp-endurance.shs` passed on the prebuilt `simple_mcp_server` (`5/5` sessions, `0` orphans), while Stage 4 test execution, rebuilt `simple_lsp_mcp_server` endurance, and P4–P6 benchmarks/soaks remain open.

## Remaining Items

### TODO789: Stage 4 unit and SSpec runtime execution for Wave 1 and Wave 2 suites

# TODO: (stage4-runtime-specs) Execute Wave 1 and Wave 2 unit and SSpec suites on an admitted Stage 4 simple test runner

Status: OPEN. Run `bin/simple test` on a Stage 4 host across the new and updated specs:
- `test/01_unit/lib/nogc_sync_mut/fault_detection_spec.spl`
- `test/01_unit/compiler/interp/execir_emit_builder_spec.spl`
- `test/01_unit/compiler/interp/execir_opt_and_safepoint_spec.spl`
- `test/01_unit/compiler/interp/interp_hotpath_and_jit_routing_spec.spl`
- `test/01_unit/compiler/interp/jit_cache_witness_v1_spec.spl`
- `test/01_unit/lib/common/redaction_secret_mask_spec.spl`
- `test/01_unit/lib/common/incident_fingerprint_spec.spl`
- `test/01_unit/lib/common/incident_model_codec_spec.spl`
- `test/01_unit/lib/common/incident_outbox_github_spec.spl`
- `test/01_unit/lib/nogc_sync_mut/incident_occurrence_store_spec.spl`
- `test/01_unit/lib/nogc_sync_mut/incident_outbox_store_spec.spl`
- `test/01_unit/lib/nogc_async_mut/mcp/bugdb_shard_merge_and_cache_spec.spl`
- `test/01_unit/lib/common/process_supervisor_v1_spec.spl`
- `test/01_unit/lib/nogc_sync_mut/process_supervisor_runner_spec.spl`
- `test/01_unit/lib/common/comment_policy_v1_spec.spl`
- `test/01_unit/app/mcp/health_tools_spec.spl`
- `test/01_unit/app/bug/bug_closure_gate_spec.spl`
- `test/01_unit/app/bug_resolve/bug_resolve_cli_spec.spl`
- `test/02_integration/app/bug_closure_wiring_spec.spl`
- `test/03_system/app/mcp/feature/execution_health_and_incidents_spec.spl`

### TODO790: Native MCP/LSP rebuild endurance and Node lifecycle qualification

# TODO: (mcp-lsp-native-endurance) Rebuild native simple_mcp_server and simple_lsp_mcp_server from release/1.0.0 and qualify check-mcp-lsp-endurance, lsp_process_lifecycle_test.cjs, and mcp_failure_prevention_spec

Status: OPEN. The Nov 21 prebuilt `simple_lsp_mcp_server` binary failed `shutdown` in `scripts/check/check-mcp-lsp-endurance.shs` prior to landing PR #13664, and `node` was absent on the build host. Rebuild native wrappers from current `release/1.0.0` sources and qualify `check-mcp-lsp-endurance.shs`, `test/02_integration/app/simple_lsp_mcp/lsp_process_lifecycle_test.cjs`, and `test/03_system/app/mcp/feature/mcp_failure_prevention_spec.spl` with `orphan_children=0`.

### TODO791: Interpreter, ExecIR, JIT, and AOT benchmark qualification and cache-witness wiring

# TODO: (interp-jit-benchmark-qualification) Benchmark admitted interpreter, ExecIR, Fast/Optimized JIT, and AOT/loader receipts and wire jit_cache_witness_v1 into runtime cache invalidation

Status: OPEN. Execute Plan §3 and §5.1–§5.3 benchmark comparisons on admitted native binaries using real execution receipts, and wire `jit_cache_witness_v1` and typed IR transfer into runtime cache invalidation (`tiered_jit_manager.spl`).

### TODO792: Long-run 1-4h and 24-72h memory and resource endurance soak CI runs

# TODO: (long-run-endurance-soak) Schedule and qualify 1-4h nightly and 24-72h weekly endurance soaks tracking post-warmup RSS slope, FDs, children, and JIT generation churn

Status: OPEN. Execute Plan §8 and §14 endurance matrix once Stage 4 native server artifacts are promoted, recording first/last checkpoint RSS/private memory trend, FD/child balance, and 1,000-generation code-cache churn without unexplained retention or orphans.

### TODO793: Optional central incident report server and credential-isolated GitHub outbox worker

# TODO: (report-server-github-worker) Implement optional central incident report server and credential-isolated GitHub outbox worker consuming OutboxStoreV1 and github_plan_publication_v1

Status: OPEN. Implement the opt-in remote ingest server and outbox delivery worker per Plan §9.1 and §10, preserving offline local operation and explicit GitHub publication authorization (`Disabled` by default).

### TODO794: Cross-platform watchdog and release admission matrix qualification

# TODO: (cross-platform-release-matrix) Qualify Linux, Windows, macOS, BSD, SimpleOS, and baremetal/noalloc watchdog/process capabilities and finalize migration/rollback docs

Status: OPEN. Execute Plan §13 and §14.1 qualification across supported host/target platforms, verifying minimal/noalloc dependency closure and operator migration/rollback guides before release admission.
