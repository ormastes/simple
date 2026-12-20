# Non-Functional Requirements — Conceptual Interface, SDN Contracts, SSpec Help & Configuration Architecture (Carbon)

**Date:** 2026-12-10 (KST)
**Feature Slug:** `conceptual_interface_sdn_sspec_help_config_carbon`

---

| ID | Category | Target / Gate | Verification Method |
|---|---|---|---|
| `NFR-CID-001` | CLI Fast-Path Startup | Zero regression on `simple --help` / `--version`; workspace `simple --help` must not fail with stale CLI surface notice. | Direct Stage-2 execution (`"$STAGE2_SIMPLE" --help`) + `cli_help_alignment_spec.spl`. |
| `NFR-CID-002` | Slim-Core Closure Preservation | `CLI_MAIN_CLOSURE_CEILING <= 1669`, `DEFAULT_COMPOSITION_CLOSURE_CEILING <= 26`, zero new unresolved imports. | `slim_core_closure_ratchet_spec.spl` (`SIMPLE_LIB=src`). |
| `NFR-CID-003` | `lib-split` Unit DAG Purity | Zero new back-edges, zero upward compiler->app imports, zero unmapped files across `src/lib`, `src/compiler`, and `src/app`. | `sh scripts/check/check-lib-unit-graph.shs` and `sh scripts/check/check-compiler-app-unit-graph.shs`. |
| `NFR-CID-004` | Carbon Pack Versioning | Every additive public API change in `src/lib/common` (`simple_common`) and `src/compiler/90.tools` (`compiler_codegen`) bumps semver/abi_minor cleanly in `config/build/carbon_lib_packs.sdn`. | `sh scripts/build/build-carbon-libs.shs --check-versions --base origin/release/1.0.0`. |
| `NFR-CID-005` | Pure-Simple & Guard Hygiene | Zero new `rt_*` calls, zero `rt_env_get`/`rt_process_run` in app/gc leaves, zero `Option == nil` readers, zero unexempted `primitive_api` additions (`SPL-BOOL-001`), zero `.spl` files in `doc/06_spec/`. | `direct-env-runtime-guard.shs`, `compiler-sync-io-audit.shs`, `check-primitive-api-added.shs`, `check-nil-option-reader-mix.shs`, `find doc/06_spec -name '*_spec.spl'`. |
| `NFR-CID-006` | Config Hot-Path & Single-Flight | `0` physical loads for unrelated groups; `1` physical load across 100 concurrent first acquires on the same group/generation; `0` I/O on leased field read. | Unit concurrency test (`cid_config_async_runtime_spec.spl`) + Stage-2 native probe counter. |
| `NFR-CID-007` | Help & Search Latency | Already-loaded CLI short help render `<= 1 ms`; loaded F1 context help lookup `<= 5 ms` P95; warm search over 10k indexed topics `<= 20 ms` P95 (measured on native Stage-2 binary). | `cid_native_qual_probe` deterministic microbenchmark output in evidence receipt. |
| `NFR-CID-008` | SDN-Default / JSON-Interop | All new interface/config/sync/catalog/access outputs default to canonical `strict_v1` SDN; JSON emitted only on explicit `--format=json` or existing JSON-RPC/MCP/HTTP wire contracts. | Unit & CLI integration specs verifying SDN output and explicit JSON opt-in. |
| `NFR-CID-009` | Secret & Authority Isolation | `secret://` credentials never appear in `config help`, `config explain`, generated docs, receipts, or `UiAccessSnapshot`; `ConfigAuthorityLockV1` cannot be overridden by workspace/CLI layers. | Negative security tests in `cid_config_async_runtime_spec.spl` and `cid_pilots_cli_ui_config_parity_spec.spl`. |
| `NFR-CID-010` | SPipe Manual & Evidence Quality | Every new/modified spec achieves `GATE >= 95` / `SCAN >= 95`, `0` blockers, `0` stubs, `mirror=current`, and honest `Stage-2` scope labeling. | `sspec-score-seed-lane.shs` / `simple sspec-maintain scan` + Stage-2 native receipt. |
