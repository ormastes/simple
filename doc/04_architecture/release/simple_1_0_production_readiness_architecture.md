# Architecture – Simple 1.0 Production Readiness (Carbon & MDSOC Aligned)

**Date:** 2026-12-06  
**Status:** Active  
**Release Line:** `release/1.0.0` (`1.0.0-rc.1`)  
**Decision Memo:** [simple_1_0_production_readiness_2026-12-06.md](../../03_plan/release/1.0.0/simple_1_0_production_readiness_2026-12-06.md)  
**Carbon Replan:** [simple_1_0_production_readiness_carbon_review_replan_2026-12-06.md](../../03_plan/release/1.0.0/simple_1_0_production_readiness_carbon_review_replan_2026-12-06.md)  
**Design:** [simple_1_0_production_readiness_design.md](../../05_design/simple_1_0_production_readiness_design.md)

---

## 1. Architectural Overview

The Simple 1.0 production-readiness architecture organizes release engineering, compiler semantic parity, developer tools, bounded-service runtime diagnostics, and compatibility governance along strict **owning-layer** and **Carbon DOD** boundaries:

1. **Authority Separation (SDN-First):**
   - `release/version.sdn` (`simple-release-version/1`) owns product SemVer, channel, and ABI/protocol integers (`compiler_abi: 7`, `bootstrap_protocol: 4`, `package_format: 3`).
   - `release/support.sdn` (`simple-release-support/2`) owns required channel obligations (`rc`, `beta`, `stable`).
   - `config/ci_platform_tiers.sdn` owns stable vs. experimental runner tiers.
   - `release/dependency_license_inventory_v1.sdn` owns primary license (`Apache-2.0`), owned-code vs. third-party vendored boundaries, and build-only toolchain inventory.
2. **Fail-Closed Gate Pipeline (Gates 1–5):**
   - **Gate 1 (Trustworthy Test & Bootstrap Execution):** `resolve-phase4-cli` hands one SHA-256-verified Phase 4+ CLI digest to all four whole-test lanes (`run-whole-test-lanes.shs`); `target_backend_policy_v1.spl` resolves default backends strictly from admitted target capabilities; `caret_qualification_view_v1.spl` surfaces `product -> target -> scenario -> failing_phase` with `suites_executed: 0` on runner block.
   - **Gate 2 (Hosted Language & Cache Parity):** Independent expected-result probes (`language_contract_parity_spec.spl`, `cross_engine_parity_receipt_spec.spl`), MIR 10k-field & macro/AOP incremental parity, C-callback SFFI layout/disposal checks, and policy-bound `compile_options_hash.spl` refusing cached SMF/native admission whenever `extreme_public_api_denies_cached_admission_v1()` is `true`.
   - **Gate 3 (Installable SDK, REPL & Developer Tools):** Persistent `ReplSession` (`src/app/repl/session.spl`), capability-honest `LocalAdapter` DAP, live stdio LSP/fmt/MCP E2E, `cli_command_registry_v1()` projection parity, and fail-closed offline frozen-diamond replay (`registry_offline.spl`, `registry_graph_replay.spl`).
   - **Gate 4 (Bounded Service Runtime & Platform Qualification):** Atomic `ChannelSendStatus` / `CheckedSendError<T>` (`typed_channel.spl`, C `runtime_native.c`, Rust `channels.rs`), fail-closed POSIX/macOS `rt_serial_open` baud validation, 500-item service soak, and redacted `service_diag_bundle_v1.spl` with Spy-off/on comparison.
   - **Gate 5 (Union Promotion & 1.x Sustainability):** `QualificationReceiptV2` + `promote_matrix_v2_cli.spl` enforcing fail-closed union evaluation across all five CI-stable triples, previous-version consumer corpus (`two_pkg_cli` + `c_callback_consumer`), rollback drill, and `simple_1_x_compatibility_policy.md`.

---

## 2. Module & Carbon Pack Ownership

| Layer / Carbon Pack | Modules | Architectural Invariant |
|---|---|---|
| `src/compiler/00.common` (`compiler_front`) & `80.driver` (`compiler_driver`) | `api_publication_activation_v1.spl`, `compile_options_hash.spl`, `driver_types.spl`, `driver_pipeline_passes.spl` | Policy disposition (`deny` vs. `warn_only` vs. `advisory` vs. `off`) binds directly into cache keys; mandatory no-GC borrow checking cannot be waived. |
| `src/lib/nogc_sync_mut/concurrent` & `io` (`simple_nogc_sync_mut`) | `channel.spl`, `typed_channel.spl`, `serial_baud.spl` | Preserves legacy scalar `rt_channel_send` ABI while exposing atomic `CheckedSendError<T>` and fail-closed serial baud checks. |
| `src/lib/nogc_sync_mut/trace` (`simple_nogc_sync_mut`) | `service_diag_bundle_v1.spl` | Pure-Simple SDN diagnostic redaction and Spy-on/off comparison; zero imports from `src/app/cli/main.spl` or `bootstrap_main.spl` (0 slim-closure impact). |
| `src/app/release` | `qualification_receipt_v2.spl`, `qualification_receipt_v2_io.spl`, `promote_matrix_v2_cli.spl`, `caret_qualification_view_v1.spl`, `target_backend_policy_v1.spl`, `product_inventory.spl`, `support_policy.spl` | Separates `producer_digest` from `compiler_under_test_digest`, enforces producer phase `>= 3`, forbids silent fallback, and evaluates union promotion fail-closed. |
| `src/app/cli`, `repl`, `dap`, `pkg` | `command_registry.spl`, `dispatch/table.spl`, `session.spl`, `adapter/local.spl`, `registry_offline.spl`, `registry_graph_replay.spl` | Single-source CLI projection, once-per-submission REPL context, honest DAP capability flags, and atomic prefix staging. |

---

## 3. Canonical SDN Schema Registry

| Schema Identifier | Producer Module | Purpose |
|---|---|---|
| `simple-qualification-receipt/2` | `qualification_receipt_v2.spl` | Per-target/role qualification receipt separating `producer_digest` and `compiler_under_test_digest`. |
| `simple-promotion-verdict/2` | `promote_matrix_v2_cli.spl` | Fail-closed multi-target SDK union promotion verdict. |
| `simple-caret-qualification-view/1` | `caret_qualification_view_v1.spl` | Caret UI `product -> target -> scenario -> failing_phase` projection with command & log links. |
| `simple-target-backend-policy/1` | `target_backend_policy_v1.spl` | Target-admitted backend resolution (`llvm` default on MSVC; explicit unavailable backend rejected). |
| `simple-service-diag-bundle/1` | `service_diag_bundle_v1.spl` | Secret/home-path redacted service diagnostic bundle with resource snapshot. |
| `simple-service-spy-compare/1` | `service_diag_bundle_v1.spl` | Matched-binary Spy-off vs. Spy-on parity & resource delta verdict. |
| `simple-c-callback-consumer-check/1` | `test/fixtures/release_1_0/c_callback_consumer/` | C11 layout, ABI v7 admission, callback ownership, and exact-once disposal check. |

---

## 4. Trust Boundaries & Zero-Closure Constraint

1. **No Rust-seed / Phase 1–2 promotion:** `run-whole-test-lanes.shs` and `QualificationReceiptV2` reject `producer_phase < 3`.
2. **No silent fallback:** `target_backend_policy_v1.spl` and `QualificationReceiptV2` reject `fallback_occurred: true` and explicit un-admitted backend requests.
3. **No runtime-boundary leaks:** All new `.spl` modules use `app.io.mod` / `std.nogc_sync_mut.io.*` facades; verified clean by `scripts/audit/direct-env-runtime-guard.shs`.
4. **Zero slim-core closure growth:** `src/app/cli/main.spl` and `bootstrap_main.spl` remain untouched; `scripts/build/build-carbon-libs.shs --check-versions` verifies `16/16` packs acyclic.
