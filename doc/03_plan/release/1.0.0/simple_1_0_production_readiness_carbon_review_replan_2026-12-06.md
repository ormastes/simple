# Carbon Review & Replan – Simple 1.0 Production Readiness

**Date:** 2026-12-06  
**Branch / Audited Baseline:** `release/1.0.0` (`c3b4c62ded5`)  
**Decision Memo & Plan:** [simple_1_0_production_readiness_2026-12-06.md](simple_1_0_production_readiness_2026-12-06.md)  
**Architecture:** [simple_1_0_production_readiness_architecture.md](../../../04_architecture/release/simple_1_0_production_readiness_architecture.md)  
**Design:** [simple_1_0_production_readiness_design.md](../../../05_design/simple_1_0_production_readiness_design.md)

---

## 1. Carbon Architecture Review Findings

Auditing the 6 December production-readiness memo (`561151a99bb5`) against the live Carbon infrastructure on `release/1.0.0` (`c3b4c62ded5`) confirms that Simple's existing Carbon pack graph, release authority, and runtime/tool subsystems cover the required 1.0 architecture without inventing parallel manifest or scheduler layers:

- **Live Carbon Pack Baseline (`scripts/build/build-carbon-libs.shs --check-versions`):** `PASS — 16 pack(s) verified (rebuild=16 relink_only=0, 0 cycles, versions valid)` across 8 waves (`config/build/carbon_lib_packs.sdn`, `simple.carbon-lib-packs/v1`).
- **Slim-Core Closure Ratchet (`test/01_unit/compiler/driver/slim_core_closure_ratchet_spec.spl`):** `main.spl` (`≤1,460`) and `bootstrap_main.spl` (`≤1,490`) remain untouched by all production-readiness additions; new release/diagnostics owners live in `src/app/release/` and `src/lib/nogc_sync_mut/trace/` with **0 files added** to the slim compiler closure.
- **Bootstrap & Split-Release Alignment:** Production readiness reuses `QualificationReceiptV2`, `promote_matrix_v2_cli`, `cli_command_registry_v1`, and `api_publication_activation_v1` directly while remaining decoupled from the Bootstrap Redesign M1–M6 cutover (`bootstrap_redesign_carbon_review_replan_2026-12-06.md`).

| Plan Area (§1–§4) | Live Carbon State on `release/1.0.0` (`c3b4c62ded5`) | Carbon Replan Decision |
|---|---|---|
| **Gate 1 · Whole-Test Handoff, Caret View & Windows Backend Policy** | `.github/workflows/whole-test-lanes.yml` (`resolve-phase4-cli`), `scripts/check/run-whole-test-lanes.shs` (44 selftests), `.github/workflows/windows-build.yml` failure-log staging landed in Wave 1 (#14762). | Add pure-Simple `caret_qualification_view_v1.spl` (`product -> target -> scenario -> failing_phase`, `suites_executed: 0` on runner block) and `target_backend_policy_v1.spl` (MSVC `llvm`-only default, MinGW independent, no silent fallback). |
| **Gate 2 · Language Contract, MIR 10K, Incremental Parity & API Guard** | `language_contract_parity_spec.spl` (#14771), `cross_engine_parity_receipt_spec.spl` (#14796), MIR 10k-field + macro/AOP parity (#14791), G2/G3/G4 closures (#14799, #14809). | Retain `SIMPLE_EXTREME_PUBLIC_API` default at `warn_only` until full **G1** E3 stdlib migration (13,764 remaining bare-builtin `pub fn`s); enforce fresh-vs-cached parity via `compile_options_hash.spl` and `check-api-arch-guard.shs`. |
| **Gate 3 · Installable SDK, REPL, Tools & Offline Replay** | Effect-isolated `ReplSession` (#14768), honest `LocalAdapter` DAP + LSP/fmt/MCP E2E (#14768, #14806), offline diamond replay + air-gapped guide (#14797), `simple_1_0_install.md`. | Add `cli_registry_projection_parity_spec.spl` proving `cli_command_registry_v1()`, `get_command_table()`, and rendered help agree and all `app_path`s exist; fix broken `../tooling/ai_cli_registration.md` link in `simple_1_0_install.md`. |
| **Gate 4 · Channels, Service Soak, Diagnostics & Native Platforms** | `CheckedSendError<T>` / `try_send_checked` in C + Rust (#14765, #14786), fail-closed serial baud + C selfcheck (#14765, #14804), `service_bounded_soak_spec.spl` (500 items, #14786). | Add pure-Simple `service_diag_bundle_v1.spl` (`simple-service-diag-bundle/1`, secret/home redaction, matched Spy-off/on comparison) + unit/SPipe parity specs with 0 slim-closure impact. |
| **Gate 5 · Promotion Matrix, Licenses & Consumer Corpus** | `QualificationReceiptV2` + `qualification_receipt_v2_io.spl` (#14771, #14798), `promote_matrix_v2_cli.spl` + `dependency_license_inventory_v1.sdn` (#14805), `two_pkg_cli` + `simple_1_x_compatibility_policy.md` (#14792). | Add `c_callback_consumer` C11 SFFI fixture (`SIMPLE_CONSUMER_ABI_V1 7u`, layout/ABI rejection, exact-once `drop_fn`) and `consumer_corpus_c_callback_abi_spec.spl`, linked from the 1.x compatibility policy. |

---

## 2. Wave Completion Status (Waves 1–4)

| Wave | Merged PRs / Branch | Closed Deliverables |
|---|---|---|
| **Wave 1** | #14757, #14762, #14765, #14768, #14771, #14774 | Plan baseline, `resolve-phase4-cli` & Windows log staging, `CheckedSendError<T>` + fail-closed serial baud, effect-isolated REPL + DAP/LSP/install guide, `QualificationReceiptV2`, initial verification report. |
| **Wave 2** | #14786, #14789, #14791, #14792, #14796, #14797, #14798, #14799 | Rust `rt_channel_send_checked` + 500-item soak, cached `extreme_public_api` parity + flip readiness audit, MIR 10k + macro/AOP parity, `two_pkg_cli` + rollback drill + 1.x compat policy, cross-engine parity probe, offline diamond replay, 5-triple matrix gate, G2/G4 + E3 batch 1. |
| **Wave 3** | #14804, #14805, #14806, #14809 | Multi-platform C channel+serial selfcheck CI, `promote_matrix_v2_cli` + `dependency_license_inventory_v1.sdn`, live LSP/fmt/MCP stdio E2E, G3 `compile_options_hash` policy binding. |
| **Wave 4** | `work/prod-readiness-w4-diag-ffi-verify-20261206` | Carbon review/replan, architecture doc, updated Carbon-reviewed design doc, `caret_qualification_view_v1.spl`, `target_backend_policy_v1.spl`, `service_diag_bundle_v1.spl`, `c_callback_consumer` corpus fixture, `cli_registry_projection_parity_spec.spl`, 4 `doc/06_spec` manuals, install link fix, and refreshed verification report. |

---

## 3. Carbon DOD Constraints & Remaining Promotion Gates

1. **Zero closure growth:** Verified by `git diff --stat` (zero changes to `src/app/cli/main.spl`, `bootstrap_main.spl`, or `src/compiler/`).
2. **SDN-first contracts:** Every new schema (`simple-caret-qualification-view/1`, `simple-target-backend-policy/1`, `simple-service-diag-bundle/1`, `simple-service-spy-compare/1`, `simple-c-callback-consumer-check/1`) emits canonical SDN.
3. **Pack & guard invariance:** `scripts/build/build-carbon-libs.shs --check-versions` (`16/16 packs, 0 cycles`), `scripts/check/check-api-arch-guard.shs` (`api_arch_guard_ok=true`), and `scripts/audit/direct-env-runtime-guard.shs` must remain green.
4. **Cooperative review plan:** `N/A` — single high-capability model lane with full unit, SPipe, C11, and `spipe-docgen` verification.
5. **External / non-local blockers before final `1.0.0` GA tag:**
   - Signed native `simple-qualification-receipt/2` runs from hosted/self-hosted CI runners on all 5 stable triples (`x86_64-unknown-linux-gnu`, `aarch64-unknown-linux-gnu` with admitted LLVM toolchain, `aarch64-apple-darwin`, `x86_64-pc-windows-gnu`, `x86_64-pc-windows-msvc`).
   - Full **G1** E3 stdlib migration (`13,764` bare-builtin `pub fn`s) before flipping `SIMPLE_EXTREME_PUBLIC_API` unset default to `deny` under `robust`.
