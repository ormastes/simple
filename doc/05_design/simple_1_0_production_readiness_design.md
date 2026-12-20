# Design – Simple 1.0 Production Readiness (Language, Runtime, and Developer Tools)

**Date:** 2026-12-06  
**Status:** Carbon-Reviewed & Active  
**Branch / Top Commit:** `release/1.0.0` (`c3b4c62ded5`; audited memo baseline `561151a99bb5`)  
**Decision Memo & Implementation Plan:** [simple_1_0_production_readiness_2026-12-06.md](../03_plan/release/1.0.0/simple_1_0_production_readiness_2026-12-06.md)  
**Carbon Review & Replan:** [simple_1_0_production_readiness_carbon_review_replan_2026-12-06.md](../03_plan/release/1.0.0/simple_1_0_production_readiness_carbon_review_replan_2026-12-06.md)  
**Architecture:** [simple_1_0_production_readiness_architecture.md](../04_architecture/release/simple_1_0_production_readiness_architecture.md)

---

## 1. Context

Simple 1.0 already implements most components of its compiler, runtime, package manager, developer tools, and release pipelines. The blocking gap to a credible 1.0 production claim is not missing surface area, but end-to-end qualification and contract fidelity along the exact path an application team relies on:

1. Install an identified, role-labeled release on a named host.
2. Build and test a multi-package application with locked dependencies.
3. Diagnose failures accurately in CLI, REPL, LSP, DAP, and MCP tools.
4. Deploy the built executable without a compiler checkout.
5. Upgrade or roll back deterministically.

This design translates §3 and §4 of the [2026-12-06 production readiness decision memo](../03_plan/release/1.0.0/simple_1_0_production_readiness_2026-12-06.md) into concrete component boundaries, SDN receipt/contract extensions, owning-layer fixes, and SSpec/SPipe verification gates grounded in the `release/1.0.0` codebase.

---

## 2. Components and Ownership Boundaries

| Subsystem | Owning Modules / Workflows | Design Responsibility |
|---|---|---|
| Release contract & product inventory | `release/version.sdn`, `release/support.sdn`, `config/ci_platform_tiers.sdn`, `src/app/release/product_inventory.spl`, `src/app/release/support_policy.spl` | Separate product roles (bootstrap, hosted SDK, developer tools, optional profiles), aggregate multi-target receipts per candidate digest, and gate promotion fail-closed. |
| Whole-test CLI handoff & Windows bootstrap | `.github/workflows/whole-test-lanes.yml`, `.github/workflows/platform-wide-rc.yml`, `.github/workflows/candidate.yml` | Build/resolve one candidate-matched Phase 4 CLI per host, distribute its digest to all four test lanes, select Windows default backend from admitted capabilities, and always export staged failure logs. |
| Executable language contract | `doc/07_guide/language/value_semantics_by_engine.md`, `doc/07_guide/language/dict_iteration_order.md`, `doc/04_architecture/runtime/runtime_family_support_matrix.md`, `src/compiler/00.common/api_publication_activation_v1.spl`, `src/compiler/80.driver/driver_pipeline_passes.spl` | Run independent expected-result fixtures across claimed engines with fallback disabled; publish effective robustness profile and test cached SMF/native admission parity. |
| Checked typed channels | `src/lib/nogc_sync_mut/concurrent/channel.spl`, `src/lib/nogc_sync_mut/concurrent/typed_channel.spl`, `doc/04_architecture/runtime/channel_provider_contract.md` | Expose authoritative send rejection reasons (`Accepted`, `Full`, `Closed`, `UnsupportedTransfer`) at the provider boundary and add a non-breaking checked typed send API returning unsent ownership. |
| Persistent REPL session | `src/app/repl/main.spl` | Replace accumulated-source `simple run` re-execution with a single persistent interpreter context per interactive session so side effects run exactly once. |
| Build & incremental invalidation | `src/app/build/scheduler/dir_job_policy_v1.spl`, `test/03_system/app/compiler/feature/dir_tldr_aspect_*_spec.spl` | Prove clean-vs-incremental parity across multi-package macro/AOP edits and interrupted worker retries with atomic object publication. |
| Developer tools & onboarding | `src/app/cli/dispatch/table.spl`, `src/app/lsp/main.spl`, `src/app/dap/adapter/local.spl`, `.github/workflows/platform-wide-tools-rc.yml`, `README.md` | Project CLI help/docs/smoke manifests from the command registry, test LSP/DAP/MCP over real sessions, and publish versioned clean-host install pages with validated links. |
| Offline package, service soak & platform qualification | `src/app/install/main.spl`, `src/app/pkg/registry_offline.spl`, `src/app/pkg/registry_graph_replay.spl`, `src/runtime/runtime_core_io_exports.c` | Qualify air-gapped frozen-lock rebuilds, rollback on interrupted activation, bounded service resource soak, and per-triple native receipts across the five CI-stable triples. |

---

## 3. Data Model and Contracts (SDN-First)

### 3.1 Product Role and Support Matrix Join

Preserve the existing authority split:
- `release/version.sdn` (`simple-release-version/1`) owns source SemVer (`1.0.0-rc.1`), line, channel, and protocol/ABI integers.
- `release/support.sdn` (`simple-release-support/2`) owns channel target requirements.
- `config/ci_platform_tiers.sdn` owns runner tier coverage.
- `src/app/release/product_inventory.spl` (`simple-product-inventory/1`, `ReleaseProduct`, `project_release_products`) projects obligations and joins them against candidate receipts without conflating independent tool versions with compiler SemVer.

Each published release asset carries an explicit product role:
- `bootstrap_compiler`: builds the next stage on a named host with declared prerequisites.
- `hosted_sdk`: compiles, links, and executes user applications for a declared triple, ABI, backend, and runtime family.
- `developer_tools`: independently tagged CLI/test/fmt/LSP/DAP/MCP bundle pinned to an exact compiler digest or tested compatibility range.
- `optional_product`: JIT, additional backends, embedded/RTOS, web, GUI, XRay/Spy, and hardware plugins with isolated qualification rows.

### 3.2 Candidate Qualification Receipt Extension (SDN)

Extend existing versioned qualification receipts (referenced by digest where external) with the following required fields:

```sdn
receipt:
  schema: simple-qualification-receipt/2
  source_commit: "<40-hex-sha>"
  product_role: "bootstrap_compiler | hosted_sdk | developer_tools | optional_product"
  producer_phase: 4
  producer_digest: "sha256:..."
  compiler_under_test_digest: "sha256:..."
  artifact_digest: "sha256:..."
  tools_compiler_compat: "exact:<sha256> | range:<semver>"
  host_triple: "x86_64-unknown-linux-gnu"
  target_triple: "x86_64-unknown-linux-gnu"
  abi: "gnu | msvc | darwin"
  backend: "llvm | cranelift | interpreter | jit"
  runtime_family: "gc_async_mut | nogc_sync_mut | nogc_async_mut | nogc_async_mut_noalloc | common"
  build_profile: "debug | release | robust"
  scenario_manifest_digest: "sha256:..."
  counts:
    expected: 0
    executed: 0
    passed: 0
    failed: 0
    skipped: 0
  outcome: "passed | failed | blocked | unexecuted"
  log_ref: "<artifact-or-url>"
```

Promotion invariants:
1. **Producer vs. SUT separation:** `producer_digest` and `compiler_under_test_digest` are always distinct fields; a prior full CLI cannot silently certify today's compiler without building/testing today's candidate.
2. **Fail-closed scenario accounting:** Missing tools, skipped mandatory scenarios, or silent backend fallbacks resolve to `blocked` or `unexecuted` and forbid promotion. Expected failures and optional scenarios are recorded in separate collections.
3. **Immutable bytes:** Candidate bytes are staged once; promotion references the exact tested `artifact_digest`. Rebuilding new bytes mints a new candidate.
4. **Union evaluation:** Single-job target enforcement (`check_single_job_coverage` in `src/app/release/support_policy.spl`) may remain per-job, while promotion evaluates the union of all required product/target receipts for the advertised SDK.

### 3.3 Checked Channel Outcome Contract

Current state in `src/lib/nogc_sync_mut/concurrent/typed_channel.spl`:
- `SendError<T>` defines only `Closed(value: T)`.
- `Sender<T>.send(value)` calls `self._channel.try_send(value)` (boolean) and maps any `false` return to `Err(SendError.Closed(value: value))`, conflating full-queue backpressure with channel closure.

Design:
1. Keep the existing scalar ABI and legacy `Channel.try_send` / `Sender<T>.send` intact to avoid breaking existing exhaustive `match SendError<T>` callers.
2. Add a versioned provider operation returning an explicit outcome code atomically at the enqueue/reject decision point:
   - `Accepted`
   - `Full` (temporary backpressure; channel still open)
   - `Closed` (peer disconnected or closed)
   - `UnsupportedTransfer` (payload/transfer policy rejected by provider)
3. Expose a new checked typed API on `Sender<T>` (e.g., `try_send_checked(value: T) -> Result<(), CheckedSendError<T>>`) where `CheckedSendError<T>` carries `Full(value: T)`, `Closed(value: T)`, and `UnsupportedTransfer(value: T)` so ownership of unsent values is preserved across retries.
4. Record the active channel provider per product/runtime family so bounded vs. unbounded queue guarantees match `doc/04_architecture/runtime/channel_provider_contract.md`.

### 3.4 Persistent REPL Session Architecture

Current state in `src/app/repl/main.spl` (`repl_eval_code`, `repl_eval_expression`, lines 276–311):
- Every accepted declaration/statement appends to `REPL_ACCUMULATED`, writes `REPL_TEMP_PATH`, and spawns `process_run(simple_bin, ["run", REPL_TEMP_PATH])`.
- Subsequent expressions replay all prior side effects (file writes, network calls, mutations).

Design:
1. Maintain one persistent interpreter session context per interactive REPL process, sharing interpreter evaluation services with script execution.
2. Execution lifecycle per submission:
   - Parse and type-check the submission against current session bindings before executing.
   - On syntax or type error: return diagnostics without mutating session bindings or executing code.
   - Execute the validated submission **exactly once**; commit new bindings only on successful completion.
   - On runtime error: report error without automatic retry or replay of earlier statements (external side effects prior to failure are not rolled back).
3. Provide explicit `:reset` / `:clear` session commands that intentionally recreate a fresh interpreter context.

### 3.5 Robustness Policy & Cached Admission Visibility

Current state in `src/compiler/00.common/api_publication_activation_v1.spl`:
- With `SIMPLE_EXTREME_PUBLIC_API` unset, `extreme_public_api_warn_only_v1()` is `true` and `extreme_public_api_denies_cached_admission_v1()` returns `false`, even at `robust` profile.
- Separately, `src/compiler/80.driver/driver_pipeline_passes.spl` rejects disabling borrow/ownership checks in admitted strict no-GC modules.

Design:
1. Emit the effective safety profile and rule disposition (`deny` vs. `warn_only`) in build diagnostics and qualification receipts.
2. Complete the remaining exported-stdlib migration before flipping `SIMPLE_EXTREME_PUBLIC_API` default to `deny` under `robust`.
3. Verify both fresh compilation and cached SMF/native no-op admission against the same violating fixture so cached admission never silently bypasses an active `deny` rule.

### 3.6 Caret Qualification View (`simple-caret-qualification-view/1`)

- Owner: `src/app/release/caret_qualification_view_v1.spl`.
- Projects `QualificationReceiptV2` records into `CaretQualificationRowV1` (`product_role`, `target_triple`, `scenario_id`, `outcome`, `failing_phase`, `suites_executed`, `expected_suites`, `passed_suites`, `failed_suites`, `skipped_suites`, `command`, `log_ref`).
- Any runner-resolution failure (`outcome == "blocked"` or `"unexecuted"` or `producer_phase < 3`) forces `suites_executed: 0` and `failing_phase: "runner_resolution"`; `fallback_occurred: true` resolves to `failing_phase: "backend_admission"`; `skipped > 0` resolves to `failing_phase: "mandatory_skip"`.
- Emits canonical SDN (`format_caret_qualification_view_sdn_v1`) and Markdown summary tables (`format_caret_qualification_summary_md_v1`).

### 3.7 Target Admitted-Backend Selection Policy (`simple-target-backend-policy/1`)

- Owner: `src/app/release/target_backend_policy_v1.spl`.
- Resolves defaults strictly from each target triple's admitted capability list:
  - `x86_64-pc-windows-msvc` admits `["llvm"]` (never defaults to `cranelift`).
  - `x86_64-pc-windows-gnu`, `x86_64-unknown-linux-gnu`, `aarch64-unknown-linux-gnu`, and `aarch64-apple-darwin` admit `["llvm", "cranelift"]` with `"llvm"` default.
- Explicit requests for an un-admitted backend (e.g., `cranelift` on `x86_64-pc-windows-msvc`) or unknown target triple fail closed (`admitted: false`, `selected_backend: ""`) with explicit diagnostics and zero silent fallback.

### 3.8 Redacted Service Diagnostic Bundle & Spy Parity (`simple-service-diag-bundle/1`, `simple-service-spy-compare/1`)

- Owner: `src/lib/nogc_sync_mut/trace/service_diag_bundle_v1.spl`.
- Redacts `Bearer`/`Basic` credentials, URL userinfo (`://<userinfo>@`), sensitive key-value pairs (`token`, `access_token`, `refresh_token`, `api_key`, `apikey`, `secret`, `client_secret`, `password`, `passwd`, `pwd`, `authorization`, `private_key`, `session_id`, `cookie`), and host home prefixes (`/home/<user>/`, `/Users/<user>/`, `C:\Users\<user>\`) while preserving `build_id`, `runtime_family`, repo-relative paths, spans, and actionable error codes.
- `compare_spy_on_off_v1` requires matching `build_id`, `runtime_family`, `target_triple`, `requests_completed`, and `result_checksum` across `spy_enabled=false` and `spy_enabled=true` bundles, computing `rss_delta_kib` and `alloc_delta` and failing closed on any divergence.

### 3.9 Previous-Version C-Callback Consumer Corpus ABI Contract (`simple-c-callback-consumer-check/1`)

- Owner: `test/fixtures/release_1_0/c_callback_consumer/{callback_lib.h,callback_lib.c,callback_consumer_harness.c}`.
- Pins `SIMPLE_CONSUMER_ABI_V1` to `7u` matching `release/version.sdn` (`compiler_abi: 7`).
- Verifies C11 struct layout/alignment (`sizeof(SimpleConsumerRecordV1) == 24`), fail-closed rejection of incompatible ABI versions before allocation, callback user-context ownership forwarding, exact-once `drop_fn` disposal, and rejection of post-dispose invoke or double dispose.

### 3.10 Carbon DOD Constraints

- All new modules keep zero slim-core closure impact on `src/app/cli/main.spl` and `bootstrap_main.spl`, keep `scripts/build/build-carbon-libs.shs --check-versions` (`16` packs, `0` cycles) and `scripts/check/check-api-arch-guard.shs` green, and route env/process operations exclusively through stdlib/app facades.

---

## 4. Key Architectural Decisions

| # | Decision | Rationale |
|---|---|---|
| D1 | **Qualify Linux x86-64 hosted CLI SDK first; keep other 4 CI-stable triples visible with independent receipts.** | Matches `release/support.sdn` stable-channel policy while preventing premature general-purpose claims across all five triples. |
| D2 | **Distribute one candidate-matched Phase 4 CLI digest across all four whole-test lanes.** | Eliminates runner-local/release-list drift seen on `2c9b421caa60` and guarantees nonzero, audited execution counts per lane. |
| D3 | **Resolve default Windows backend from admitted capability policy; reject explicit unavailable requests.** | Prevents the `3218affcdc08` failure where Stage 2 frontend smoke chose Cranelift despite policy rejection, without introducing silent fallback. |
| D4 | **Introduce a new `CheckedSendError<T>` API rather than mutating `SendError<T>` in place.** | Preserves exhaustive-match compatibility for existing callers while delivering P0 service backpressure correctness. |
| D5 | **Author independent expected-result fixtures for cross-engine semantic parity.** | Engine agreement alone cannot detect shared lowering bugs; recording actual executed engine with fallback disabled prevents masked failures. |
| D6 | **Keep `doc/03_plan/release/1.0.0/simple_1_0_production_readiness_2026-12-06.md` as the milestone/gate authority and this doc as the component design.** | Maintains clean separation between delivery gates/decisions (`03_plan`) and internal component contracts (`05_design`). |

---

## 5. Failure Handling

| Failure Scenario | Required System Response |
|---|---|
| Whole-test lane cannot resolve candidate-matched Phase 4 CLI | Fail fast before test discovery, record `executed: 0` and `outcome: blocked` in receipt and Caret view; never fall back to an unrelated older CLI. |
| Requested backend unavailable on host/target (e.g., Cranelift on Windows MSVC) | Default selection uses admitted capability policy; explicit `--backend` request for an unavailable backend returns a hard error with no silent fallback. |
| Windows strict bootstrap / smoke job fails | Export the actual staged failure log directory unconditionally via CI upload step. |
| Channel queue full while open | `try_send_checked` returns `Err(CheckedSendError.Full(value))`, returning ownership of `value` so callers can apply backpressure and retry after drain. |
| REPL submission has syntax/type error | Reject before execution, preserve existing session bindings, keep session interactive. |
| Serial baud rate unsupported on macOS (`B57600`/`B115200` guards in `src/runtime/runtime_core_io_exports.c`) | Keep build closure, runtime device behavior, and advertised baud support as separate tested facts; surface or document unsupported speed instead of silently falling through undocumented defaults. |
| Offline package upgrade interrupted or frozen snapshot expired | Keep previous active generation launchable, return deterministic recovery diagnostic naming the failed operation and dependency. |
| Missing optional plugin on clean deployment host | Deployed app starts and returns documented capability error when optional plugin feature is invoked, without requiring a compiler checkout. |

---

## 6. Verification & Acceptance Mapping (SSpec / SPipe)

Deliveries follow the 5-stage gate sequence in §4 of the [implementation plan](../03_plan/release/1.0.0/simple_1_0_production_readiness_2026-12-06.md):

| Gate | Required Acceptance Scenarios | Verification Artifacts / Owners |
|---|---|---|
| Gate 1 · Trustworthy test execution | **Full CLI handoff** (`whole_test_cli_handoff_spec`), Windows failure-log staging, Caret `product -> target -> scenario -> failing_phase` view & Windows MSVC vs. MinGW admitted-backend policy (`caret_view_and_backend_policy_spec`). | `.github/workflows/whole-test-lanes.yml`, `.github/workflows/windows-build.yml`, `src/app/release/{caret_qualification_view_v1,target_backend_policy_v1}.spl`, `doc/06_spec/03_system/app/release/feature/{whole_test_cli_handoff_spec,caret_view_and_backend_policy_spec}.md` |
| Gate 2 · Hosted language surface | **Native semantic parity** (`language_contract_parity_spec`, `cross_engine_parity_receipt_spec`); **MIR type-lowering** 5 existing specs + 10k-field reconciliation; **Incremental build correctness** (`incremental_macro_aop_clean_parity_spec`); cached vs. fresh `extreme_public_api` parity (`robustness_cached_admission_parity_spec`, `e4_cache_identity_api_guard_spec`, `extreme_public_api_e3_progress_spec`). | `src/app/test/language_contract_runner.spl`, `src/compiler/80.driver/cache/compile_options_hash.spl`, `doc/08_tracking/api_surface/extreme_public_api_flip_readiness_2026-12-06.md`, `doc/06_spec/03_system/compiler/*.md` |
| Gate 3 · Installable SDK & tools | **Clean desktop install & live tools** (`developer_tools_contract_spec`, `lsp_fmt_mcp_session_e2e_spec`, `cli_registry_projection_parity_spec`); **REPL effect isolation** (`repl_effect_isolation_spec`); **Offline upgrade failure** (`release_promotion_and_offline_deploy_spec`, `offline_frozen_diamond_drill_spec`). | `src/app/cli/command_registry.spl`, `src/app/lsp/main.spl`, `src/app/dap/adapter/local.spl`, `src/app/repl/session.spl`, `src/app/pkg/{registry_offline,registry_graph_replay}.spl`, `doc/06_spec/03_system/app/{tools,repl,release}/feature/*.md` |
| Gate 4 · Service & platform claims | **Channel overload & service soak** (`channel_overload_spec`, `service_bounded_soak_spec`); **Redacted service diagnostic bundle & Spy parity** (`service_diag_bundle_and_spy_parity_spec`); **Fail-closed serial & native C selfcheck** (`native_c_channel_serial_selfcheck_spec`). | `src/lib/nogc_sync_mut/concurrent/typed_channel.spl`, `src/lib/nogc_sync_mut/trace/service_diag_bundle_v1.spl`, `src/runtime/{runtime_native,runtime_core_io_exports}.c`, `doc/06_spec/03_system/{lib/concurrent,runtime}/*.md` |
| Gate 5 · Promote & sustain 1.x | `QualificationReceiptV2` + 5-triple matrix gate CLI (`qualification_receipt_v2.spl`, `qualification_receipt_v2_io.spl`, `promote_matrix_v2_cli.spl`, `release_matrix_projection_spec`, `promote_matrix_cli_e2e_spec`); dependency/license inventory (`release/dependency_license_inventory_v1.sdn`); compatibility policy, two-package CLI & rollback drill (`two_package_cli_and_rollback_spec`); C-callback consumer corpus ABI check (`consumer_corpus_c_callback_abi_spec`). | `release/{version,support,dependency_license_inventory_v1}.sdn`, `doc/07_guide/release/simple_1_x_compatibility_policy.md`, `test/fixtures/release_1_0/{two_pkg_cli,c_callback_consumer}/`, `doc/06_spec/03_system/app/release/feature/*.md` |
