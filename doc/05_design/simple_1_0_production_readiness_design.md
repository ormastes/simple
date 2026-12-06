# Design – Simple 1.0 Production Readiness (Language, Runtime, and Developer Tools)

**Date:** 2026-12-06  
**Status:** Proposed  
**Branch / Top Commit:** `release/1.0.0` (`19d78d052c3`; audited memo baseline `561151a99bb5`)  
**Decision Memo & Implementation Plan:** [simple_1_0_production_readiness_2026-12-06.md](../03_plan/release/1.0.0/simple_1_0_production_readiness_2026-12-06.md)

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
| Gate 1 · Trustworthy test execution | **Full CLI handoff** (Stage 3 producer -> Phase 4 build/validation or blocked diagnostic; actual counts + both digests); replay cited Linux whole-test, Windows MSVC backend/log, and macOS serial closure failures. | `.github/workflows/whole-test-lanes.yml`, `.github/workflows/platform-wide-rc.yml`, Caret product->target->scenario->phase view |
| Gate 2 · Hosted language surface | **Native semantic parity** (struct value/ref extraction in list/dict across engines with fallback off); **MIR type-lowering** 5 existing specs executed on release runner + 10,000-field reconciliation; **Incremental build correctness** (macro/AOP edit + interrupted worker retry = clean build); cached vs. fresh `extreme_public_api` admission parity. | `test/01_unit/compiler/50.mir/*_spec.spl`, `test/03_system/app/compiler/feature/dir_tldr_aspect_*_spec.spl`, `doc/08_tracking/api_surface/README.md` |
| Gate 3 · Installable SDK & tools | **Clean desktop install** (release/debug install, Unicode edit, idempotent format, DAP breakpoint/locals/continue, MCP child cleanup); **REPL effect isolation** (append-once + read-only expr + invalid syntax); **Offline upgrade failure** (A active, B interrupted/expired -> A still launches); **Portable deployment** (no compiler checkout). | `src/app/cli/dispatch/table.spl`, `src/app/lsp/main.spl`, `src/app/dap/adapter/local.spl`, `src/app/repl/main.spl`, `src/app/install/main.spl`, `src/app/pkg/registry_offline.spl`, `src/app/pkg/registry_graph_replay.spl` |
| Gate 4 · Service & platform claims | **Channel overload** (finite provider full -> unique payload retained -> drain 1 -> retry delivers once -> close); steady-state service soak (RSS, FDs, threads/fibers, graceful shutdown, Spy on/off); native receipts for Linux x86-64, Linux ARM64 (with admitted LLVM/toolchain), macOS ARM64, Windows GNU, Windows MSVC. | `src/lib/nogc_sync_mut/concurrent/typed_channel.spl`, `config/ci_platform_tiers.sdn`, `doc/09_report/carbon_96_cross_language_matrix_2026-12-06.md` |
| Gate 5 · Promote & sustain 1.x | Signed support matrix linked to exact tested `artifact_digest`s; compatibility & patch policy; previous-version consumer corpus + C callback build/test; defective-patch rollback drill. | `release/version.sdn`, `release/support.sdn`, `src/app/release/product_inventory.spl`, generated versioned install pages |
