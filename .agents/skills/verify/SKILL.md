---
name: verify
description: Production readiness verification. Checks SPipe tests for stubs/dummies, implementation completeness, requirement coverage, NFR targets, and architecture/design doc freshness. Self-sufficient — any LLM can run independently.
---

# Verify — Production Readiness Codex

**Self-sufficient.** Any LLM can run verify independently.

## Usage

- No args: verify current changes
- File path: verify specific feature
- `--all`: full project verification

## Checks

### 1. SPipe Tests

- For native provider overlays, use ordered repeated `--native-source PATH`
  roots with the canonical runner; bare `--native` is unsupported. Verify
  compiler/worker roots, receipt identity, and actual fixture output.
  `SIMPLE_LIB` does not select native providers. Follow
  `doc/07_guide/infra/testing/native_test_binary_workflow.md`; without an
  executable producer, authored native specs remain TEST_BLOCKED.

- Verify longest-prefix receipt coverage for every changed source path and
  reject MDSOC+ profiles for kernel or drivers.
SPipe is verified here, before release. Release consumes `STATUS: PASS`; it does
not create, rewrite, or weaken SPipe after verification.

- Every `it` block has real assertions (not `pass_todo`, not `expect(true).to_equal(true)`)
- Edge cases and error paths tested
- Every REQ-NNN has test coverage
- Required executable SPipe specs exist under `test/...`; generated/manual
  scenario docs exist under the mirrored `doc/06_spec/.../*_spec.md` path
- For changed specs, `simple spipe-docgen <spec> --output doc/06_spec --no-index`
  reports complete documentation with `0 stubs`; a generated manual marked as a
  stub is a FAIL even when the `.md` file exists.
- Scenario-oriented generated docs read as manuals: primary steps visible,
  inline/previous setup expanded, executable SPipe folded by default, detailed
  edge/matrix/stress/helper cases folded or skipped by policy.
- UI-facing specs include visible-state evidence when practical: TUI captures
  under `build/test-artifacts/<spec-relative-path>/`, GUI screenshots/goldens
  under `doc/06_spec/image/<spec-relative-path>/`, and embedded generated-doc
  metadata via `**Screenshots:**` or `**TUI Captures:**`
- Non-UI environmental specs include meaningful typed evidence when practical:
  API/protocol frames, command execution output, binary decode, text/logs, or
  artifacts attached to the relevant scenario step.
- Every BDD scenario has an executable or intentionally skipped SPipe `it` block with a concrete reason
- Stale, missing, placeholder, or requirement-disconnected SPipe is a FAIL
- Shared interface/manual helper names match the design/spec/manual references
- Placeholder helper definitions fail explicitly with `assert(false)` or
  `fail(...)`; silent no-op helpers are a FAIL
- For broad SPipe lanes, the recorded cooperative review plan is complete or
  explicitly `N/A`: lower-model sidecars such as Codex Spark, Claude Haiku, or
  Claude Sonnet were merged/reviewed when used, and the best available
  normal/highest-capability model accepted broad findings,
  generated-manual quality, coverage claims, exclusions, and done marks before
  PASS.

### 2. Implementation
- No stub functions (`pass_todo`, weak `pass_do_nothing(...)`, weak `pass_dn(...)`, weak `todo(...)`)
- No hardcoded returns without logic
- Error handling complete, no commented-out code

### 3. Feature Requirements
- Every REQ-NNN traced to source code
- Every BDD scenario has matching `it` block
- Any `doc/08_tracking/feature/feature_db.sdn` row with `status=done` fills
  `requirement`, `research`, `plan`, `architecture`, `design`, `system_spec`,
  `spec_doc`, `implementation`, `unit_tests`, `integration_tests`, and `guide`;
  confirm with `<runtime> lint doc/08_tracking/feature/feature_db.sdn`
- For debug-driven fixes, verify D0–D12 evidence: original evidence predates
  the fix; doctor proves real reachability; observation respects policy and
  perturbation budgets; `DebugServiceV1` owns mutable state and clients use
  `DebugSessionId`; every attach/probe/control/capture/cleanup has an
  exact-build `DebugReceiptV1`; temporary instrumentation is removed.
- Verify the System → Integration → Unit/property decision matches the failure
  boundary. A lower-level surrogate cannot replace the original external
  reproducer. FAIL if an unfaithful System or Integration reproducer is
  replaced by more tests instead of resuming evidence/boundary debugging;
  adjacent cases are valid only after both required reproducers are faithful.
- FAIL a bug fix without same-mechanism similar-scenario tests at System,
  Integration, and Unit levels, or without 100% branch coverage of every
  changed unit owner. FAIL when the fix, tests, coverage evidence, and bug
  receipt are split across later commits.
- Every resolved bug records provider input/output/cache-read/cache-create
  tokens or `unavailable`, a documented comparable cohort average, and ratio.
  Ratio `> 2.0` without a linked knowledge/skill/tool update is a FAIL; guessed
  or zero-filled unavailable usage is a FAIL. Verify that the receipt is
  persisted per bug in its sealed shard `doc/08_tracking/bug/db/<bug_id>.sdn`
  (never in frozen legacy `doc/08_tracking/bug/bug_db.sdn`), not merely printed
  or reported.

### 4. NFR
- **GUI / WM / Theme Verification Entrypoint**: Every Carbon or LLM GUI/theme/WM review MUST begin by reading `doc/07_guide/ui/gui_guide.md` and grading rendered Pure-Simple screenshots, animations, and SimpleOS/host WM captures against its 20-Point Mac-Comparison Rubric (`>= 9.0/10` and `>= macOS` per item). Primary GUI checks MUST run in Pure Simple (not Electron/Tauri backed; check Electron/Tauri compatibility only at the very end).
- Performance benchmarks exist
- GUI/MDI live evidence wrappers must fail when requested visual/event proof is
  unavailable, times out, or only proves artifact existence. Electron, Tauri
  mobile/iOS, hosted WM, QEMU/GTK WM, and pure WM proof must include non-dummy
  event routing plus semantic screenshot/pixel checks for rendered windows and
  taskbar/dock icon or label regions. Explicit skips may pass only when reported
  as skipped, not as live proof.
- GUI/web queue proof requires same-frame backend `device_readback`, a positive
  backend handle, and matching checksum. Runtime queue/drain receipts are
  necessary but not sufficient; runtime-only, synthetic-handle, upload-only, or
  CPU-mirror evidence is a FAIL.
- GUI/web/2D RenderDoc+Vulkan evidence must start from
  `scripts/setup/setup-gui-web-2d-vulkan-env.shs --check|--run|--renderdoc-simple|--renderdoc`
  on POSIX hosts or `scripts/setup/setup-gui-web-2d-vulkan-env.ps1 -Check` on
  Windows. Require host Vulkan readiness, Simple Vulkan/Engine2D readback or
  RenderDoc proof, original Chrome RenderDoc proof, Electron RenderDoc proof,
  and production GUI/web parity evidence. If Chrome or Electron logs show
  `angle=vulkan` unavailable, report
  `vulkan-angle-unavailable` and fail the Vulkan proof even when pixels render.
  `RDOC_RENDERDOC_HOOK_CHILDREN=0` and Chromium `--in-process-gpu` runs are
  diagnostic only unless they still produce valid browser GPU-process `.rdc`
  evidence with `RDOC` magic and prove Vulkan remains active.
- Metal/Vulkan/8K claims require matching evidence: native Metal raw readback
  on macOS, `metal-requires-macos` for Linux Metal, the Vulkan gate above for
  Vulkan, and a retained 8K row or explicit blocker in `doc/09_report` /
  `doc/10_metrics` for 8K performance.
- For `simple run` script-startup changes, require evidence from
  `test/02_integration/app/startup_argparse_mmap_perf_spec.spl` and confirm CLI
  argument scripts still avoid unnecessary compile/JIT startup unless
  `SIMPLE_EXECUTION_MODE` is explicitly set.
- Runtime facade boundary: new env reads or process calls in app leaf code
  or `src/lib/gc_async_mut` outside owner modules such as `app/io/*.spl` must
  use the stdlib/app/gc env/process facades, not local `rt_env_get`,
  `rt_process_run`, `rt_process_run_timeout`, `rt_process_spawn_async`,
  `rt_process_wait`, `rt_process_is_running`, `rt_process_is_alive`, or
  `rt_process_kill`
  declarations/calls.
  Check with `sh scripts/audit/direct-env-runtime-guard.shs --working` and
  `sh scripts/audit/direct-env-runtime-guard.shs --staged`.
- Security: input validation, no secrets
- Reliability: error handling paths
- Core/MCP regression gate for compiler/core/lib or MCP/LSP changes:
  - `<runtime> check src/compiler`
  - `<runtime> check src/lib`
  - `<runtime> check src/app/mcp`
  - `<runtime> check src/app/simple_lsp_mcp`
  - `SIMPLE_LIB=src <runtime> test test/02_integration/app/mcp_stdio_integration_spec.spl --mode=interpreter`
  - If npm packaging/release flow changed:
  - `<runtime> native-build --source src/compiler --source src/app --source src/lib --entry-closure --entry src/app/mcp/main.spl --strip --output build/bootstrap/mcp-package/simple_mcp_server`
  - `<runtime> native-build --source src/compiler --source src/app --source src/lib --entry-closure --entry src/app/simple_lsp_mcp/main.spl --strip --output build/bootstrap/mcp-package/simple_lsp_mcp_server`

### 5. Architecture & Design Docs
- `doc/04_architecture/` updated for new modules
- `doc/05_design/` updated for new features
- `doc/06_spec/` manual output reviewed for scenario quality when applicable
- Every final verification audits whether the lane changed `doc/07_guide`,
  generated/manual SPipe docs, or process skills, and fails stale or missing
  updates instead of deferring them to release cleanup.
- `find doc/06_spec -name '*_spec.spl' | wc -l` returns `0`; executable specs
  under `doc/06_spec` are a hard layout failure
- Workflow, tool-contract, evidence-wrapper, or verification-contract changes
  updated the matching `doc/07_guide`, `doc/06_spec`, `.codex/skills/`,
  `.agents/skills/`, `.claude/skills/`, `.claude/agents/spipe/`, and `.gemini/commands/`
  process docs before final verification
- Cooperative lower-model sidecar review, if required by the SPipe state or
  plan, is complete before final verification; otherwise the verifier records
  why the lane is narrow enough for `N/A`.
- Cross-references intact

## Report Format

```
[PASS] file:line — description
[FAIL] file:line — reason
[FAIL] doc/06_spec/03_system/app/feature/feature_spec.md — generated manual lacks readable scenario steps
[WARN] file:line — concern
```

## Pass Criteria

- Zero FAIL items
- WARN items reviewed
- STATUS: PASS before release
- Do not defer SPipe fixes or coverage updates to release
- Do not mark PASS when workflow/tooling changes left stale `doc/07_guide`,
  `doc/06_spec`, `.codex/skills/`, `.agents/skills/`, `.claude/skills/`,
  `.claude/agents/spipe/`, or `.gemini/commands/` instructions behind
- For `simple_context` or context-mode changes, verify the MCP/tooling guide,
  generated manuals, and skill/command docs mention any new `--sql`/`--db`
  behavior, embedded SQLite facade boundary, and explicit absence statuses.
  Run `scripts/check/check-llm-tooling-public-absence-rendering.shs`.
- Do not mark PASS for compiler/core/lib or MCP/LSP work unless the matching smoke checks passed
- For compiled feature work, verify the receipt described by
  `doc/07_guide/compiler/minimal_bootstrap_configuration_composition.md`.
  `Unknown` may cause the smallest conservative rebuild but never reuse; a full
  bootstrap without a typed reason is FAIL.
- Accept admitted Stage 2/3 evidence only for explicitly stage-scoped
  compiler/interpreter/loader criteria. Verify path/hash/stage/provenance,
  supported command, and isolated output/cache; reject Rust-seed fallback or
  promotion to Stage 4, general SPipe/docgen/test, release, or cross-host proof.

## SSpec maintenance verification

Run `simple sspec-maintain scan` once for changed SSpec/manual pairs. Blockers,
threshold failures, stale mirrors, placeholder scaffolds presented as passing,
or machine-output contamination fail verification. Review all seven scores and
REQ-to-test traceability. Confirm preview/apply and rollback evidence for
automatic changes. A suppression needs stable rule, owner, reason, and bounded
scope. Use the reviewed `--suppressions` file format
`RULE_ID|owner|reason|optional-fingerprint`; blockers cannot be suppressed.
Confirm `documentize` reused SPipe and preserved authored prose instead of
synthesizing missing facts. Confirm scaffold provenance and that unresolved
oracles still fail. Treat `spec-to-spipe` and compatibility `spec-to-sspec` as
planned command routing over the Phase 0 contracts, not an available production
CLI or two semantic importers.

## Tracking v2 Applicability, Root Component, Work Kind, Estimates & Closure Policy (§10)

- **Classify before closing:** Every tracked work item (`bug`, `todo`, `feature`, `task`) uses v2 side tables (`*_classification`, `*_scope_selectors`, `*_acceptance`, `*_effort`, `*_acceptance_receipts`, `*_disposition`, `*_blockers`) with primary table widths frozen (`bugs` 10, `todos` 11, `features` 27, `tasks` 7).
- **Root applicability & confidence:** Classify root `applicability` (`common`, `platform_specific`, `multi_platform`, `configuration_specific`, `environment_specific`, `not_applicable`, `unknown`) and `confidence` (`unreviewed`, `candidate`, `reviewed`). Never treat unreviewed or shared-looking file paths as `reviewed` `common`; `reviewed` `common` requires non-empty `review_ref` and `root_owner_ref`.
- **Root component & work kind:** Assign a canonical 18-family `component_id` (`<family>` or `<family>.<child>`) and 16-value `work_kind` orthogonal to tracker kind.
- **Honest minute estimates (`unknown` allowed):** Effort uses minute triples (`low_min`, `likely_min`, `high_min`) per `metric` (`active`, `machine`, `lead`, `actual_*`) and `state` (`unknown`, `estimated`, `measured`, `not_applicable`). Keep numeric fields empty when `state` is `unknown` or `not_applicable`; never fabricate placeholder numbers.
- **Common one-lane closure policy (§9):** Fix closure (`fixed`, `completed`, `verified`) requires `confidence=reviewed`, non-`unknown` applicability, `>= 1` acceptance criterion, zero `fail` receipts, and valid passing receipts (`source_sha`, `evidence_ref`, `executed_count > 0`, `environment_id` for execution policies). Reviewed `common` closes globally on one eligible passing lane (`allowed_common_global`) while keeping other-OS release qualification gates independent. See `doc/07_guide/infra/tracking/tracking_acceptance_policy.md`.

## Tracking DB Storage, Seals & Split-Repo Verification

- **Bug DB (`doc/08_tracking/bug/`):** FAIL if frozen legacy `doc/08_tracking/bug/bug_db.sdn` is edited, appended, or pruned. All mutable bug state lives in per-bug shards `doc/08_tracking/bug/db/<bug_id>.sdn`, each sealed by **exactly one** `*.xxh3_*.csm` sidecar (`sh scripts/check/reseal-sdn-crc32.shs doc/08_tracking/bug/db/<bug_id>.sdn`; overrides legacy `id` on load per `src/lib/nogc_sync_mut/database/bug.spl`; canonical totals load `bug_db.sdn` + shard overrides).
- **TODO & Feature DBs:** `doc/08_tracking/todo/todo_db.sdn` carries one `.xxh3_*.csm` sidecar (`reseal-sdn-crc32.shs`); `doc/08_tracking/feature/feature_db.sdn` uses the frozen 27-col `features` table + 8 `feature_*` v2 side tables (currently **no** `.csm` sidecar). FAIL any deletion or renumbering of numeric TODO IDs or feature IDs.
- **Root-cause ownership (§6) & split-repo transfers:** Compiler, toolchain, bootstrap seed, runtime, shared `src/lib/`, and `ormastes/simple`-owned P5 CI records stay in `ormastes/simple`; product-only items belong in their canonical satellite repo (`ormastes/simple-os`, `ormastes/simple-ide`, `ormastes/simple-browser`, `ormastes/simple-caret-suite`, `ormastes/simple-spostgre`, `ormastes/svllm`, `ormastes/simple-erp`, `ormastes/simple-payment`, `ormastes/simple-restaurant`, `ormastes/simple.nvim`). Split-repo transfers must use `simple tracking migrate-repo` (`doc/07_guide/infra/tracking/repo_split_db_migration.md`; receipt e.g. `doc/03_plan/infra/ecosystem_presentation/repo_split_db_migration_receipt_2026-12-22.sdn`), closing donor rows with `status=closed` + `*_disposition=superseded` + immutable 40-hex GitHub blob URL (`https://github.com/ormastes/<dest_repo>/blob/<40-hex-sha>/doc/08_tracking/...`, plus `external_system=github`, `external_id=<dest_repo>:<id>`, `external_url` on `feature_db.sdn`) and passing `scripts/check/{check-sdn-crc32-sealed.shs,check-sdn-row-shape.shs,check-tracking-db-unique-ids.shs,check-bug-close-evidence.shs,check-bug-status-consistency.shs}` and `scripts/check/bug-db-shard.shs check`.
