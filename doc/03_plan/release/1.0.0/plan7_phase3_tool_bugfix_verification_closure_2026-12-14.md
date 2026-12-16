# Simple 1.0.0 — Phase 3 tool bug-fix and verification closure plan

**Status:** Execution proposal, not a test completion report  
**Baseline:** `ormastes/simple`, `release/1.0.0`, commit `ea91105e8c775dd909b4145a092ae4eb544c715d` (2026-12-14 13:34 KST)  
**Goal:** Close legitimate bug and verification debt for the nine requested tools using a source-matched, admitted Phase 3 (P3) self-hosted compiler; reserve Phase 4 (P4) for genuinely final-artifact acceptance and difficult integration/optimization work.  
**Scope:** SCV, Simple Container, Simple Orchestrator, Caret Suite (not just Caret), Simple Browser, Simple compiler, interpreter, test runner and build runner.  
**Execution Baseline Refresh (`2026-12-14`, plan7):** `6e511674a830095891b1b1baa511b8525de878a4` (+26 commits over `ea91105e8c775dd909b4145a092ae4eb544c715d`: merged PRs `#17140`–`#17159` adding runtime ABI census TODO 1446, file-worker pool/HIR publication callback fixes, and `ord()`/char fixes).  
**Refreshed Native DB Counts at `6e511674a830`:**
- Merged bugs (`sh scripts/check/bug-db-shard.shs count`): **228 open** (`11 P1`, `69 P2`, `148 P3`), **10 blocked** (`3 P2`, `7 P3`), **627 verification_pending** (`1 Important`, `7 P0`, `179 P1`, `319 P2`, `119 P3` + `1 P1` & `1 P2` `fix-implemented-verification-pending`), **1 deferred** (`P1`). `Open bugs: 228 without active TODO: 0`.
- Canonical TODO DB (`doc/08_tracking/todo/todo_db.sdn`): **1,185 total** (`552 closed`, `350 open`, `264 blocked`, `16 in_progress`, `2 verification_pending`, `1 deferred`; `633` nonterminal).
**Active Campaign Scope & Multi-Agent Partition:**
- **Active in this campaign (L0–L7, L9):** SCV, Build Runner, Simple Container, Simple Orchestrator, Caret Suite, Simple Compiler, Interpreter, and Test Runner.
- **Excluded / Delegated to Parallel Agent (L8 — Simple Browser):** §4.6 and Appendix A.Browser are owned by the concurrent Browser agent (PR `#17148`, `work/browser-vulkan-beauty-agent-cli-plan-20261214`) and are retained here strictly for baseline provenance and cross-tool deduplication.
- **Original Master Plan Linkage:** Companion to [unresolved_todo_bug_resolution_plan_2026-12-11.md](unresolved_todo_bug_resolution_plan_2026-12-11.md) (`plan2`–`plan6`), executed per §9 acceptance policy ([tracking_acceptance_policy.md](../../../07_guide/infra/tracking/tracking_acceptance_policy.md)).

## 1. Scope and exit criteria

This is a **bug-fix and verification closure campaign**, not a new-feature roadmap, not a wholesale tool rewrite, and not a full-bootstrap project. Fix deficiencies necessary to resolve existing bugs or to execute their required qualification. Existing feature implementation TODOs are in scope only when they are linked to an unresolved bug, needed to restore an already-promised behavior, or necessary for a required verification. Link the dependency explicitly; do not silently absorb unrelated feature requests.

In scope:

- Open/fixing/blocked bugs, including P0–P3; verify repairs already landed and close only when evidence satisfies the original acceptance contract.
- Verification-related TODOs, including accidentally classified implementation, documentation, triage or unclassified items that in reality request execution/qualification.
- Bug-linked repair TODOs, obsolete/duplicate tracking entries and corrections needed for honest tracking.
- P3-native regression and per-tool builds on real or explicitly admitted target environments.
- Focused performance regressions when their original measurable bounds can be tested on P3 without changing the product requirement.

Out of scope:

- General feature implementation unrelated to the bug/verification debt, major architecture changes, speculative optimizations.
- Difficult whole-product performance, peak-memory, or storage/binary-size optimization requiring the P4 artifact, final release distribution or a long production workload.
- Replacing final P4 release qualification with seed-only, unit-only, hand-linked, or unrelated evidence.
- Treating unavailable hardware/hosts as a pass. They remain environment-blocked with exact owner/action.

**Campaign completion:** every scoped item has a reviewed classification and a disposition: verified fix/completion, valid non-fix terminal disposition, or narrowly documented residual requiring a specific external environment or final P4 artifact. A defect with a failing eligible repro remains a bug; a repair without a passing eligible receipt remains verification pending. Final release is a separate gate.

## 2. Baseline and measurement

The native merged bug DB is authoritative (`bugs` plus `bugs_active`, with per-ID shards applied). The branch audit reported 228 open, 10 blocked, and 622 verification-pending bugs, plus one deferred P1. TODO DB contained 1,184 records: 552 closed, 349 open, 264 blocked, 16 in progress, 2 verification_pending and 1 deferred. Of 632 remaining TODOs, 128 were explicitly verification, 261 implementation, 81 triage, 78 unclassified, 55 documentation and 29 performance. These global totals include components outside this campaign.

The following are **candidate associations, not reviewed ownership counts**. Shared bugs can belong to more than one tool; use exact IDs to deduplicate before patching. A TODO with a wrong category is not automatically an implementation task or out of scope.

| Tool | Open bugs | Blocked bugs | Bug verification pending | Explicit verification TODO | Of which blocked |
|---|---:|---:|---:|---:|---:|
| SCV | 2 | 1 | 14 | 1 | 1 |
| Container | 0 | 0 | 2 | 3 | 2 |
| Orchestrator | 0 | 0 | 3 | 9 | 9 |
| Caret Suite | 2 | 0 | 7 | 5 | 3 |
| Browser | 8 | 0 | 25 | 9 | 2 |
| Compiler | 70 | 4 | 304 | 44 | 23 |
| Interpreter | 11 | 2 | 71 | 12 | 8 |
| Test runner | 5 | 0 | 14 | 6 | 3 |
| Build runner / distributed-build integration | 0 | 0 | 2 | 0 | 0 |

No candidate tool with zero explicit verification TODOs should be assumed complete: inspect qualification wording, links, and missing regression cases. Build runner has several host/integration qualification TODOs currently categorized as triage or unclassified.

### Inventory refresh before execution

1. Fetch the current release branch and pin the new source SHA; record the delta from the baseline.
2. Run the repository's canonical commands:

   ```sh
   sh scripts/check/bug-db-shard.shs count
   sh scripts/check/bug-db-shard.shs merged > /tmp/simple-p3-merged-bugs.sdn
   sh scripts/check/check-open-bug-todos.shs
   ```

   Inspect the exit codes and command implementation. Do not edit the exported merged view.
3. Join merged bug IDs with TODO `issue`, current work claims, component ownership, scope selectors, acceptance criteria/receipts, relevant feature IDs and source/SSpec paths. Inspect each unresolved row; resolve duplicate records using the canonical owner and explicit cross-links. Do not reopen or close based on filenames alone.
4. Compare changed files and linked PRs since the previous verification. A merged patch is evidence of a source change, not proof of successful execution. If a source fix landed but DB state is still open, confirm the exact diff and regression before moving to verification pending.
5. Generate a unique `campaign_item` per bug or standalone TODO with primary owner and secondary affected tools. Freeze the initial inventory; append newly found defects separately so backlog reduction is observable.
6. Re-evaluate TODO classification: `verification`, repair/implementation for a defined bug, performance regression, genuine new feature (exclude), documentation-only, or triage. Candidate associations in Appendix A are a starting queue, not an authoritative set.

Suggested planning-only fields:

| Field | Meaning |
|---|---|
| kind + exact ID | Canonical existing tracker identity |
| primary owner / affected tools | One writer and explicit cross-component consumers |
| raw priority/status | Do not mutate severity as a scheduling convenience |
| work kind / applicability / confidence | Reviewed root scope and actual activity |
| linked bug / linked TODO / requirement / SSpec | Exact traceability links |
| required route | P3 focused native / P3 full app / specific platform / P4 artifact / external target |
| prerequisite | Exact missing artifact, host, dependency or operator action |
| evidence and decision | Receipt(s), reviewed disposition, source SHA |
| estimated active/machine/lead minutes | Real range where known; otherwise unknown |

## 3. P3 execution contract

### Gate P3-0 — admit the compiler, do not wait for P4 unnecessarily

Use the current release P3 compiler, built through the repository's supported Phase 3 procedure, not a mislabeled Rust seed or manually repackaged product. TODO 1235 is the existing grouped Phase 3 build/manual repro batch; coordinate with it rather than creating a competing bootstrap. Pin the source revision and all required libraries/runtime providers, compiler identity, build options, target triple, backend, execution mode, configuration, artifact digest and provenance. Verify a basic native hello, exit status/stdout, import/ABI/runtime smoke and actual native execution witness. Run negative controls that prove the harness detects a real failure and fails closed when the intended backend or test is absent.

Record `P3-ADMITTED` only after those gates pass. If a scoped lane cannot yet obtain a source-matched P3, continue static triage, fixture preparation and source repair; diagnostics from a retained seed may be useful but must be labeled diagnostic and never promoted as native P3 acceptance. A P3 compiler/library fix that affects the producer requires rebuilding/re-admitting the producer or a proven unaffected dependency set; no mixed-revision claims.

### Gate P3-1 — independent executable/test carrier

Compile the smallest valid closure of each regression/program/tool using the admitted P3 compiler and release-matched runtime. Use existing MDSOC module boundaries, shared libraries and conceptual interfaces; no duplicate test implementations simply to avoid the CLI.

- Prefer the existing SSpec and test runner once qualified. If a P4 umbrella command is missing, create or reuse a standalone native entry adapter invoking the **same production implementation**, original inputs and asserts. Authored fixtures and adapters do not substitute for execution.
- Verify exit code, exact outputs/observable state, case counts and negative controls; no success from a zero-case test.
- Prefer isolated per-tool builds with shared immutable artifacts and bounded workers. Do not duplicate the entire compiler closure for each test. Use approved build-runner or SCV reuse only after their own provenance gates pass.
- Tool command behavior can be qualified if P3 builds exactly the tool's production executable and dependencies. Do not claim the P4 umbrella CLI, distribution, or installer was tested unless it was.
- Native backend, JIT/interpreter, target OS/arch, GPU lane and external provider requirements stay distinct. A Linux CPU run does not prove Windows, Vulkan, or a remote service.
- Reuse unchanged P3 artifacts between independent workers. Rebuild affected closure when production code or dependencies change; retain source/artifact receipt.

### Gate P3-2 — tool-wide acceptance, then close items

Run focused original failing cases before fix where practicable, after-fix positive and negative cases, neighbor tests and component-owned unit/integration/system suites. Verify source/route identity and test coverage. If P3 produces an independently usable app, exercise real workflows against that app, not mock-only workflows. Retain receipts with exact source hash, tool/artifact digest, environment, backend/mode, fixtures, execution count and verdict.

### Gate P4 — narrow residual only

P4 remains for final combined CLI command dispatch and final product assembly/installation/runtime-provider acceptance, final cross-platform release suites, and hard performance/memory/storage budgets tied to the released binary or full workload. P4 remains mandatory when an existing criterion is intrinsically defined against that artifact. Scope reviews, not blanket search-and-replace, determine whether a prior P4 requirement is actually necessary. Independent external target/hardware prerequisites may be satisfied with P3 when its emitted binary is suitable and all other criteria match.

Reference: TODO 1238 (grouped P4 build, HIR telemetry, closure), 1223 (release-tip matrix and 59 qualification specs), and 1445 (receipt-bound P4 runtime providers and final symbol/link ownership). Preserve the independent release gates.

## 4. Parallel closure lanes

Run priority first (P0, then P1, P2, P3), with dependency-first exceptions justified in the manifest. Each lane handles existing bugs plus their verification and linked repair TODOs. Review root cause across shared libraries before assigning app-level fixes; prefer one root repair and regression, not one workaround per consumer.

| Lane | Owner responsibility | First deliverable | Dependency |
|---|---|---|---|
| L0 | P3 compiler admission and shared regression environment | Accepted producer + artifact manifest; focused native hello | Bootstrap 1235 |
| L1 | Compiler and native backend correctness | P0/P1 repro batch, frontend/HIR/MIR/codegen/linking fixes and native receipts | L0, cycle-aware compiler rebuild |
| L2 | Interpreter/JIT semantic correctness | Differential semantics and focused native/runtime receipts | L0, L1 on shared semantic/runtime defects |
| L3 | Test runner correctness and evidence production | Correct execution semantics, test DB and trace event receipts | L0; standalone harness until runner proven |
| L4 | SCV + Build Runner | Snapshot/inventory/receipt correctness and standalone build-runner qualification | L0; L1 on compiler-side bridge, L3 on test evidence |
| L5 | Container | Provider/lifecycle and platform qualification | L0; admitted target hosts |
| L6 | Orchestrator | Controller/host/worker and enrolled-host acceptance | L0; L5 and approved hosts on live provider lanes |
| L7 | Caret Suite | TUI/workbench/agent CLI/remote integration correctness | L0; L3, L6 for live distributed cases |
| L8 | Browser | Vulkan, rendering, script/event correctness and page compatibility regressions | L0; L1/L2 shared JS/compiler lane; GPU/host readiness |
| L9 | Tracking/closure QA | Current classification, evidence/receipt review, reconciled DB and residual report | All lanes; owner approvals |

Allow up to the hardware-supported number of concurrent verification lanes, not an arbitrary global worker count. Limit compiler and test runner processes by measured RSS, CPU and storage; use adaptive admission, isolated worktrees, shared read-only artifacts, separate test outputs and retained logs. Serialize changes to the same bug shard, TODO ID, receipt, root code ownership or artifact. Claim items through the existing bug/todo claim workflows; avoid overlapping agents repairing the same root cause. Reject new wrappers that bypass production dispatch or hide failures.

### 4.1 SCV — bug fixes and verification

**Observed candidates:** 3 unresolved bugs, 14 pending bug verification, 1 explicit verification TODO. Primary debt includes Windows cold inventory resource use and native SCV admission, plus compiler/build-runner receipt bridge. Cross-tool TODO 320, 437, 739, 941, 1439 and 1440 are useful starting points; exact ownership and status should be refreshed.

P3 execution:

1. Build SCV CLI and exercised compiler SCV integration from the release source; confirm state/inventory/semantic receipts are bound to the identical worktree revision.
2. Reproduce affected cold initialization, warm no-change inventory and one-file edit behavior. Capture file counts, bytes hashed, elapsed phase timings and peak process-tree RSS; test constrained local fixtures before expensive workloads.
3. Regress structural diff, hidden snapshots, edit/restore, workspace state, journal recovery and parallel modification/locking where relevant to the recorded bug. Check source and build generation mismatch is rejected.
4. Test native SCV receipt bridge with a real compiler/build-runner caller; keep mismatch test and positive generation receipt.
5. Run appropriate existing SCV gates, e.g. `check-scv-merge-corpus.shs`, `check-scv-restore-drills.shs`, `check-scv-inventory-resource-profile.shs`, `check-scv-snapshot-resource-profile.shs`. Inspect script prerequisites and supported flags.
6. Close correctness issues with P3 evidence, or the original measurable bug threshold if achieved. Split remaining hard/cold resource optimization only when explicit and preserve coverage.

**Done:** no unaddressed eligible SCV functional defect; every pending verification candidate classified and dispositioned. Native Windows or macOS evidence is required for platform-specific cases, and a full build perf gate remains independent.

### 4.2 Build Runner — bug fixes and verification

**Observed candidates:** 2 pending bugs across SCV/distributed-build integration, 0 explicitly classified verification TODOs; work is hidden in triage/qualification rows. Start with IDs 358, 359, 360, 364, 366, 370 plus the SCV semantic-validation receipt bridge bug.

P3 execution:

1. Build `src/app/buildrunner` with production entry/driver path; execute a real tiny multi-module graph and differential single-process vs separate runner cases. Confirm correct outputs, task graph, dependency ordering, incremental edit, failed compiler result and cancellation/cleanup.
2. Exercise trace/replay, SCV snapshot bridge, artifact identity and cache/reuse acceptance on fixtures actually used by the runner. Fail on stale snapshot, corrupt/mismatched receipt, missing dependency and duplicate/failed jobs; preserve exact exit status.
3. Test parallel scheduling, bounded resources and cancellation. Record worker count, wall time, memory and storage footprint (for evidence; do not redesign for unscoped hard optimizations).
4. Execute eligible local-only tests using P3. For the distributed-worker qualification, obtain two authorized Linux worker fixtures and genuine results; keep host-blocked where absent. Preserve Docker/provider dependencies for rows that really require them.
5. Verify build-runner correctness before giving it authority to produce closure receipts for other tools. Close related repair/validation TODOs independently of final P4 packaging.

### 4.3 Container — bug fixes and verification

**Observed candidates:** 2 pending bugs, 3 explicit verification TODOs, at least several mislabeled qualification rows. IDs 341–346, 358, 365, 368, 373–375, 490–491, 864–865, 869, 888, 1096 are an initial review set.

P3 execution:

1. Compile container library/provider and focused lifecycle entrypoints. Use an authorized local fixture, not privileged host modification, and observe actual create/start/wait/stop/destroy/recover with retained state and process receipts.
2. Verify Linux rootless runtime and chosen OCI provider on an admitted host. Observe correct exit, cancellation, cleanup, restart and recovery; check no leaked process, retained runtime state or unexpected allocation.
3. Test macOS, Windows, FreeBSD and SimpleOS only with corresponding admitted provider/environment; validate both correct supported capabilities and correct unsupported-route refusal.
4. For provider-specific source repair, add the original failing fixture and shared contract tests. Cross-check container/orchestrator adapter use rather than reimplementing provider logic.
5. Reclassify platform-qualified recipes as verification, avoid repeating generic qualification TODOs, and close reviewed common root fixes on an eligible route only. Mark absent host/privilege/provider as environment-blocked without calling it pass.

**Done:** all eligible lifecycle correctness bugs closed, provider-specific residuals identified by OS/provider and host owner. Final production scale/cross-platform product qualification remains separate.

### 4.4 Orchestrator — bug fixes and verification

**Observed candidates:** 3 pending bugs, 9 explicitly verification TODOs (all blocked); many additional verification tasks are categorized documentation. Start with IDs 455–459, 481–489, 492–495, 884, 938, 946, 1098.

P3 execution:

1. Compile controller, local host adapter, service/agent and CLI as needed using supported production entrypoints. Validate local smoke, state transition and controller/host request/receipt contract.
2. Execute `scripts/check/orchestrator_native_qualification_specs.txt` inventory by a source-matched harness that actually invokes production code. Old hand-packaged diagnostic results are not accepted.
3. Run authorized loopback and real enrolled host qualification with owner-provided server/host fixture. Prove identity policy, request/result provenance, task scheduling, cancellation, disconnect/reconnect/recovery and no premature result publication.
4. Verify container provider handoff and cleanup using actual adapter on admitted host. Verify failure paths and correct refusals without bypassing authority checks.
5. Split common local logic from genuine external enrollment/provider/platform requirements; execute the former under P3 immediately. Keep only precise owner-provisioned missing host/fixture or final-artifact checks blocked.

### 4.5 Caret Suite — bug fixes and verification

**Observed candidates:** 2 open bugs (Kimi CLI checked launch-plan caller; Windows SMUX send-text failure), 7 pending bugs, 5 explicit verification TODOs. Include Caret workbench, SMUX, agent switching and related suite integrations, not just Caret core. Initial IDs 41–43, 66, 450–454, 1152, 1224, 1280, 1283, 1310 and shared 487/1098.

P3 execution:

1. Build Caret CLI/TUI/workbench and SMUX carrier (where applicable) as production app artifacts. Use source-owned launch-plan caller and validated local agent fixture.
2. Regress checked Kimi/Kimi CLI pane lifecycle and real send-text/receive-output behavior; exercise agent switching and multi-agent independent sessions, reconnect, exit, cancellation and restored pane selection.
3. Verify process-running detection, EOF handling and stop semantics on source-matched carrier. Test Windows send-text in a Windows host; distinguish fake terminal fixture from live SMUX behavior.
4. Run applicable existing Caret trace/SSpec inventory and actual user-visible TUI/GUI flows: open/close panes, keyboard input, accessibility roles, high-DPI, and log/status/history behavior. Keep external agent/host/transcript qualification explicit when missing.
5. Reconcile missing Caret matrix targets and stale symbol-to-SSpec links (1280, 1283) with real code and executed evidence. Never close based on missing coverage marker alone. Do not claim all feature-completion requirements when scope is bug/verification.

### 4.6 Browser — bug fixes and verification

**Observed candidates:** 8 open P3-priority bugs, 25 pending verification bugs, 9 explicit verification TODOs. Initial TODO IDs 713, 715, 870, 1308, 1309, 1340, 1343, 1395 and 1396; expand exact linked IDs after refresh.

Key defect themes: Vulkan producer/lane unavailable, WebGPU JS/WASM timing near bound, GPU layout semantic/device boundary, incomplete layout/paint coverage, famous-site corpus performance, glass/backdrop blur, script-visible layout readback, non-Latin shaping/hinting. Original per-item acceptance remains authoritative.

P3 execution:

1. Produce a source-matched standalone browser executable with production Simple Web/layout/script/event/Engine2D paths. First verify software rendering; then build the declared Vulkan lane with required dependencies and execute on actual supported GPU. Record actual selected renderer/device witness; reject unintended software fallback in GPU-only tests.
2. Reproduce and fix original DOM/BOM/layout readback, layout/paint and event behavior. Execute exact regression scenarios including script-visible geometry, focus/hover, callback timing, scroll/input and ordinary browser navigation.
3. Verify JS/WASM and script event regressions with actual execution, side effects and outputs, not static parse-only. Run appropriate differential fixtures against reference behavior; keep unsupported APIs explicit. Separate API correctness from hard speed optimization.
4. Verify rendering regressions using screenshots / Draw IR and reference comparison at matching sizes, input/event sequence and font environment. Animation checks use observed start/middle/end or aligned frames for periodic animations; no credit for static-only pass on an animation criterion. Require relevant renderer coverage target where the bug specifies one.
5. Re-run original WebGPU timing spec and famous-site corpus under controlled P3 conditions against their recorded thresholds. If a functional bug is fixed but the full workload performance target remains open, split/reclassify with owner-reviewed criterion preservation; do not close the original performance bug without meeting its bound.
6. Select affected public-site/standard HTML-CSS-JS corpus regression from existing test plans. Broader top-country/top-site production scale, unrelated UI revamp and full optimization remain separate plans unless required by a tracked bug. Record external browser/site version and avoid confusing network failures with browser defects.
7. Inspect existing `check-browser-interaction.shs`, `check-simple-web-browser-conformance-contract.shs`, `check-simple-web-browser-docker-vulkan.shs`, `run-simple-browser-vulkan-cpu-chrome-compare.shs` for supported execution and inputs. Reuse them where the target route matches; do not assume wrapper success means a rendered test ran.

### 4.7 Compiler — bug fixes and verification

**Observed candidates:** 70 open, 4 blocked, 304 verification-pending bugs; 44 explicit verification TODOs. The large compiler batch has P0 pending fixes and P1 correctness/resource blockers. Start with grouped P3 TODO 1235, 1227–1234, relevant P1 defects and exact native backend reproductions.

1. Fix admitted-producer blockers first: file-worker error propagation, HIR/MIR malformed/absent values, type/ABI/ownership and codegen issues necessary to compile tools and tests. Keep actual diagnostics, not silent fallback.
2. Split compiler wave by frontend/parser, types/ownership, HIR, MIR, native backends/linker, and driver/loader. Use existing SSPEC/BDD and source owner mapping; cross-engine semantics test once against expected results, including negative fixtures.
3. Reproduce P1 native weak-stub, decoded HIR dictionaries, native index-store, and other current high-priority candidates on the affected compiler/runtime/target. Land minimal semantic fixes; verify native unit and integration fixtures with freshly admitted P3 proof.
4. Execute pending native fixtures from their canonical bug docs and exact test refs. Require valid result for the originally affected backend/configuration; include LLVM/Cranelift where required, other supported targets only with an admitted host. Do not treat a seed or interpreter pass as native backend acceptance.
5. For compiler library/runner performance-bound regressions, capture measured peak process-tree RSS and elapsed stage. A 6 GiB or 1 GB criterion retains its original threshold. If a source fix does not meet the original budget, keep that item open/blocked; deep full-artifact optimization is the explicit residual.
6. Rebuild P3 for affected compiler/runtime changes, run smoke and neighbor checks, and validate dependent tools again where artifact provenance changed.

### 4.8 Interpreter — bug fixes and verification

**Observed candidates:** 11 open, 2 blocked, 71 verification pending bugs; 12 explicit verification TODOs. Recent native/runtime witnesses include f32 literal rounding (TODO 1443), mutable scalar-reference copy-out, lambda defer, nested mutable receiver writeback, execution mode propagation and seed-vs-self-hosted distinctions.

1. Compile the production interpreter driver/runtime closure with admitted P3. Verify selected execution path (true interpreter rather than JIT/hybrid fallback). Compare exactly expected outputs, exceptions/exit and side effects for original fixtures.
2. Regress array/dict/optional values, call/closure capture/return, mutable copy-out and ownership semantics; integrate affected compiler backend lanes when acceptance calls for parity.
3. Test f32 rounding, explicit mutable parameter semantics and nested writes; run with affected artifact and register original regression. No language-semantics weakening to speed up verification.
4. Run original and near-neighbor SSpec tests with negative cases, parity mode witness, and bounded memory where original bug demands it. Focused timing can be checked with P3; defer only genuinely hard final-artifact optimization.
5. For Windows-specific linker/SFFI route, execute actual Windows environment. Mark source-only fixes verification pending until the target proof is retained.

### 4.9 Test Runner — bug fixes and verification

**Observed candidates:** 5 open, 14 pending verification bugs; 6 explicit verification TODOs. IDs 321, 931, 949, 1092–1094, 1255, 1294 and 789 are useful starting points. High priority: trace-case events refusal prevents valid TestDB evidence; runner process policy and coverage gate also need verification.

1. Build normal production test-runner entrypoint and minimal independent evidence harness with P3. Test argument parsing, selected mode/backend, exact case count and exit semantics.
2. Reproduce coverage-admission and trace-case event defects. Require successful and failing test records that bind worker bytes, source and effective configuration. Distinguish actual executed, skipped, timed out, not_run, failed and infrastructure error.
3. Run intentionally failing, empty, timeout and other negative-control fixtures to prove no fail-open path and correct diagnostics (including child process result/output collection).
4. Validate raw test ledger scalar/interner, stable-vs-volatile results, loaded-revision compare, concurrent publication, seals and recovery using existing source-owned DB logic. No overwriting shared result files from parallel lanes.
5. Verify default/explicit process limits and no-limits behavior on macOS, actual Windows runner completion/timeout cases, and supported Linux paths. Use `check-test-runner-cover-admission.shs` and affected specs after inspecting their prerequisites.
6. Replace the diagnostic harness with qualified runner-based receipts once the relevant test runner defect is fixed. Revalidate evidence produced during a faulty runner interval; no closure based on an unverified success status.

## 5. Tracking-DB closure workflow (required per ID)

Existing normative guide: `doc/07_guide/infra/tracking/tracking_acceptance_policy.md` (2026-12-13); design `doc/05_design/infra/tracking/tracking_db.md`; `doc/08_tracking/todo/README.md`. Follow the repository's current AGENTS/skills and tools. Existing tracking v2 APIs are the authority, not new ad-hoc database writers.

### Item state transitions

| Initial condition | Required action | Terminal/intermediate state |
|---|---|---|
| Open bug, reproducible | Claim; original repro; root cause repair; positive/negative regression | Closed only with accepted receipt; otherwise verification pending |
| Fix already implemented | Verify exact landed fix and original required behavior using appropriate P3 lane | Verified/closed if policy permits |
| Open or blocked verification TODO | Recheck prerequisite; remove false P4 dependency only after reviewed equivalent route; execute and retain receipts | Completed/closed if acceptance passes |
| Bug-linked repair TODO | Repair through same owner and test; evaluate TODO criteria separately | Completed only if its own requirements fulfilled |
| Triage / unclassified | Review actual work kind, scope, priority, owner, acceptance and blocker | Correct classification; do not close just because classified |
| Known duplicate, obsolete, invalid or superseded | Review exact evidence, link surviving work, transfer remaining criteria and obtain proper decision | Allowed non-fix terminal disposition, never counted as verified fix |
| Feature-only or deep optimization outside scope | Keep original record; document campaign exclusion and owner | Remains open/deferred as legitimately scoped |
| Genuine unavailable host, GPU, external fixture or final artifact | Record exact required route/host/owner/action | Blocked or verification_pending, never pass |

### §9 acceptance policy — no shortcut

- Before closure, classify applicability (`common`, `platform_specific`, `multi_platform`, `configuration_specific`, `environment_specific`, etc.), canonical component and work kind. Set confidence to `reviewed` only when scope reviewed. Unknown applicability cannot be fixed-closed. Reviewed common needs nonempty `review_ref` and `root_owner_ref`.
- At least one acceptance criterion is required. Keep original thresholds/semantics. Prefer `one_eligible` for reviewed common roots; use `all_required_routes` or specific selectors where required by applicability. A common fix passed on one eligible P3 environment can close globally if **no contradictory failure exists**. Independent platform release qualification is unaffected.
- Retain matching positive receipt with nonempty exact `source_sha` and evidence ref, actual execution count >0 and environment for execution criteria. Include artifact digest, stage P3, backend and mode; record fixture/output/assert counts and relevant tool revision. Zero-case, skip, stale, timeout, invalid and not_run are not acceptance.
- Any contradictory fail receipt prevents closure unless repaired or an explicitly reviewed scope split transfers residual acceptance to the appropriate surviving item. Re-test after source/scope drift. Split requirements only with preservation of residual obligations and links.
- A P3 receipt cannot pass a criterion selecting P4 unless owner review genuinely changes the criterion to an equivalent route, or the old condition was wrongful; leave required P4 artifact checks independent.
- Use existing tracking commands and helpers from the current release (inspect `simple tracking --help`, `tracking classify|estimate|acceptance|verify|close`, bug/todo claim tools, per-bug shard writers). Do not invent flags. If P4 CLI unavailable, qualify an equivalent P3-built tracking CLI/app carrier or queue a validated receipt for the canonical writer. Do not patch status tables by hand to avoid locking or seal verification. Keep original 10-column bug and 11-column TODO table shapes; side tables updated atomically with FileLock/.wal and .csm reseal.
- Each fix PR records exact IDs, tests, receipt/source, disposition, remaining conditions and related TODO/feature coverage. If a patch merges ahead of test evidence, record repair implemented with verification pending, not closed.
- Link both bug and TODO closure receipts; opening or closing one does not automatically prove the other. Every unresolved open bug needs active linked TODO coverage. Retain historical records.

Proposed evidence directory: `doc/10_metrics/tracking/p3_tool_closure/<source-short-sha>/<lane>/<item-id>/`. Store compact verified summaries/manifest in repo and large raw logs in approved artifact storage, with stable evidence refs and hashes. Use existing TestDB and SSpec evidence facilities, not a parallel tracker.

## 6. Execution waves and checkpoint delivery

| Wave | Work | Review / exit gate |
|---|---|---|
| W0 | Refresh branch, canonical inventory, triage work kinds, assign exact owners, admit P3 | Source SHA/artifact receipt; deduplicated in-scope IDs; real blockers |
| W1 | P0/P1 root repair, verify landed P0/P1 fixes; build compiler/test-runner core; focused native regressions | Each high-priority candidate terminal or exact residual; no hidden failure |
| W2 | P2/P3 bug fixes and pending verification parallel per tool; direct native app/SSpec | Per-item evidence and valid DB transitions; not just compilation |
| W3 | Run real per-tool integrated P3 builds and platform-specific eligible cases; browser GPU/SCV native/remote-host fixtures where available | Neighbor regressions, production flow, negative controls; missing hosts recorded |
| W4 | Reconcile all DB changes, recheck merged counts/links and actual commits; rerun impacted tests | Zero false closure, no duplicate active work, snapshot/delta report |
| W5 (separate P4 handoff) | Keep only final assembly, release matrix, hard optimization and artifact-specific acceptance | Explicit residual IDs, criterion, owning lane, measured blocker and route |

Do not wait for all W1 fixes before starting independently eligible W2/W3 lanes, but enforce compiler/test-runner/P3 admission prerequisites per case. Prioritize verified closures and high-impact dependency fixes. Use measured active, machine and lead time ranges only after profiling representative cases. Leave unknown estimates unknown; do not claim an ETA from item counts.

## 7. Monitoring, quality gates and definition of success

A daily report should contain per-tool and priority:
- Open/fixing/blocked bugs; verification pending; verified closed; non-fix dispositions, new/reopened.
- Verification TODOs (explicit and reclassified), linked repair TODOs, in progress, closed, actual external/P4 residual; unrelated new-feature backlog excluded.
- Number with reviewed scope, acceptance criteria, eligible receipt, exact owner; number awaiting host or P3 producer.
- Actual executed/passed/failed/timeout/not_run counts per route; source and artifact identity; P3 vs P4 residual.
- Baseline -> current deltas with additions/reopens/transfers separately. Deduplicate by exact ID; count shared component associations in separate view.
- Each remaining item has a next action; hard optimization survivors have original threshold and current measured result.

Run canonical repository checks after updates (confirm supported entry and flags first):
- `scripts/check/bug-db-shard.shs count` and merged export;
- `scripts/check/check-open-bug-todos.shs`;
- `scripts/check/check-tracking-db-unique-ids.shs`, `scripts/check/check-tracking-doc-registration.shs`, relevant table-shape, claim-consistency and seal checks;
- relevant agent/workflow checks required by AGENTS and CI. Check branch actually contains the status/receipt PR, not only a branch-local fix. No hand-modified status/backdated claims. Preserve traceability from bug/TODO -> code -> SSpec/testcase -> execution receipt -> reviewed closure.

**Exit criteria (campaign):** 100% of refreshed in-scope items assigned and reviewed; zero eligible unrepaired P0/P1 defects; every other eligible P2/P3 bug addressed, verified or explicitly retained with actual failing acceptance; 100% of eligible verification items executed (not merely scheduled), with terminal status only when accepted; no generic P4 blocker where a P3 carrier can satisfy the same criterion; all independent P4/final-artifact/hardware exceptions recorded with owner and exact reason. These are goals, not claims of current pass counts.

## 8. Sources and known limitations

Pinned source: https://github.com/ormastes/simple/tree/ea91105e8c775dd909b4145a092ae4eb544c715d

Key branch paths:

- `doc/08_tracking/bug/bug_db.sdn`, `doc/08_tracking/bug/db/`, `doc/08_tracking/todo/todo_db.sdn` and README guides.
- `doc/07_guide/infra/tracking/tracking_acceptance_policy.md`, `doc/05_design/infra/tracking/tracking_db.md`.
- `doc/03_plan/app/tools/scv_release_1_0_0_completion_master_plan_2026-11-29.md`, `doc/09_report/scv/scv_release_1_0_0_completion_2026-11-29.sdn`, `doc/09_report/scv/buildrunner_scv_cli_20261027.md`.
- `doc/03_plan/release/1.0.0/completion_a9_local_orchestrator_validation_2026-12-09.md`, `doc/09_report/simple_container_macos_benchmark_20261209.md`.
- `doc/03_plan/app/llm_caret/caret_suite_cu_verification_status.md`, `doc/03_plan/ui/web_browser/simple_browser_production_and_web_compatibility_plan_2026-12-08.md`.
- `doc/03_plan/infra/bootstrap/release_1_0_0_bootstrap_benchmark_handover_2026-12-10.md`, `doc/03_plan/compiler/perf/carbon_fiber_test_runner_interpreter_plan_2026-12-08.md`.

The baseline was a read-only repository and DB audit, not test execution with a real P3 compiler. Appendix associations are a deliberately broad inventory drawn from existing component metadata, paths, names, issue links and descriptions. They may include secondary dependencies or omit poorly tagged items; review and refresh before assigning ownership or changing statuses. A P3 artifact is an assumption for execution, not asserted available. This proposal performs no DB writes, claims, commits or actual bug resolution.

## Appendix A — exact-ID candidate queues from the baseline

This appendix is a reproducible planning index, not an accepted mapping, a work claim, or a closure list. App associations use source/component/ID/description references; the compiler has a broader compiler-root heuristic. Related tools can share the same ID. The union below deduplicates across tools; review primary ownership before assigning. Verification TODOs are picked via the recorded work kind, exact bug link, or qualification/reproduction language as a candidate for triage. The wording-based category may include legitimate optimization/feature tasks and is **not automatically in scope**. A current bug or TODO not mentioned here may still be in scope; refresh and reconcile exact criteria.

For compactness, each bug queue is grouped by disposition/priority; each TODO candidate has ID, status and recorded category. Verify existing paths and status at the new source SHA. Bug IDs can be looked up in merged DB/shard; TODO numeric IDs in canonical TODO DB.

### A. SCV

**Open/blocked: 3**

- P2 (3): `native_build_cold_init_admission_wall_386s_2026-11-07` (blocked), `windows_p4_scv_admission_compiler_import_rss_2026_11_30`, `windows_scv_inventory_cold_init_memory_2026-11-07`

**Verification-pending: 14**

- P1 (5): `BUG-SCV-BOOTSTRAP-COMPOSITION-SCOPE-20261011`, `bootstrap_scv_literal_brace_source_identity_2026_10_12`, `scv_chunk_publication_concurrent_reader_2026-10-05`, `seed_free_fn_byte_len_hijacks_text_byte_len_stage2_scv_cold_init_2026-11-28`, `stage3_scv_inventory_noncanonical_2026_09_20`
- P2 (6): `absolute_path_entry_asymmetry_native_build_and_test_2026-08-09`, `scv_conflict_v2_identity_ambiguous_reports_rename_delete_2026-12-12`, `scv_snapshot_recover_deletes_live_foreign_staging_2026_11_09`, `seed_interp_local_to_i64_unwrap_shifts_by_tag_2026_11_09`, `source_manifest_membership_unicode_byte_slice_2026_11_14`, `test_coverage_wrapper_native_build_refused_by_scv_admission_2026_10_19`
- P3 (3): `native_cache_misses_identical_second_build_2026-09-13`, `scv_receipt_bridge_module_surface_name_path_mismatch_2026_12_12`, `stage3_scv_inventory_noncanonical_and_stage2_struct_push_segv_2026-09-20`

**Other nonterminal: 0**


**TODO candidates for bug repair or verification:** 7 of 9 associated nonterminal TODOs; other records require review or are outside scope.

| TODO | Priority | Status | DB work kind | Selection basis | Task excerpt |
|---:|---|---|---|---|---|
| 320 | P0 | blocked | implementation | qualification wording | Qualify macOS jobs=8 below 1000000000 bytes: SCV scratch/cold-batch fixes reduced the focused compile to 421707776 bytes, but Phas |
| 1136 | P1 | blocked | triage | qualification wording | (r100-bootstrap-p2-p5) Complete R0-R5 of release_1_0_0_bootstrap_benchmark_handover_2026-12-10: reserve Windows host with frozen a |
| 739 | P1 | blocked | verification | recorded verification | (jit-loader-acceptance-runtime) Qualify a usable current self-hosted runtime and coherent bounded SCV reconciliation |
| 1271 | P2 | open | implementation | qualification wording | Restore bounded focused entry by default in both compile branches with explicit --whole-source opt-in. Test conflict with --entry- |
| 1439 | P2 | open | implementation | exact bug link | Profile immutable P4 cold source admission and compiler import parsing separately. Reach ABI assertions within the recorded 6 GiB  |
| 1440 | P2 | open | implementation | exact bug link | On deployed Stage 3 or Phase 4, measure Windows native-build cold inventory initialization and verify the compiler closure no long |
| 437 | P2 | in_progress | unclassified | exact bug link | First native object latency over 10 s on stage2 (121-364 s); re-measure with stage3; spec: first_object_latency_stage2_spec.spl; s |

### A. Container

**Open/blocked: 0**


**Verification-pending: 2**

- P1 (1): `native_sdn_empty_payload_owner_2026_10_11`
- P3 (1): `p3_cold_hir_unresolved_public_interfaces_2026-10-05`

**Other nonterminal: 0**


**TODO candidates for bug repair or verification:** 18 of 32 associated nonterminal TODOs; other records require review or are outside scope.

| TODO | Priority | Status | DB work kind | Selection basis | Task excerpt |
|---:|---|---|---|---|---|
| 1143 | P1 | open | implementation | qualification wording | P4 self-hosted compiler crashes with rejected invalid array handle before dereference -> SIGSEGV (exit 139) on ~190+ module closur |
| 341 | P1 | open | verification | recorded verification | Finish item 7 typed planning, P6 metrics, generic coverage, guarded explain output, and admitted pure-Simple acceptance evidence |
| 358 | P1 | blocked | triage | qualification wording | Qualify the local fixed Docker attach fixture with exact bytes and destroy evidence |
| 365 | P1 | blocked | triage | qualification wording | Qualify shared Simple Container providers on Windows Server Linux FreeBSD and macOS with SDN receipts |
| 368 | P1 | blocked | triage | qualification wording | Qualify Linux rootless Simple Container lifecycle with non-root Podman and real exit/destroy evidence |
| 373 | P1 | blocked | triage | qualification wording | Implement and qualify Windows Server HCS Simple Container lifecycle with selected client authority and real exit/destroy evidence |
| 374 | P1 | blocked | triage | qualification wording | Implement and qualify FreeBSD jail-backed Simple Container lifecycle with selected authority and real exit/destroy evidence |
| 490 | P1 | blocked | documentation | qualification wording | Native re-qualification of the Podman session smoke; owner container owner; prereq self-hosted CLI deployed by bootstrap; resume S |
| 491 | P1 | blocked | documentation | qualification wording | Native re-qualification of the Podman shared-API live spec; owner container owner (root); prereq self-hosted CLI deployed by boots |
| 1129 | P2 | open | implementation | qualification wording | Stage 2 compiler-test matrix at pinned 3bee356e703 (aarch64, sanctioned row-880 rerun 2026-12-08): compiler_cli_build fails on a H |
| 342 | P2 | blocked | triage | qualification wording | Qualify profile-switchable container semantics, target-matched feedback, and NFRs on macOS |
| 343 | P2 | blocked | triage | qualification wording | Qualify profile-switchable container semantics, target-matched feedback, and NFRs on Linux |
| 344 | P2 | blocked | triage | qualification wording | Qualify profile-switchable container semantics, target-matched feedback, and NFRs on Windows |
| 345 | P2 | blocked | triage | qualification wording | Qualify profile-switchable container semantics and target-matched feedback on FreeBSD |
| 346 | P2 | blocked | implementation | qualification wording | Qualify profile-switchable container semantics and feedback on SimpleOS and remaining supported targets |
| 481 | P2 | blocked | documentation | qualification wording | Re-check the generated /etc/simple/container profiles natively: enrolled_host_signed_fixture_gen writes machine-policy.sdn (V2 can |
| 888 | P2 | blocked | verification | recorded verification | Owner claude. Orchestrator/container spec status on the Rust seed (DIAGNOSTIC only, seed is not the product binary), probe 2026-12 |
| 947 | P2 | blocked | verification | recorded verification | B7-04 Linux fresh epoch admin acceptance: execute live administrator-provisioned Linux fresh-epoch admission and capability checks |

### A. Orchestrator

**Open/blocked: 0**


**Verification-pending: 3**

- P2 (3): `cross_target_link_no_runtime_2026_10_26`, `mir_cross_module_struct_field_default_error_2026-11-19`, `orchestrator_validators_require_slash_rooted_paths_windows_2026-12-12`

**Other nonterminal: 0**


**TODO candidates for bug repair or verification:** 25 of 30 associated nonterminal TODOs; other records require review or are outside scope.

| TODO | Priority | Status | DB work kind | Selection basis | Task excerpt |
|---:|---|---|---|---|---|
| 1143 | P1 | open | implementation | qualification wording | P4 self-hosted compiler crashes with rejected invalid array handle before dereference -> SIGSEGV (exit 139) on ~190+ module closur |
| 455 | P1 | blocked | unclassified | qualification wording | BLOCKED: execute every Simple Orchestrator spec; all are NOT_RUN because no full-CLI pure-Simple binary exists on this host. Resum |
| 488 | P1 | blocked | unclassified | qualification wording | Native re-qualification of the orchestrator spec list scripts/check/orchestrator_native_qualification_specs.txt; owner bootstrap o |
| 489 | P1 | blocked | documentation | qualification wording | Native re-qualification of the SSH loopback round trip; owner orchestrator verification; prereq self-hosted CLI deployed by bootst |
| 490 | P1 | blocked | documentation | qualification wording | Native re-qualification of the Podman session smoke; owner container owner; prereq self-hosted CLI deployed by bootstrap; resume S |
| 491 | P1 | blocked | documentation | qualification wording | Native re-qualification of the Podman shared-API live spec; owner container owner (root); prereq self-hosted CLI deployed by boots |
| 492 | P1 | blocked | documentation | qualification wording | Native re-qualification of the V6 pane-target release fix (#12055); owner orchestrator verification; prereq self-hosted CLI deploy |
| 493 | P1 | blocked | documentation | qualification wording | Native re-qualification of the enrolled-host system specs; owner Linux host operator (root) + bootstrap owner; prereq self-hosted  |
| 457 | P2 | blocked | verification | recorded verification | BLOCKED: live remote enrollment needs an owner-provided server, SSH account and expected host fingerprint; values go only in untra |
| 458 | P2 | blocked | verification | recorded verification | BLOCKED: operator key-policy enrollment of host_execute_associated_v3, host_agent_cancel_v4, helper-abandon, service-handoff-aband |
| 481 | P2 | blocked | documentation | qualification wording | Re-check the generated /etc/simple/container profiles natively: enrolled_host_signed_fixture_gen writes machine-policy.sdn (V2 can |
| 482 | P2 | blocked | documentation | qualification wording | Re-check the generated OpenSSH Ed25519 issuer/approver keys natively; owner orchestrator verification; prereq self-hosted CLI from |
| 483 | P2 | blocked | documentation | qualification wording | Re-check the generated authority-policy.sdn and installed dispatch root natively (installer now creates its files 0600 itself, ind |
| 484 | P2 | blocked | documentation | qualification wording | BLOCKED: confirm the computed provider identity (enrolled_fixture_engine_identity_v1) against the live podman observer, and produc |
| 485 | P2 | blocked | documentation | qualification wording | BLOCKED: generate signed V6 attach/invoke/detach requests and the route READY file from a live enrolled Host; owner orchestrator v |
| 487 | P2 | blocked | documentation | qualification wording | Re-check the generated Caret SSH inspect request natively and finish the round trip with a compiled peer; owner orchestrator verif |
| 494 | P2 | blocked | verification | recorded verification | BLOCKED: produce genuine Windows Controller/Host qualification fixtures (C:/SimpleQualification/controller-host-route-v3.sdn, cont |
| 495 | P2 | blocked | unclassified | qualification wording | BLOCKED: run-orchestrator-native-qualification.shs does not provide compiled llm_caret + simple_orchestrator acceptance inputs (SI |
| 884 | P2 | blocked | verification | recorded verification | Owner claude. Re-run the orchestrator rows 510, 485, 486, 487, 488, 489 and 194 on the P4 binary (spec list scripts/check/orchestr |
| 888 | P2 | blocked | verification | recorded verification | Owner claude. Orchestrator/container spec status on the Rust seed (DIAGNOSTIC only, seed is not the product binary), probe 2026-12 |
| 938 | P2 | blocked | verification | recorded verification | B8-03 Host agent installed v7 acceptance: execute live host persistent-service v7 + Podman/Windows execution qualification via tes |
| 946 | P2 | blocked | verification | recorded verification | B7-01 Server contexts SSH peer acceptance: execute live server contexts + authenticated SSH peer checks via test/03_system/check/s |
| 1098 | P3 | blocked | verification | recorded verification | HOST-BLOCKED, not PASS. caret_desktop_ssh_gateway_spec (CARET-01, CARET-02) stops at pending BLOCKED native Windows or macOS Caret |
| 459 | P3 | blocked | verification | recorded verification | BLOCKED: agent workspace close deferred by owner on 2026-11-19; resume on owner go after verifying the landed agent workspace v2 s |
| 973 | P3 | open | triage | qualification wording | Complete secure host identity storage qualification [priority untriaged] |

### A. Caret suite

**Open/blocked: 2**

- P2 (2): `caret_kimi_cli_pane_refused_no_checked_launch_plan_caller_2026-12-12`, `caret_workbench_e2e_seam2_send_text_fails_windows_2026_11_10`

**Verification-pending: 7**

- P1 (2): `caret_cs_host_provider_exports_2026_10_11`, `mcp_native_array_extend_2026_10_12`
- P2 (5): `caret_linux_podman_launch_no_session_record_2026-11-30`, `jit_caret_392_unregistered_externs_hybrid_splice_2026-11-13`, `llm_caret_http_attempt_timeout`, `llm_caret_native_closure_admission_2026-08-11`, `smux_owner_jit_file_read_empty_2026-11-04`

**Other nonterminal: 0**


**TODO candidates for bug repair or verification:** 10 of 18 associated nonterminal TODOs; other records require review or are outside scope.

| TODO | Priority | Status | DB work kind | Selection basis | Task excerpt |
|---:|---|---|---|---|---|
| 66 | P1 | blocked | unclassified | qualification wording | Run the Phase 4 full-CLI and Caret carrier verification with the exact source-matched candidate after Stage 4 admission; retain bi |
| 1152 | P2 | open | triage | exact bug link | [host: windows] run caret_workbench_e2e_spec on Windows and read the smux_send_text error text the spec now asserts on (PR #16028) |
| 1280 | P2 | open | verification | recorded verification | Reconcile 1156 missing Caret matrix targets with current source ownership. Verify actual implementations and required coverage bef |
| 1283 | P2 | open | verification | recorded verification | Reconcile stale Caret symbol traces and cover missing mappings. The release scan traced 1220 of 1497 symbols. |
| 1310 | P2 | open | implementation | exact bug link | Resolve the smux reset harness lookup for _svc and exercise the full pane lifecycle for kimi and kimi_cli with the intervening Cla |
| 487 | P2 | blocked | documentation | qualification wording | Re-check the generated Caret SSH inspect request natively and finish the round trip with a compiled peer; owner orchestrator verif |
| 495 | P2 | blocked | unclassified | qualification wording | BLOCKED: run-orchestrator-native-qualification.shs does not provide compiled llm_caret + simple_orchestrator acceptance inputs (SI |
| 888 | P2 | blocked | verification | recorded verification | Owner claude. Orchestrator/container spec status on the Rust seed (DIAGNOSTIC only, seed is not the product binary), probe 2026-12 |
| 1098 | P3 | blocked | verification | recorded verification | HOST-BLOCKED, not PASS. caret_desktop_ssh_gateway_spec (CARET-01, CARET-02) stops at pending BLOCKED native Windows or macOS Caret |
| 453 | P3 | blocked | verification | recorded verification | CU-020 Codex skill signal: verify codex_loaded_skill/codex_requested_skills payload shapes against a live Codex session transcript |

### A. Browser

**Open/blocked: 8**

- P3 (8): `browser_has_no_vulkan_render_lane_2026-08-15`, `browser_webgpu_js_wasm_spec_perf_2026-06-14`, `layout_gpu_semantic_device_boundary_2026-07-31`, `simple_web_html_layout_renderer_layout_paint_coverage_gap_2026-08-07`, `simple_web_layout_corpus_perf_2026-05-31`, `text_layout_noto_sans_sc_variable_blank_raster_2026_11_05`, `web_render_devanagari_latin_blue_zone_hint_2026-11-22`, `wm_scene_web_lane_layout_scrambled_2026-07-03`

**Verification-pending: 25**

- P1 (4): `gui_8k_native_renderer_artifact_build_timeout_2026-08-13`, `p3_v21_pop_option_and_array_repeat_global_lowering_2026-11-30`, `web_showcase_vector_font_evidence_style_budget_truncation_2026-08-01`, `wm_guest_css_var_unresolved_blocks_material_admission_2026-08-09`
- P2 (9): `browser_engine_css_contain_size_unimplemented_2026-08-08`, `freestanding_text_local_recompare_flips_material_admission_2026-08-10`, `js_engine_es2015_parser_gaps_2026-07-05`, `js_engine_no_dom_bom_globals_2026-07-11`, `simpleos_baremetal_backend_resolve_empty_override_rt_process_run_trap_2026-08-11`, `simpleos_simple_web_decode_string_fault_storm_2026-07-12`, `simpleos_wm_gate_provenance_reject_after_boot_chain_fixes_2026-08-04`, `web_render_negative_z_index_parsed_positive_2026-11-28`, `web_style_producer_4s_per_node_interpreted_lane_2026-07-29`
- P3 (12): `browser_renderer_linux_pre_exec_sandbox_gap_2026-07-28`, `web_css_package_authority_adapter_2026-07-27`, `web_render_button_device_label_width_skips_measure_cap_2026-11-28`, `web_render_button_huge_font_label_5px_low_2026-11-28`, `web_render_button_overflow_label_start_aligned_2026-11-29`, `web_render_class_translate_dropped_by_inline_insets_2026-11-29`, `web_render_em_height_on_huge_font_fills_viewport_2026-11-29`, `web_render_glyph_run_over_512_device_px_not_painted_2026-11-28`, `web_render_huge_font_caps_not_unified_and_tile_cost_2026-11-29`, `web_render_k1_lead_space_run_start_tie_2026-11-28`, `web_render_relative_percent_insets_resolved_as_px_2026-11-29`, `web_render_scale_origin_top_left_not_centre_2026-11-29`

**Other nonterminal: 0**


**TODO candidates for bug repair or verification:** 23 of 34 associated nonterminal TODOs; other records require review or are outside scope.

| TODO | Priority | Status | DB work kind | Selection basis | Task excerpt |
|---:|---|---|---|---|---|
| 504 | P1 | blocked | performance | qualification wording | BLOCKED: web render speed parity vs Chrome. Simple measures ~2.1 s/frame Vulkan and ~1.26 s cpu_simd at 900x760 (4K ~2.55 s Vulkan |
| 583 | P1 | blocked | documentation | qualification wording | PARTIAL (#13403): step budget exact (one tick per function entry and loop back-edge); deadline read every 16384 ticks, before and  |
| 1277 | P2 | open | verification | recorded verification | Scan census has zero exceptions. Investigate the 6811217-byte browser engine against its 68000-byte limit and missing pure_policy_ |
| 505 | P2 | blocked | verification | recorded verification | BLOCKED: Simple-side RenderDoc probe for the web/2d Vulkan lane (Electron and Chrome .rdc captures already land via #12929/#12951) |
| 506 | P2 | blocked | performance | exact bug link | BLOCKED: official 4K pixel differ (check-chrome-catalog-pixel-diff.shs at 3840x2160) takes over an hour per page in interpreter mo |
| 507 | P2 | blocked | performance | exact bug link | BLOCKED: 28 still-red assertions in gui_renderdoc_feature_coverage_status_spec.spl await owner decisions (trusted-runner admission |
| 706 | P2 | open | verification | recorded verification | Utility libraries in the Simple page: lodash loads and _.groupBy is right, but _.chunk returns undefined and _.camelCase yields '  |
| 707 | P2 | open | verification | recorded verification | Date libraries: dayjs is green (moved to sanity); moment load still fails reading '_abbr' (locale setup). Flip test/03_system/feat |
| 708 | P2 | open | verification | recorded verification | Templating: Mustache is green (moved to sanity, String.prototype.search added); Handlebars load calls Object.defineProperty(undefi |
| 709 | P2 | open | verification | recorded verification | UI libraries: React.createElement is green (moved to sanity); ReactDOM render untested; Preact render cannot find its mount node ( |
| 713 | P2 | open | verification | recorded verification | GUI-effects inventory in the Simple browser vs Chrome (CSS transitions/keyframes/transforms, :hover/:focus, details/dialog/tabs/ca |
| 870 | P2 | blocked | verification | recorded verification | Web renderer (Engine2D auto lane, software at all sizes) on non-Linux: no numbers exist. Probed 2026-12-04 from a Linux aarch64 ho |
| 1260 | P3 | open | implementation | exact bug link | Resolve 9 missing import sets including CUDA layout proof fields and safe file-backed block creation and restore the Postgres work |
| 1308 | P3 | open | implementation | exact bug link | Restore the Vulkan-enabled browser producer with the required rspirv 0.12 dependency and Engine2D GPU paint route. On a Vulkan dev |
| 1309 | P3 | open | performance | exact bug link | Measure the WebGPU JS/WASM system spec on a warmed self-hosted binary. Record elapsed time against its performance threshold and r |
| 1340 | P3 | open | implementation | exact bug link | Persist a Draw IR render-oracle verdict per HTML/CSS feature. Verify syntax-only fixtures receive no rendered credit, matching ren |
| 1343 | P3 | open | implementation | exact bug link | Expand GPU layout device slices and verify complex-script shaping at the semantic boundary. Run the WPT layout parity corpus on a  |
| 1395 | P3 | open | implementation | exact bug link | Add layout and paint tests for uncovered renderer branches and measure line coverage against the 90% target. |
| 1396 | P3 | open | performance | exact bug link | Profile famous_site_corpus_spec by site and phase. Reduce the 86-second run and verify the same corpus and layout assertions witho |
| 1421 | P3 | open | implementation | exact bug link | Verify Noto Sans SC variable-weight rasterization through runtime_font.c and GPU atlas upload. Check for nonblank glyph pixels at  |
| 1434 | P3 | open | implementation | exact bug link | Verify Devanagari glyph hinting against script-specific reference images and prevent the Latin blue-zone adjustment from changing  |
| 1441 | P3 | open | implementation | exact bug link | Verify WM backdrop blur on the rendered scene and isolate the host compositor timeout in wm_scene_css_render_perf_spec.spl. Captur |
| 710 | P3 | open | verification | recorded verification | Chart.js: Chart.register is green (class statics, moved to sanity); new Chart(canvas) bar chart still needs the canvas 2D context  |

### A. Interpreter

**Open/blocked: 13**

- P1 (1): `native_index_store_miscompile_rc71_2026-12-13`
- P2 (6): `kernel_table_mut_writeback_lost_through_nested_free_fn_2026-08-07`, `native_build_cold_init_admission_wall_386s_2026-11-07` (blocked), `pure_stage2_interpreter_f32_literal_rounding_2026-12-14`, `spec_child_processes_ignore_execution_mode_parity_specs_compare_jit_to_jit_2026_12_12`, `stage2_default_interpreter_primitive_mut_ref_copyout_2026-12-14`, `stage2_run_whole_compiler_closure_hir_rss_over_10g_2026-12-13`
- P3 (6): `compiler_lib_order_flakes_condvar_snapshot_discriminants_2026-12-13`, `native_jit_crypto_tls13_pbkdf2_no_extern_c_implementation`, `safety_checker_case_some_never_matches_checks_skipped_2026-08-31` (blocked), `string_interp_malformed_brace_warning_to_error_2026-11-09`, `unregistered_extern_silent_nil_2026-08-01`, `wsffi_backend_plugin_bridge_lld_link_subsystem_undefined_win_2026-12-13`

**Verification-pending: 71**

- P1 (12): `bare_assert_statement_vacuity_2026-08-02`, `duplicate_public_symbols_differing_return_types_jit_misdispatch_2026-08-09`, `enum_bare_name_collision_registry_2026-08-01`, `indexed_char_to_i64_silent_zero_family_2026-08-10`, `interpreter_index_store_leaves_unknown_value_rc71_2026-12-13`, `jit_class_mutation_drop_characterization_2026-07-04`, `module_name_shadows_function_parameter_2026-09-06`, `option_pattern_accepted_on_non_option_scrutinee_2026-07-27`, `primitive_receiver_trait_impl_dispatch_2026-08-07`, `selfhosted_stage4_interpreter_string_interpolation_broken_2026-07-30`, `stage2_dotq_presence_value_is_nil_sentinel_2026-11-03`, `test_runner_exports_interpreter_mode_to_child_jit_2026-12-01`
- P2 (43): `backend_interp_copyout_skips_call_computed_index_2026-12-13`, `backend_interp_me_struct_receiver_no_copy_back_2026-12-13`, `backend_interpreter_symbol_type_unresolved_monomorphize_2026-08-11`, `bool_typed_parameter_accepts_non_bool_and_jit_corrupts_it_2026-08-04`, `compiler_test_sweep_residuals_2026-08-16`, `editor_jit_run_route_blockers_2026-05-28`, `int_builtin_text_single_char_returns_char_code_jit_2026_11_07`, `interp_private_names_leak_across_modules_2026-11-05`, `interp_uint_mixed_int_arith_diverges_from_jit_2026-11-06`, `interpreter_bytes_u64_false_green_memory_2026-08-11`, `interpreter_eval_access_calls_drifted_duplicate_definitions_2026-08-11`, `interpreter_gc_root_scan_blowup_large_array_2026-07-25`, `jit_caret_392_unregistered_externs_hybrid_splice_2026-11-13`, `jit_lane_ignores_block_local_enum_statics_2026-12-04`, `jit_lowering_module_alias_and_panic_2026-07-02`, `jit_pattern_same_name_class_identity_unchecked_2026_11_27`, `jit_struct_assignment_aliases_not_copies_2026-08-10`, `mcp_stdio_interpreter_gate_exceeds_cpu_guard_2026-08-10`, `mem_infra_parity_specs_cranelift_arm_demotes_to_interpreter_2026-08-09`, `native_doctest_route_rejects_declaration_only_and_main_examples_2026-11-12`, `native_pattern_payload_text_interpolation_2026_10_31`, `optional_as_cast_yields_zero_2026_11_09`, `os_namespace_uninitialized_array_module_var_not_found_2026-08-02`, `prelude_builtins_rebindable_by_transitive_import_2026-08-10`, `pure_simple_interpreter_has_no_rt_vulkan_binding_2026-12-11`, `rt_process_is_running_lane_drift_non_child_pid_2026-11-26`, `seed_defer_skipped_on_question_mark_2026-11-30`, `seed_interp_call_root_shared_write_dropped_2026-11-07`, `seed_interp_ide_interaction_evidence_bool_value_field_2026-11-22`, `seed_interp_local_to_i64_unwrap_shifts_by_tag_2026_11_09`, `seed_interp_try_inside_ok_arg_no_early_return_2026-11-06`, `seed_interpreter_array_sort_by_missing_2026-11-04`, `seed_jit_lsu64_load_lowering_forces_interpreter_2026-07-22`, `seed_jit_u8_array_into_i64_array_param_reads_zero_2026-11-27`, `seed_nested_call_rfind_missing_2026-11-15`, `shim_init_keepalive_function_ptr_cast_breaks_interpreter_2026-08-06`, `smf_standalone_interp_fallback_functions_unavailable_2026-06-14`, `some_empty_text_presence_differs_interp_vs_jit_2026-11-06`, `stage2_interp_push_aliases_shared_array_2026-12-13`, `test_runner_drops_example_names_after_21_2026_11_10`, `test_single_spec_dir_mcdc_manifest_contract_panic_2026-11-07`, `text-split-limit-ignored`, `trace_seed_interp_refuses_owned_process_v3_2026-11-06`
- P3 (16): `BUG-NATIVE-F32-INTERP-WIDENED-DIGITS-20261209`, `BUG-NATIVE-F32-MIXED-ARITH-PRECISION-20261210`, `compiler_interpreter_integration_real_gaps_found_2026-09-06`, `cuda_interpreter_f64_compute_ops_sentinel_2026_11_26`, `dict_struct_key_identity_keyed_copied_key_misses_2026-09-13`, `image_wrapper_close_needs_live_handle_fixture_2026-08-07`, `interpreter_bare_module_const_assign_resolves_foreign_const_2026-11-30`, `interpreter_it_block_dict_index_assign_not_persisted_2026-10-25`, `iterator_collect_generic_restoration_2026-07-17`, `jit_set_literal_global_load_unresolved_2026-12-06`, `macro_emit_enum_in_function_clobbers_module_statics_2026-12-04`, `match_arm_enum_variants_not_scoped_2026-12-05`, `match_arm_rebound_pattern_binding_copies_back_2026-12-05`, `mem_guard_owner_attribution_trap_report_missing_2026-08-05`, `seed_per_call_env_rebuild_o_globals_regression_2026-08-21`, `stage3_phase2_surface_stall_after_huffman_46gb_2026-09-14`

**Other nonterminal: 0**


**TODO candidates for bug repair or verification:** 37 of 57 associated nonterminal TODOs; other records require review or are outside scope.

| TODO | Priority | Status | DB work kind | Selection basis | Task excerpt |
|---:|---|---|---|---|---|
| 1275 | P1 | open | verification | recorded verification | Run the conditional push and full Value result push fixtures with the affected Windows x86_64 MSVC rc.71 compiler. Record binary a |
| 1321 | P1 | open | implementation | exact bug link | Qualify one full Linux x86-64 Phase 4 CLI with check-env-runtime-abi.shs --binary, text_extern_abi_ptr_len_registry_spec in interp |
| 319 | P1 | blocked | verification | recorded verification | After Linux bootstrap succeeds, run canonical FreeBSD QEMU --full and verify the admitted Phase-2 compiler, interpreter, and loade |
| 504 | P1 | blocked | performance | qualification wording | BLOCKED: web render speed parity vs Chrome. Simple measures ~2.1 s/frame Vulkan and ~1.26 s cpu_simd at 900x760 (4K ~2.55 s Vulkan |
| 730 | P1 | blocked | unclassified | qualification wording | Qualify source JIT and interpreter on admitted Windows and Linux CLI; enforce strict native execution with engine witness and repo |
| 760 | P1 | open | verification | recorded verification | (remaining-interpreter-index) Qualify canonical function membership index and failed frontend recompile retention with actual hand |
| 791 | P1 | blocked | unclassified | qualification wording | (interp-jit-benchmark-qualification) Benchmark admitted interpreter, ExecIR, Fast/Optimized JIT, and AOT/loader receipts and wire  |
| 880 | P1 | blocked | verification | recorded verification | Resume Stage 3 from the admitted Stage 2 of pin e816c36e78f and close perf report section 6 items 1 and 4. Stage 2 is admitted and |
| 1204 | P2 | open | triage | qualification wording | Re-run the 32 Spy/sanitizer lane and legacy sanitizer/mem_tracker specs on a deployed pure-Simple CLI; current evidence is seed-ru |
| 1215 | P2 | open | unclassified | exact bug link | Run both RV64 OpenSBI guest boot SPipe cases with the self-hosted runner and record compiler revision and two passing cases coveri |
| 1229 | P2 | blocked | verification | recorded verification | Post-rebuild verification on Stage 2/3/4 producer: verify backend_interp_me_struct_receiver_no_copy_back_2026-12-13 (#16681) via t |
| 1230 | P2 | blocked | verification | recorded verification | Post-rebuild verification on Stage 3/4 producer: verify native_generic_class_fn_field_unresolved_signature_2026-12-11 via test/01_ |
| 1232 | P2 | blocked | verification | recorded verification | Post-rebuild verification on Stage 2/3/4 producer: verify stage2_interp_push_aliases_shared_array_2026-12-13 (#16697) via test/01_ |
| 1233 | P2 | blocked | verification | recorded verification | Post-rebuild verification on Stage 2/3/4 producer: verify backend_interp_copyout_skips_call_computed_index_2026-12-13 (#16686) via |
| 1250 | P2 | open | implementation | qualification wording | Profile full tracking close on a disposable copy of the 943522-byte TODO database with item 1248 open and both receipts. Compiler- |
| 1254 | P2 | open | implementation | qualification wording | Reduce interpreter continue in a match initializer inside a for loop. In the selected C import error arm var converted = match con |
| 1271 | P2 | open | implementation | qualification wording | Restore bounded focused entry by default in both compile branches with explicit --whole-source opt-in. Test conflict with --entry- |
| 1272 | P2 | open | implementation | qualification wording | Wire shard worker limits into parse and HIR admission alongside stricter host and cgroup limits. Verify low-memory mode and SIMPLE |
| 1279 | P2 | open | verification | recorded verification | Phase 5 passes after moving Lean export to app/gen_lean. Resolve interpreter lookup of MirLowering.new_for_target in enum_semantic |
| 1295 | P2 | open | verification | recorded verification | Run both nested-budget fixtures with a source-matched default Stage 2 interpreter. Require 6, 6, true, 0, false, 0 for prefix and  |
| 1297 | P2 | open | implementation | exact bug link | Verify the migrated f64 Option readers on a source-matched CLI with both runtime markers. Investigate the separate compiler-librar |
| 1320 | P2 | open | implementation | exact bug link | Deploy the self-hosted CLI behind bin/simple for the affected host. Record resolved binary identity and version and run an interpr |
| 1342 | P2 | open | implementation | exact bug link | Reproduce CpuKernelTable mutation through a nested free function on self.field. Restore interpreter writeback and verify the calle |
| 1404 | P2 | open | implementation | exact bug link | Measure the whole-compiler import spec on Stage 2 with the mutable receiver fix. Verify correct example outcomes within the record |
| 1443 | P2 | open | implementation | exact bug link | Run the recorded f32-rounding.spl on a rebuilt Stage 2 default interpreter. Require four true lines and exit zero. Record binary a |
| 506 | P2 | blocked | performance | exact bug link | BLOCKED: official 4K pixel differ (check-chrome-catalog-pixel-diff.shs at 3840x2160) takes over an hour per page in interpreter mo |
| 886 | P2 | blocked | verification | recorded verification | Owner claude. Native runs of #14444 (Optional interpolation renders Option::Some(v)/Option::None; d.get bare per owner decision 20 |
| 895 | P2 | open | implementation | exact bug link | SFFI authority census: drive sffi_hir_call_rows over the whole resolved tree (CLI/driver entry) and make interpreter, JIT, native, |
| 934 | P2 | blocked | verification | recorded verification | Rust seed gaps — per-item status 2026-12-07 (lane work/seed-gaps-934-20261206, verified on a seed rebuilt from the branch, x86_64- |
| 1313 | P3 | open | implementation | exact bug link | Isolate the remaining global-counter and timing races in the compiler library suite. Compare serial and eight-thread runs, diagnos |
| 1357 | P3 | open | implementation | exact bug link | Make native C rt_io_file operations raise on contract violations as decided by the owner. Compare invalid inputs with the interpre |
| 1359 | P3 | open | implementation | exact bug link | Complete the hosted native and JIT implementation inventory for TLS 1.3 and Ed25519 externs. Verify hosted calls against known vec |
| 1368 | P3 | open | performance | exact bug link | Provide in-process CPU timing for interpreter performance ratios. Compare component scaling and loop fixtures under host contentio |
| 1419 | P3 | open | implementation | exact bug link | Migrate malformed literal braces across the corpus and measure remaining W-STR-BRACE-001 diagnostics before promoting the warning  |
| 1420 | P3 | open | implementation | exact bug link | Verify struct and class parameter mutations against the documented semantics across interpreter and native execution, including ab |
| 1428 | P3 | open | implementation | exact bug link | Verify native weak-stub cases C1 through C3 and the three remaining legacy externs. Require unregistered calls to produce an error |
| 1442 | P3 | open | implementation | exact bug link | Add the CU-015 executable SSpec counterpart to the passing clang-cl WSFFI plugin bridge test. Verify real fixture linking and cano |

### A. Test runner

**Open/blocked: 5**

- P1 (2): `native_decoded_hir_functions_dict_listed_key_reads_absent_2026-12-12`, `trace_case_events_mode_unconditionally_refused_blocks_bug_closure_2026_12_12`
- P2 (3): `native_backend_spec_compile_killed_wall_timeout_macos_2026-10-30`, `native_build_file_worker_second_owner_exit1_empty_stderr_2026_12_11`, `system_cover_gate_reports_791_legacy_feature_specs_as_failures_2026-08-04`

**Verification-pending: 14**

- P1 (4): `entry_closure_substring_policy_probe_misdetect_selfhosted_2026-11-13`, `release_stage1_native_build_worker_sigsegv_2026_10_20`, `test_runner_exports_interpreter_mode_to_child_jit_2026-12-01`, `test_runner_ulimit_caps_unusable_on_macos_2026-09-05`
- P2 (8): `array_contains_highword_i64_identity_2026_11_30`, `native_doctest_route_rejects_declaration_only_and_main_examples_2026-11-12`, `native_test_wrapper_filename_name_max_2026_11_08`, `test_coverage_wrapper_native_build_refused_by_scv_admission_2026_10_19`, `test_invocation_fixed_setup_cost_caps_every_sweep_2026-08-17`, `test_runner_drops_example_names_after_21_2026_11_10`, `test_runner_native_producer_failure_reported_as_exit_minus_one_empty_output_2026-11-12`, `test_single_spec_dir_mcdc_manifest_contract_panic_2026-11-07`
- P3 (2): `macos_test_runner_blocked_inline_unsafe_and_wrong_deploy_slot_2026-08-31`, `nvme_gen_spec_exceeds_runner_budget_after_rescoring_2026-09-01`

**Other nonterminal: 0**


**TODO candidates for bug repair or verification:** 14 of 21 associated nonterminal TODOs; other records require review or are outside scope.

| TODO | Priority | Status | DB work kind | Selection basis | Task excerpt |
|---:|---|---|---|---|---|
| 1136 | P1 | blocked | triage | qualification wording | (r100-bootstrap-p2-p5) Complete R0-R5 of release_1_0_0_bootstrap_benchmark_handover_2026-12-10: reserve Windows host with frozen a |
| 1255 | P1 | open | implementation | exact bug link | Bind trace execution to frozen worker bytes, source and effective configuration. Verify with distinct failing and passing TestDB r |
| 1268 | P1 | open | verification | recorded verification | Run the decoded HIR projection spec with rebuilt Stage 2 and capture a warm test_runner_new file-worker import. Require decoded_bo |
| 321 | P1 | blocked | verification | recorded verification | Verify macOS default and explicit max-procs policy plus safe-mode no-limits with source-matched Phase 2 full CLI and test runner |
| 929 | P1 | blocked | unclassified | qualification wording | Real Windows P2->P3->P4 build with main.spl entry (llvm-mingw UCRT, LLVM backend): produce bin/release/<triple>/simple(.exe) plus  |
| 931 | P1 | blocked | verification | recorded verification | Windows full test sweep rerun on the new P4 binary: zero SHARED-SCHEDULER-FAILED and OWNED-COMPLETION-MISSING cascades, every rema |
| 1129 | P2 | open | implementation | qualification wording | Stage 2 compiler-test matrix at pinned 3bee356e703 (aarch64, sanctioned row-880 rerun 2026-12-08): compiler_cli_build fails on a H |
| 1157 | P2 | open | verification | recorded verification | [host: macos] re-run test_runner_native_backend_spec on macOS for the original wall-timeout acceptance; Linux aarch64 fails differ |
| 1294 | P2 | open | verification | recorded verification | Run scripts/check/check-test-runner-cover-admission.shs on a source-matched CLI. Verify mixed, clean, rejected and failing selecti |
| 1352 | P2 | open | implementation | exact bug link | After correcting MIR enum name resolution in platform.config and platform.convert, run a cold two-owner Stage 2 Cranelift build. V |
| 949 | P2 | blocked | verification | recorded verification | p3_entry_groups_contract_spec exceeds the 930 s outer bound on slow Windows hosts (runner reports timeout=1, not an assertion fail |
| 1345 | P3 | open | implementation | exact bug link | Cache the compiled test_runner_single worker across light daemon requests on a host with a deployed CLI and strace. Verify idle op |
| 1399 | P3 | open | implementation | exact bug link | Measure cold and warm single-spec wall time with and without the session daemon. Separate lint, routing and execution costs before |
| 1427 | P3 | open | implementation | exact bug link | Reproduce the six fast failures and profile the 22 slow unit specs separately. Restore excluded cases as they pass within the reco |

### A. Build runner

**Open/blocked: 0**


**Verification-pending: 2**

- P1 (1): `dist_build_issued_root_authority_2026-09-27`
- P3 (1): `scv_receipt_bridge_module_surface_name_path_mismatch_2026_12_12`

**Other nonterminal: 0**


**TODO candidates for bug repair or verification:** 5 of 8 associated nonterminal TODOs; other records require review or are outside scope.

| TODO | Priority | Status | DB work kind | Selection basis | Task excerpt |
|---:|---|---|---|---|---|
| 358 | P1 | blocked | triage | qualification wording | Qualify the local fixed Docker attach fixture with exact bytes and destroy evidence |
| 360 | P1 | blocked | unclassified | qualification wording | Build and qualify raw-sample N2 hook pre-push and warm-preflight benchmarks |
| 364 | P1 | blocked | triage | qualification wording | Continue distributed-build host qualification from a clean Linux checkout with two scoped workers |
| 366 | P1 | blocked | triage | qualification wording | Integrate and qualify parallel graph wave dispatch on two Linux workers |
| 370 | P1 | in_progress | unclassified | qualification wording | Qualify streamed prepared upload and peak memory under parallel admission |

### A. Compiler

**Open/blocked: 74**

- P1 (7): `library_unit_activation_spec_exceeds_6gib_2026-12-12`, `msvc_multidrive_retention_loses_stage2_evidence_2026_11_30`, `native_build_fabricates_weak_stub_for_unimplemented_extern_2026-08-18`, `native_decoded_hir_functions_dict_listed_key_reads_absent_2026-12-12`, `native_index_store_miscompile_rc71_2026-12-13`, `stage2_empty_list_read_as_absent_option_2026-12-12`, `windows_production_dynamic_backend_provider_incomplete_2026-10-05`
- P2 (26): `c_parser_library_specced_but_never_implemented_2026-08-04`, `char_condition_type_check_staged_2026-11-03`, `char_literal_lexer_switch_staged_2026-11-03`, `cross_clang_codegen_broken_2026-07-06`, `failed_to_load_imported_types_is_only_a_warning_2026-08-07`, `flat_pool_reader_mir_lowering_spec_slow_2026-11-12`, `iterator_protocol_traits_missing_from_src_lib_2026_12_11`, `jit_sandbox_native_windows_fault_guard_stub_aborts_test_process_2026-12-13`, `native_aot_mutex_optional_scalar_payload_2026-12-13`, `native_build_cold_init_admission_wall_386s_2026-11-07` (blocked), `native_build_coordinator_silent_death_before_link_windows_2026-12-14`, `native_build_file_worker_second_owner_exit1_empty_stderr_2026_12_11`, `option_binding_passed_to_nonoptional_param_accepted_2026-12-13`, `pure_hosted_llvm_typed_nullary_closure_requires_c_pool_abi_2026-12-13`, `pure_llvm_archive_provider_redeclares_local_symbols_2026-12-13`, `rc74_spk_runtime_missing_spl_cranelift_new_aot_module_config_v2_2026_12_12`, `resource_decl_and_sffi_attribute_not_parsed_2026-08-07`, `seed_array_option_local_memory_growth_2026-12-11`, `simple_check_diagnostics_contract_raw_parser_error_not_stable_format_2026-07-20`, `simpleos_in_guest_toolchain_execution`, `simpleos_ssp_codegen_feature_lag_2026-06-28`, `simpleos_toolchain_deployment_desktop_boot_blockers_2026-08-14`, `stage2_run_whole_compiler_closure_hir_rss_over_10g_2026-12-13`, `text_index_char_int_context_warning_to_error_2026-11-03` (blocked), `vacuous_spec_corpus_census_and_inert_assertion_forms_2026-08-02`, `windows_llvm_activation_msvc_clang_shadows_llvm_mingw_i686_2026-11-22`
- P3 (41): `bin_simple_is_seed_aarch64_stage3_blocked_2026-09-04`, `boot_layout_a9_board_blocked_2026-09-19`, `check_gates_remaining_red_2026-09-02`, `compiler_lib_order_flakes_condvar_snapshot_discriminants_2026-12-13`, `compiler_semantic_cache_weakness_audit_2026-09-01`, `gate_oracle_soundness_census_2026-08-11`, `hir_worker_12gb_rss_and_silent_kb_override_2026-12-13`, `leak_check_source_hir_spec_timeout_900s_2026_12_12`, `linux_riscv32_hosted_unsupported_2026-11-20`, `module_loader_project_import_outside_project_cwd_root_fails_win_2026-12-13`, `module_resolver_test_single_file_mode_assert_fails_win_2026-12-13`, `native_build_fixed_cost_floor_hides_incrementality_2026-08-08`, `native_build_interpreted_worker_rss_blowup_2026-08-18`, `native_build_per_file_driver_overhead_2026-08-21`, `native_build_tiny_probe_compile_hang_900s_2026-12-13`, `native_erased_by_name_method_dispatch_absent_2026-08-18`, `native_jit_crypto_tls13_pbkdf2_no_extern_c_implementation`, `notebook_cuda_exec_jit_lane_not_implemented_2026-08-08`, `optional_scalar_unwrap_returns_box_address_baremetal_2026-08-31`, `pipeline_execution_native_tests_missing_win_runtime_bundle_2026-12-13`, `pipeline_execution_single_file_project_hint_temp_sources_fails_win_2026-12-13`, `private_import_visibility_remainder_1312_pairs_2026-11-13`, `seed_2bf12145_compiler_spec_cpu_regression_2026-12-12`, `seed_init_order_span_not_found_2026-12-11`, `semantic_live_execution_r100_scope_generation_mismatch_2026_12_12`, `simple_compiler_lib_test_build_memory_2026-12-11`, `simpleos_stage3_native_ast_mode_cache_segfault_2026-08-20`, `simpleos_target_struct_receiver_valid_missing_2026-08-11`, `spipe005_residual_assertion_free_examples_2026-08-01`, `stage3_driver_hir_lowering_spins_after_parse_fix_2026-09-21`, `stage3_f030_final_parse_marker_rss_growth_2026-08-08`, `stage3_mir_runtime_error_trace_segv_2026-08-15`, `stage3_mir_values_equal_segv_after_full_hir_2026-08-25`, `stage3_no_gc_parse_hir_retention_2026-08-25`, `stage3_surface_freeze_segv_blocks_mcdc_rt_hal_verification_2026-08-25`, `stage3_worker_reaped_silently_in_hir_typecheck_2026-09-05`, `stage4_full_cli_unlinkable_579_unresolved_runtime_symbols_2026-09-01`, `std_suite_failures_are_unbuilt_features_2026-09-20`, `t15_hir_forward_decl_target_pass_does_not_exist_2026-08-07` (blocked), `web_draw_ir_8k_frame_switch_native_build_timeout_2026-08-11`, `windows_mcp_native_build_blocked_at_hir_entry_2026-09-01` (blocked)

**Verification-pending: 304**

- P0 (5): `stage2_struct_field_offset_model_mismatch_oob_read_2026-08-30`, `stage3_bootstrap_closure_mir_lowering_retention_2026_10_20`, `stage3_current_source_hir_rss_termination_2026_08_14`, `stage3_hir_contract_model_partial_integration_2026_08_14`, `stage3_macos_full_graph_hir_sigsegv_2026_09_21`
- P1 (113): `BUG-MIR-ENUM-FIELD-RECEIVER-20261010`, `BUG-MODULE-STATIC-REGISTER-ARRAY-INFERENCE-20261011`, `BUG-UI-PROVIDER-ROOT-ROUTING-20261012`, `BUG-WIN-HIR-WORKER-DIAGNOSTICS-20261010`, `atomic_write_tagged_text_abi_2026_10_12`, `bare_assert_statement_vacuity_2026-08-02`, `bare_enum_pattern_binding_in_compiler_2026_10_14`, `baremetal_entry_closure_class_instantiation_fault_2026-07-06`, `bootstrap_intensive_acceptance_harness_fabricated_evidence_2026-12-01`, `bootstrap_stage2_backend_object_path_status_2026_09_08`, `build11_stage3_compile_context_corruption_2026-08-14`, `bytespan_starts_with_dropped_from_kernel_closure_weak_nil_stub_2026-07-28`, `cache_authority_fixture_roots_nonportable_2026_12_01`, `char_from_code_c0_bootstrap_escape_cycle_2026_11_14`, `cli_closure_required_field_init_omitted_2026-12-12`, `cold_hir_diagnostic_helper_closure_2026_10_11`, `compile_target_profile_optimization_coupling_2026_11_14`, `core_c_archive_failure_diagnostics_2026_10_12`, `core_codegen_explicit_type_args_on_concrete_sffi_helper_2026-12-12`, `cranelift_direct_string_constant_null_pointer_2026-07-12`, `cranelift_narrow_negation_zero_width_2026-11-06`, `entry_closure_substring_policy_probe_misdetect_selfhosted_2026-11-13`, `enum_bare_name_collision_registry_2026-08-01`, `full_cli_hir_attr_required_uninit_imported_struct_constructions_2026-12-12`, `full_cli_phase3_root_process_exceeds_50g_during_hir_readoption_2026-11-22`, `hir_imported_generic_owner_method_scope_2026_10_12`, `hir_lambda_param_hint_outlives_module_scope_2026-11-14`, `hir_phase_rss_slope_retained_bodies_2026-11-19`, `hir_semantic_pass_scope_dangling_hirtype_2026-11-24`, `hir_worker_prologue_exceeds_internal_timeout_2026-11-20`, `impl_to_free_fn_refactor_family_still_incomplete_2026-08-08`, `interpret_compiler_diagnostics_pollute_program_stdout_2026_11_30`, `item5_phase3_early_mir_crash_2026_10_14`, `jit_array_element_i64_storage_truncation_2026-08-17`, `jit_class_mutation_drop_characterization_2026-07-04`, `jit_if_expression_array_aliases_source_2026-12-01`, `leak_check_missing_canonical_provider_imports_2026_10_12`, `llvm_constants_lost_ret_zero_2026_08_01`, `llvm_import_path_mangling_os_prefix_mismatch_2026-06-15`, `llvm_plugin_pipeline_optional_raw_cast_2026-11-09`, `macos_bootstrap_capsule_duplicate_native_all_exports_2026_10_12`, `mir_chained_named_receiver_owner_2026_10_10`, `mir_dict_read_bare_struct_provenance_2026-11-07`, `mir_enum_payload_inline_none_lowered_as_nil_2026-11-10`, `mir_if_val_trait_cast_exists_unit_slot_2026-11-10`, `mir_transform_enum_provenance_loss_2026-11-14`, `named_default_tail_argument_misbind_2026_11_14`, `native_build_collect_diagnostics_quadratic_hang_2026-11-13`, `native_build_reports_success_for_functionless_artifact_2026-08-10`, `native_build_shard_estimate_exceeds_budget_unbounded_fallback_2026-11-09`, `native_const_type_void_unit_tail_if_join_2026-11-13`, `native_const_type_void_untyped_if_match_value_join_2026-12-03`, `native_dictionary_array_value_erasure_2026-10-05`, `native_metadata_only_class_objectless_2026_11_07`, `native_optional_struct_pointer_nil_2026_10_11`, `optional_array_ifval_type_and_nil_constant_2026_10_12`, `p3_v21_pop_option_and_array_repeat_global_lowering_2026-11-30`, `p3a_k1_composition_symbols_keep_composition_path_prefix_2026-11-30`, `package_sibling_callable_displaces_explicit_import_2026-12-12`, `parser_cli_float_lit_f64_into_text_param_2026-11-06`, `per_file_lane_unit_mir_physical_ownership_missing_hir_2026-11-12`, `phase1_test_monitor_session_escape_2026_10_05`, `phase2_candidate_native_smokes_access_violation_2026_11_02`, `phase2_matrix_hir_cache_decode_refusal_missing_module_surface_2026-11-12`, `primitive_receiver_trait_impl_dispatch_2026-08-07`, `profile_hir_workers_darwin_only_linux_lacks_process_group_retire_2026-11-12`, `pure_simple_parser_mut_pattern_paren_lambda_divergence_2026-12-09`, `rc_graph_tagged_text_extern_abi_2026_11_15`, `release_linux_seed_link_undefined_process_bridge_symbols_2026_11_08`, `result_bool_array_unwrap_payload_rejected_2026-10-05`, `runtime_value_get_type_pattern_arity_2026_11_14`, `s3_parse_selected_result_freed_by_transient_scope_2026-11-02`, `s3_selfbuild_stale_surface_index_impls_backend_2026-11-07`, `seed_any_float_array_element_proves_fn_slot_2026-12-12`, `seed_emit_object_superlinear_hang_large_module_2026-07-20`, `seed_fn_value_arg_array_literal_result_false_e1003_2026-12-10`, `seed_for_in_struct_copy_shallow_release_stage2_segv_2026-12-12`, `seed_lambda_early_return_not_judged_against_fn_slot_2026-12-10`, `seed_llvm_explicit_integer_to_f64_is_bitcast_2026-11-10`, `seed_native_inline_if_else_or_chain_false_2026-11-27`, `seed_parser_anonymous_fn_same_line_closer_leaks_indent_2026-11-07`, `self_hosted_simpleos_target_native_build_crash_2026-07-11`, `shared_generation_pin_collision_deletes_live_lease_2026_11_15`, `simple_cli_invocation_attempts_user_gitconfig_lock_2026-09-09`, `simpleos_native_build_entry_closure_codegen_defects_2026-07-17`, `simpleos_scenario_runner_no_selfhosted_binary_deployed_2026-08-06`, `smf_aarch64_elf_relocations_dropped_2026-11-13`, `smf_header_wire_layout_diverges_rust_vs_simple_2026-08-10`, `stage2_bootstrap_worker_k1_composition_unbound_2026-11-25`, `stage2_byte_len_unresolved_symbol_2026-11-08`, `stage2_cache_reuse_sealed_hir_ledger_2026-10-12`, `stage2_cli_build_file_worker_silent_exit_2026-12-06`, `stage2_compiler_mcp_entry_native_build_blocked_2026_11_11`, `stage2_cranelift_codegen_scope_default_off_2026-11-07`, `stage2_for_keys_struct_key_copy_misses_dict_2026-12-12`, `stage2_generic_tail_unwrap_reboxes_record_2026-11-19`, `stage2_if_val_text_option_transport_tls_end_2026-11-04`, `stage2_inline_env_get_boxed_extern_abi_2026-11-03`, `stage2_native_build_codegen_worker_sigabrt_no_diagnostic_2026-11-12`, `stage2_new3_native_build_worker_av_c01_2026-11-07`, `stage2_optional_class_receiver_method_unresolved_2026-11-07`, `stage2_symbol_display_name_option_transport_2026-11-03`, `stage2_unit_action_key_integer_pattern_2026-12-08`, `stage2_untyped_receiver_builtin_methods_2026-11-07`, `stage2_whole_program_mir_memory_growth_2026-11-01`, `stage3_closure_loop_rss_growth_after_provider_feed_2026_10_20`, `stage3_numeric_interpolation_slot_corruption_2026-08-13`, `stage3_selfhost_vtable_field_offset_relro_segv_2026-08-06`, `t32_directory_alias_snapshot_provider_missing_2026_10_12`, `text_index_char_compiler_codegen_switch_held_2026-11-03`, `text_slice_omitted_end_native_contract_2026_10_12`, `windows_core_http_client_unavailable_2026_10_27`, `windows_runtime_file_publish_noreplace_long_path_2026-09-14`
- P2 (155): `BUG-CAPTURED-F64-LAMBDA-TO-INT-JIT-CRANELIFT-20261209`, `BUG-CRANELIFT-F32-ENUM-PAYLOAD-ZERO-20261210`, `BUG-CRANELIFT-TRAIT-F32-ARG-WRONG-20261209`, `BUG-NATIVE-NESTED-STRUCT-NIL-COPY-20261016`, `BUG-NATIVE-RESULT-CHAR-UNWRAP-20261017`, `a174_enum_scalar_codec_wire_boundary_2026_10_16`, `a174_named_enum_payload_owner_2026_10_16`, `a174_nominal_enum_operator_resolution_2026_10_16`, `a174_struct_nil_comparison_dispatch_2026_10_16`, `absolute_path_entry_asymmetry_native_build_and_test_2026-08-09`, `any_slot_holds_untagged_scalar_2026-08-05`, `armv7_windows_backend_plugin_target_rejected_2026_10_26`, `array_eq_lowered_as_identity_compare_2026-10-25`, `backend_cranelift_signed_div_rem_int_min_neg_one_unguarded_2026-12-12`, `backend_plugin_result_payload_mir_2026_10_12`, `bare_name_registry_collision_trigger_conditions_2026-07-30`, `bootstrap_phase_c_cranelift_argv_missing_runtime_bundle_2026_12_11`, `bootstrap_portability_stale_owner_contracts_2026_10_12`, `bootstrap_raw_byte_loop_unbox_2026_10_16`, `call_site_arity_never_checked_2026-08-04`, `capture_write_check_misses_mutating_method_calls_2026_11_10`, `checked_in_seed_stale_vs_release_miscompiles_aot_2026-11-06`, `class_field_array_dict_bracket_reads_native_unsafe_2026-11-06`, `class_static_factory_synthetic_impl_owner_binding_2026-10-25`, `compiler_driver_v1_bootstrap_activation_blocked_on_callable_loader_2026-08-14`, `compiler_test_sweep_residuals_2026-08-16`, `coverage_tooling_does_not_instrument_spl_2026-08-07`, `cranelift_sibling_module_static_visibility_expr_dispatch_2026_12_11`, `cranelift_ssa_phi_nary_join_guard_now_fires_2026-08-17`, `cross_import_const_no_hir_linkage_2026-07-25`, `cuda_runtime_not_cuda_stubs_no_dlopen_2026_11_26`, `dict_index_coalesce_text_decoded_before_nil_test_2026-10-25`, `dupcheck_enum_interpolation_erased_value`, `duplicate_check_eager_semantic_native_closure_2026-07-24`, `editor_jit_run_route_blockers_2026-05-28`, `enum_named_payload_default_dropped_2026_10_16`, `enum_payload_type_mismatch_tuple_pattern_binders_2026-10-24`, `enum_payload_type_mismatch_untyped_map_2026-10-24`, `enumowner_mir_2026-10-31`, `first_object_latency_stage2_2026-11-01`, `for_in_unresolved_if_match_route_type_2026-10-24`, `hir_shard_worker_env_allowlist_silent_inprocess_fallback_2026-11-22`, `hir_unit_specs_hang_over_300s_2026-11-06`, `homebrew_llvm_no_versioned_clangxx_bootstrap_phase1_cc_rs_2026-12-12`, `imported_untyped_callable_surface_param_types_nil_2026-11-12`, `int_builtin_text_single_char_returns_char_code_jit_2026_11_07`, `is_nil_is_not_a_language_builtin_2026-07-27`, `jit_comprehension_fallback_interprets_whole_program_2026-11-06`, `jit_f64_list_get_some_compare_false_2026-12-09`, `jit_lowering_module_alias_and_panic_2026-07-02`, `jit_pattern_same_name_class_identity_unchecked_2026_11_27`, `jit_struct_argument_call_cost_2026-12-01`, `jit_struct_assignment_aliases_not_copies_2026-08-10`, `jit_text_len_recounts_non_ascii_per_call_2026-12-01`, `js_engine_es2015_parser_gaps_2026-07-05`, `lexer_imported_instance_methods_2026_10_06`, `llvm_bootstrap_string_cache_scope_escape_2026_10_25`, `llvm_constants_lost_ret_zero_2026-08-01`, `macos_emit_object_relocatable_link_uses_ld_lld_2026-12-12`, `mangler_bare_extern_sibling_split_part_2026-07-30`, `match_nil_subpattern_requires_declared_optional_slot_2026-10-24`, `mir_b5b_span_match_none_catchall_core_codegen_2026_11_11`, `mir_bare_ok_imported_trait_method_return_2026_10_27`, `mir_native_struct_method_syms_index_field_read_2026-11-05`, `mir_runtime_call_origin_ambiguity_2026-07-17`, `mir_shard_route_unresolved_enum_name_method_2026_12_12`, `mir_text_bytes_unresolved_inferred_trim_receiver_2026-10-23`, `mir_unannotated_collection_element_type_lost_2026_10_20`, `mir_unresolved_method_inferred_receiver_2026-10-24`, `native_build_bootstrap_exits0_without_output_binary_2026-12-12`, `native_build_cross_module_result_payload_struct_name_collision_2026-08-09`, `native_build_cross_module_trait_only_and_unimported_method_gaps_2026-07-17`, `native_build_hir_sigsegv_under_20g_cgroup_cuda_port_closure_2026-11-22`, `native_build_inprocess_link_access_violation_2026-11-05`, `native_build_shard_timeout_reported_as_crash_2026_11_11`, `native_build_target_flag_not_propagated_to_env_target_2026-11-16`, `native_by_value_array_param_push_copy_retained_2026-12-10`, `native_cache_mir_fingerprint_prerequisite_blocked_2026-08-02`, `native_closure_walks_bind_dotted_imports_differently_2026_10_20`, `native_comprehension_packed_u8_array_mir_2026_10_20`, `native_generic_class_fn_field_unresolved_signature_2026-12-11`, `native_generic_future_await_refused_2026-11-29`, `native_method_text_return_prints_handle_2026-07-16`, `native_optional_array_pattern_binder_i64_2026_10_21`, `native_optional_fn_payload_binding_arity_mir_2026_10_20`, `native_text_literal_brace_escape_unprocessed_2026-11-26`, `native_text_scalar_validation_failure_2026_10_18`, `native_trait_typed_return_receiver_unresolved_2026-08-09`, `noinit_module_var_nonlocal_type_nil_fallback_needs_hir_zero_2026-11-09`, `nvme_fw_rv64_direct_build_timeout_2026-07-07`, `one_element_literal_of_loop_text_boxed_as_int_2026-10-25`, `option_narrow_trait_field_assign_empty_owner_2026-11-29`, `optional_array_payload_narrowing_native_2026_10_21`, `optional_as_cast_yields_zero_2026_11_09`, `optional_field_read_after_nil_check_reads_option_box_2026-10-25`, `optional_text_unwrap_truncates_at_nul_2026-10-25`, `os_crypto_jit_unresolved_symbol_rootcause_2026-07-30`, `outline_block_native_prerequisites_2026_10_16`, `p1_qualified_check_result_constructor_selects_lean_owner_2026_11_30`, `parser_nested_block_do_import_typed_var_gaps_2026_11_07`, `phase2_linux_parse_worker_estimate_2026-10-30`, `phase2_llvm_if_val_match_value_void_2026-11-16`, `phase2_parser_threads_not_wired_global_state_blocker_2026-08-02`, `private_symbol_collision_sshd_four_names_2026-07-28`, `pure_parser_const_generic_params_no_hir_typecheck_2026_12_11`, `puresql_native_mir_failures_2026_10_25`, `resource_borrow_pinning_not_enforced_2026-08-07`, `rt_process_is_running_lane_drift_non_child_pid_2026-11-26`, `schema_exact_binding_admits_implicit_any_erasure_2026-11-07`, `sdn_parser_non_ascii_and_json_keys_2026-11-12`, `seed_empty_literal_in_if_arm_tuple_untyped_2026-12-11`, `seed_jit_any_match_bare_none_arm_misses_user_enum_none_2026-11-27`, `seed_jit_any_match_bare_some_arm_takes_user_enum_unit_variant_2026-11-27`, `seed_jit_any_typed_tuple_len_returns_minus_one_2026-11-27`, `seed_jit_call_through_non_callable_scalar_segfaults_2026-11-28`, `seed_jit_erased_f64_option_some_binds_raw_bits_2026-11-27`, `seed_jit_erased_float_arg_heap_box_per_call_never_released_2026-11-27`, `seed_jit_explicit_f64_option_some_typed_readers_lose_low_mantissa_bits_2026-11-27`, `seed_jit_f64_option_unwrap_or_expect_try_readers_lossy_2026-11-27`, `seed_jit_hoisted_loop_data_ptr_reaches_generic_array_get_2026-11-27`, `seed_jit_len_bound_proof_accepts_non_array_receiver_2026-11-27`, `seed_jit_spawned_thread_never_runs_join_segv_2026-11-09`, `seed_jit_u8_array_into_i64_array_param_reads_zero_2026-11-27`, `seed_lambda_param_not_inferred_from_receiver_element_2026-12-11`, `seed_live_scope_object_retention_2026-12-11`, `seed_nested_call_rfind_missing_2026-11-15`, `seed_parser_mixed_generic_close_rejected_on_new_fns_2026-12-06`, `seed_run_main_tail_if_print_coerced_to_exit_code_2026-11-06`, `seed_shares_stored_arrays_value_semantics_2026-12-13`, `simple_compiler_select_promotes_stage2_binary_without_run_subcommand_2026-08-06`, `simpleos_freestanding_kernel_elf32_wrap_and_weak_gate_overbroad_2026-08-06`, `simpleos_server_credential_zeroization_gap_2026-08-14`, `smf_native_codegen_data_rel_ro_subsection_2026_11_09`, `source_change_inferred_return_field_layout_2026_10_11`, `source_manifest_membership_unicode_byte_slice_2026_11_14`, `stage2_bare_tuple_return_type_index_arity_2026-11-07`, `stage2_if_expr_result_join_untyped_match_payload_2026-11-07`, `stage2_method_calls_literals_300s_timeout_2026-11-08`, `stage2_mir_shard_flat_pool_text_len_minus1_2026_10_22`, `stage2_parse_shard_segv_named_type_find_2026-11-13`, `stage2_sanity_reverse_reference_publish_refused_2026_10_22`, `stage2_ufcs_method_result_untyped_match_payload_2026-11-07`, `stage3_hir_cache_direct_route_misses_sharded_entries_2026_10_20`, `stage3_hir_cache_reencode_selfcheck_and_low_store_rate_2026_10_19`, `stage3_native_build_heap_corruption_c0000374_2026_11_08`, `stage4_post_hir_corrupt_module_runaway_2026-08-02`, `stage4_resume_from_admitted_gap_2026-08-14`, `text-split-limit-ignored`, `text_method_arg_copied_through_extern_abi_per_call_2026-10-25`, `tldr_fallback_note_prints_to_stdout_2026-12-09`, `typecheck_accepts_fn_value_for_text_param_2026-11-06`, `u8_array_into_word_array_unchecked_slots_2026-11-28`, `undeclared_imported_symbols_census`, `unresolved_type_declared_nowhere_family_2026-08-01`, `wm_production_fullscreen_evidence_security_registry_any_field_infer_2026-08-09`
- P3 (31): `BUG-NATIVE-F32-MIXED-ARITH-PRECISION-20261210`, `bootstrap_stage4_selfhost_parse_memory_blowup_2026-07-20`, `compatibility_aliases_retained_unreachable_targets_2026-07-19`, `coverage_probe_plan_skips_struct_method_decisions_2026-08-15`, `cranelift_function_addr_probe_miss_diagnostic_2026-11-06`, `hir_unresolved_first_decl_is_decimal_digit_full_closure_2026-09-04`, `iterator_collect_generic_restoration_2026-07-17`, `jit_set_literal_global_load_unresolved_2026-12-06`, `method_call_on_result_returns_garbage_sentinel_2026-09-06`, `native_build_default_worker_budget_26gib_refuses_pool_at_49gb_free_2026-11-09`, `native_build_hir_cache_0_disables_positional_route_sharding_2026-11-09`, `native_text_bracket_index_no_string_lowering_2026-07-17`, `native_untyped_return_fn_drops_tail_value_2026-09-13`, `parser_deprecation_warnings_only_printed_under_frontend_trace_2026-12-11`, `pure_simple_ctype_perf_gap_2026-05-18`, `pure_simple_returned_object_scope_parity_2026-12-11`, `return_type_result_mismatch_class_audit_2026-08-08`, `riscv_gen2_stateful_retire_lineage_contract_2026-08-12`, `runtime_from_int_still_truncates_61bit_2026-08-17`, `seed_accepts_bodyless_if_native_build_rejects_2026-08-22`, `seed_jit_f64_option_some_print_sink_reads_raw_payload_as_value_2026-11-27`, `seed_jit_run_floors_f64_remainder_2026-11-30`, `seed_jit_some_constructor_corrupts_value_2026-09-13`, `seed_rust_build_not_reproducible_2026-11-02`, `self_hosted_symbol_table_hirtype_garbage_at_rest_2026-08-31`, `server_compiler_bootstrap_moving_rust_inputs_2026-08-12`, `simpleos_harness_silent_native_build_2026-07-26`, `stage3_selfhost_zerokind_compile_specialized_template_release_macos_2026-09-05`, `starfive_dtb_policy_rv64_object_link_2026-08-20`, `test_only_functions_family_census_2026-08-04`, `unwrap_still_rebinds_to_poll_unwrap_at_closure_scale_2026-09-13`

**Other nonterminal: 0**


**TODO candidates for bug repair or verification:** 164 of 220 associated nonterminal TODOs; other records require review or are outside scope.

| TODO | Priority | Status | DB work kind | Selection basis | Task excerpt |
|---:|---|---|---|---|---|
| 320 | P0 | blocked | implementation | qualification wording | Qualify macOS jobs=8 below 1000000000 bytes: SCV scratch/cold-batch fixes reduced the focused compile to 421707776 bytes, but Phas |
| 1143 | P1 | open | implementation | qualification wording | P4 self-hosted compiler crashes with rejected invalid array handle before dereference -> SIGSEGV (exit 139) on ~190+ module closur |
| 1221 | P1 | open | verification | recorded verification | Give the C runtime a struct-only marker (codegen-recorded struct-vs-class kind on struct allocs AND struct copies, both seed LLVM/ |
| 1223 | P1 | open | implementation | qualification wording | Release-tip qualification: pass the Stage 2 compiler-test matrix, build the full self-hosted CLI via managed Stage 3/4, run the 59 |
| 1227 | P1 | blocked | verification | recorded verification | Post-rebuild verification on Stage 3/4 producer: verify native_const_type_void_untyped_if_match_value_join_2026-12-03 via test/01_ |
| 1235 | P1 | open | unclassified | exact bug link | BG3 grouped Phase 3 build and manual native repro batch: build 1 grouped Phase 3 compiler from frozen rc-1.0.0-rc.72 on release/1. |
| 1237 | P1 | open | unclassified | exact bug link | Remove temporary TODO-F1-WA-REMOVE workaround in src/compiler/80.driver/driver_source_parse_selected.spl:377 (restore untyped if/m |
| 1238 | P1 | open | unclassified | exact bug link | BG4 grouped Phase 4 full CLI build, HIR cache telemetry, and tracker closure: build 1 grouped Phase 4 full CLI from New P3 (post F |
| 1245 | P1 | open | implementation | exact bug link | Verify MSVC retention on Windows with separate workspace and build drives. Check compiler and matrix evidence after upload and ref |
| 1257 | P1 | open | verification | recorded verification | Qualify the rebuilt self-hosted linker with missing extern and @extern declarations in default and strict modes. Require exact mis |
| 1261 | P1 | open | verification | recorded verification | Use a rebuilt Stage 2 with the LLVM archive provider fix. Run simple-core smoke and point SIMPLE_SCOPE_REUSE_BIN at the freshly li |
| 1268 | P1 | open | verification | recorded verification | Run the decoded HIR projection spec with rebuilt Stage 2 and capture a warm test_runner_new file-worker import. Require decoded_bo |
| 1269 | P1 | open | verification | recorded verification | Capture Stage 2 and Stage 3 LLVM empty aggregate runs with compiler and source digests. Restore the strict operand list getter onl |
| 1275 | P1 | open | verification | recorded verification | Run the conditional push and full Value result push fixtures with the affected Windows x86_64 MSVC rc.71 compiler. Record binary a |
| 1292 | P1 | open | implementation | exact bug link | Build and run LLVM and Cranelift production provider DLLs on Windows with identical frontend MIR and verify object output without  |
| 719 | P1 | blocked | documentation | qualification wording | Qualify authored DataFrame and Tile execution with release-matched LLVM |
| 726 | P1 | blocked | unclassified | qualification wording | Qualify normal native-build MinGW runtime archive and CRT formatter path on the rebuilt release compiler; retain exact empty Hello |
| 730 | P1 | blocked | unclassified | qualification wording | Qualify source JIT and interpreter on admitted Windows and Linux CLI; enforce strict native execution with engine witness and repo |
| 731 | P1 | open | documentation | qualification wording | Repair and qualify native entry-object publication on Linux with LLVM and Cranelift including relative and absolute output; requir |
| 738 | P1 | in_progress | unclassified | qualification wording | Measure and optimize direct Hello World builds through normal admission and cache-hit dispatch against C and Go using the current  |
| 739 | P1 | blocked | verification | recorded verification | (jit-loader-acceptance-runtime) Qualify a usable current self-hosted runtime and coherent bounded SCV reconciliation |
| 740 | P1 | blocked | verification | recorded verification | (jit-loader-acceptance-gates) Execute the six acceptance specifications and validate CLI help manuals and affected core gates |
| 741 | P1 | blocked | verification | recorded verification | (jit-loader-acceptance-rc73) Resolve exact RC73 producer provenance and verify the IfChain array indexing crash fix |
| 742 | P1 | blocked | verification | recorded verification | (jit-loader-acceptance-native) Qualify the first strict native JIT lane with typed ABI recursion and demanded module closure |
| 743 | P1 | blocked | verification | recorded verification | (jit-loader-acceptance-leases) Qualify race-safe executable generation leases and concurrent publication retirement |
| 744 | P1 | blocked | verification | recorded verification | (jit-loader-acceptance-cache) Qualify compiler-free persistent native cache hits with precise semantic target and provider invalid |
| 745 | P1 | blocked | verification | recorded verification | (jit-loader-acceptance-optimized) Qualify real Optimized tier execution and retained Bun HotSpot comparison cohorts |
| 746 | P1 | blocked | verification | recorded verification | (jit-loader-acceptance-platforms) Qualify exact 32-bit and 64-bit CPU OS ABI provider and product-profile execution cells |
| 750 | P1 | blocked | unclassified | qualification wording | Run restored cross-target AArch64 rejection scenarios in hosted_c_target_guard_spec.spl with a source-matched runnable compiler; v |
| 751 | P1 | blocked | unclassified | qualification wording | Qualify full native_crossmodule_result_u8 fixture and exact binary64 parser utility SSpec on a current admitted self-hosted compil |
| 752 | P1 | blocked | unclassified | qualification wording | Complete the bootstrap phase command-owner fixture including Stage3 provenance and zero-output retained-count negative controls, t |
| 753 | P1 | blocked | unclassified | qualification wording | Qualify preserved VHDL source-facade enum/codegen recovery using a source-matched self-hosted evaluator; regenerate VHDL with the  |
| 754 | P1 | blocked | implementation | qualification wording | Qualify source-matched downstream flat-nil unwrap using the actual selected core-C archive and exact None pre-call/abort diagnosti |
| 759 | P1 | open | documentation | qualification wording | (remaining-safe-array-codegen) Qualify safe checked array lowering and codegen with actual alias mutation lifetime zero-trip and o |
| 760 | P1 | open | verification | recorded verification | (remaining-interpreter-index) Qualify canonical function membership index and failed frontend recompile retention with actual hand |
| 761 | P1 | open | documentation | qualification wording | (remaining-elf-optional-dso) Qualify pure Simple optional math DSO retention using real emitted needed-library and constructor dea |
| 791 | P1 | blocked | unclassified | qualification wording | (interp-jit-benchmark-qualification) Benchmark admitted interpreter, ExecIR, Fast/Optimized JIT, and AOT/loader receipts and wire  |
| 795 | P1 | in_progress | unclassified | qualification wording | (remaining-algorithm-fixture-source) Qualify landed A10 structured JSON A12 allocation traversal release and A16 fixed-work parall |
| 862 | P1 | blocked | unclassified | qualification wording | Qualify Windows Phase 3a and Phase 3b with the .shs static host backend build and XRay. Verify native Hello and named trace edges. |
| 882 | P1 | blocked | verification | recorded verification | Owner claude. Build the non-hand-linked Phase 4 binary from P4 source /home/yoon/dev/simple-p4rel-p4src2-20261205 @ 3036d54c9ef. P |
| 885 | P1 | blocked | verification | recorded verification | Owner claude. Remove the TODO 509 workarounds (@workaround backports in the P4 hand tree) once the non-hand-linked P4 binary exist |
| 905 | P1 | in_progress | unclassified | exact bug link | SFFI crypto remaining: (a) DONE 2026-12-09 (PR #15738): C runtime externs in src/runtime/runtime_crypto_sffi_v2_impl.h (spl_crypto |
| 919 | P1 | blocked | unclassified | qualification wording | Windows release/1.0.0 native self-hosted P3a->P3b->P4a->P4b build, deploy to bin/release/x86_64-pc-windows-gnu/, and live post-dep |
| 1129 | P2 | open | implementation | qualification wording | Stage 2 compiler-test matrix at pinned 3bee356e703 (aarch64, sanctioned row-880 rerun 2026-12-08): compiler_cli_build fails on a H |
| 1158 | P2 | open | implementation | exact bug link | [host: qemu-x86_64-ovmf] produce guest compiler payloads and a live exec transfer in a firmware-booted guest; host gate spec is 15 |
| 1159 | P2 | open | implementation | exact bug link | [host: qemu-x86_64-ovmf] run pie_ssp_relro_preset_spec in a QEMU guest and land Cranelift SSP codegen; linkage script no longer ne |
| 1213 | P2 | open | implementation | exact bug link | SMF interpret-cache row writer is not live. watcher_daemon_start (src/app/watch/watcher_daemon.spl:182) has no caller and modulelo |
| 1215 | P2 | open | unclassified | exact bug link | Run both RV64 OpenSBI guest boot SPipe cases with the self-hosted runner and record compiler revision and two passing cases coveri |
| 1225 | P2 | open | verification | recorded verification | Resolve trait associated-item projections and parse and enforce associated-item equality bounds through HIR and dispatch in pure-S |
| 1226 | P2 | open | verification | recorded verification | Compare explicitly erased value structs by fields in Cranelift any equality and render their values in diagnostics. Verify the doc |
| 1228 | P2 | blocked | verification | recorded verification | Post-rebuild verification on Stage 3/4 producer: verify backend_cranelift_signed_div_rem_int_min_neg_one_unguarded_2026-12-12 via  |
| 1230 | P2 | blocked | verification | recorded verification | Post-rebuild verification on Stage 3/4 producer: verify native_generic_class_fn_field_unresolved_signature_2026-12-11 via test/01_ |
| 1231 | P2 | blocked | verification | recorded verification | Post-rebuild verification on Stage 3/4 producer: verify native_by_value_array_param_push_copy_retained_2026-12-10 via test/01_unit |
| 1234 | P2 | open | implementation | exact bug link | Reject unresolved bare selective imports in self-hosted native build. Verify a named diagnostic and no artifact for use missing_r1 |
| 1236 | P2 | open | unclassified | exact bug link | Flip char-int-context diagnostic severity in src/compiler/20.hir/exhaustiveness/char_int_context.spl from WARNING to ERROR after T |
| 1253 | P2 | open | verification | recorded verification | Verify the shared C header parser and import_c frontend on a source-matched self-hosted runtime. Run compiler and library checks w |
| 1254 | P2 | open | implementation | qualification wording | Reduce interpreter continue in a match initializer inside a for loop. In the selected C import error arm var converted = match con |
| 1256 | P2 | open | performance | exact bug link | Measure all three FlatPoolReader MIR lowering cases on a source-matched native CLI. Profile parsing and lowering separately, isola |
| 1259 | P2 | open | verification | recorded verification | Run toolchain_detection_spec, native_cache_granularity_contract_spec and file_worker_hir_error_visible_exit_repro_spec on the depl |
| 1267 | P2 | open | implementation | exact bug link | Lazy MCP edit file tests passed. Review remaining mixed-unit scanner baseline rows and verify compiler claims, native interface ca |
| 1271 | P2 | open | implementation | qualification wording | Restore bounded focused entry by default in both compile branches with explicit --whole-source opt-in. Test conflict with --entry- |
| 1272 | P2 | open | implementation | qualification wording | Wire shard worker limits into parse and HIR admission alongside stricter host and cgroup limits. Verify low-memory mode and SIMPLE |
| 1278 | P2 | open | verification | recorded verification | Rebuild and reproduce on Windows with coordinator tracing. Capture native exit DWORD and worker and coordinator PIDs. Diagnose and |
| 1279 | P2 | open | verification | recorded verification | Phase 5 passes after moving Lean export to app/gen_lean. Resolve interpreter lookup of MirLowering.new_for_target in enum_semantic |
| 1281 | P2 | open | verification | recorded verification | Reconcile the missing Stage 2 LLVM receiver call in bootstrap-from-scratch.sh with admission and resume provenance. Verify actual  |
| 1290 | P2 | blocked | verification | recorded verification | Post-rebuild verification on Stage 3/4 producer: verify optional_field_read_after_nil_check_reads_option_box_2026-10-25 (3dc21f2b7 |
| 1291 | P2 | blocked | verification | recorded verification | Post-rebuild verification on Stage 3/4 producer: verify dict_index_coalesce_text_decoded_before_nil_test_2026-10-25 (4f6fc27976b3, |
| 1293 | P2 | open | implementation | exact bug link | Record a successful Stage 3 self-build and complete ADR-005 raw-string migration batches before enabling character literals by def |
| 1297 | P2 | open | implementation | exact bug link | Verify the migrated f64 Option readers on a source-matched CLI with both runtime markers. Investigate the separate compiler-librar |
| 1311 | P2 | open | implementation | exact bug link | After ADR-005 cross-platform Stage 3 qualification including macOS, promote the char condition diagnostic from warning to error. V |
| 1317 | P2 | open | implementation | exact bug link | On the cross clang-20 host, capture the backend assertion for optimized C and unoptimized C++ code generation. Fix the failing tar |
| 1319 | P2 | open | implementation | exact bug link | Reproduce CudaLaneSession.create from an importing module on a current self-hosted compiler. Repair constructor dispatch and verif |
| 1334 | P2 | open | performance | exact bug link | Run the software content probe for 50 CPU frames on a confirmed JIT lane without hybrid demotion. Trace residual session and Draw  |
| 1338 | P2 | open | implementation | exact bug link | Resolve the Pair.key HIR fallback and bound per-draw scratch retention. Run host_compositor_gui_frame_memory_spec with SIMPLE_JIT_ |
| 1341 | P2 | open | implementation | exact bug link | Run the Windows native JIT sandbox suite with MSVC and clang-cl under CU-015. Confirm panic and stack overflow are contained, late |
| 1342 | P2 | open | implementation | exact bug link | Reproduce CpuKernelTable mutation through a nested free function on self.field. Restore interpreter writeback and verify the calle |
| 1351 | P2 | open | implementation | exact bug link | Correct native AOT optional mutex scalar decoding. Verify signed payloads and absence with the generated C wrapper and show that 6 |
| 1352 | P2 | open | implementation | exact bug link | After correcting MIR enum name resolution in platform.config and platform.convert, run a cold two-owner Stage 2 Cranelift build. V |
| 1363 | P2 | open | implementation | exact bug link | Review remaining non-optional nil returns against their callers. Check newly corrected callers with absent text and verify the ARM |
| 1366 | P2 | open | implementation | exact bug link | Preserve optional enum payload types through pattern bindings. Verify the seed and Stage 2 reject passing a Range endpoint to a re |
| 1373 | P2 | open | implementation | exact bug link | Qualify the merged typed capturing nullary closure route on the exact release source with the full Stage 2 compiler matrix and can |
| 1375 | P2 | open | implementation | exact bug link | Build the complete pure LLVM archive and bootstrap after the runtime prelude fix. Check that entry modules with bare and qualified |
| 1378 | P2 | open | implementation | exact bug link | On Linux aarch64 pair the bootstrap SPK with a runtime exporting spl_cranelift_new_aot_module_config_v2. Verify the packaged compi |
| 1382 | P2 | open | implementation | exact bug link | Regenerate the retained manual producer and runtime with matching ABI. Verify the documented manual command links via the normal s |
| 1384 | P2 | open | implementation | exact bug link | Extend Option ownership verification beyond seed JIT locals to native, escaped and reassigned wrappers. Check bounded memory on re |
| 1390 | P2 | open | implementation | exact bug link | Run check_diagnostics_contract_spec.spl against a rebuilt release CLI. Verify stable parser codes, token hints and context-only er |
| 1404 | P2 | open | implementation | exact bug link | Measure the whole-compiler import spec on Stage 2 with the mutable receiver fix. Verify correct example outcomes within the record |
| 1438 | P2 | open | implementation | exact bug link | Follow up TODO 1154 by verifying the effective clang target after Windows activation. Confirm llvm-mingw i686 selection and preser |
| 1439 | P2 | open | implementation | exact bug link | Profile immutable P4 cold source admission and compiler import parsing separately. Reach ABI assertions within the recorded 6 GiB  |
| 1440 | P2 | open | implementation | exact bug link | On deployed Stage 3 or Phase 4, measure Windows native-build cold inventory initialization and verify the compiler closure no long |
| 1446 | P2 | open | unclassified | exact bug link | Reconcile the runtime-symbol registry with compiler RuntimeFuncSpec declarations. Classify the uncovered names and verify exact ca |
| 439 | P2 | open | triage | exact bug link | Stage2 whole-program codegen memory not freed per module; spec: stage2_codegen_memory_per_module_todo_spec.spl |
| 440 | P2 | open | implementation | exact bug link | Large array literals outside stage3 closure (public_suffix_data, html_named_character_references, query_error_pattern_matcher, web |
| 732 | P2 | blocked | unclassified | qualification wording | Qualify target-aware native layout and archive closure using actual linker writer output; audit ABI and target page and alignment  |
| 735 | P2 | blocked | unclassified | qualification wording | Cross-compile and execute the release performance matrix on supported macOS FreeBSD Windows Linux ARM RISC-V and 32-bit SimpleOS a |
| 792 | P2 | blocked | performance | qualification wording | (long-run-endurance-soak) Schedule and qualify 1-4h nightly and 24-72h weekly endurance soaks tracking post-warmup RSS slope, FDs, |
| 868 | P2 | blocked | verification | recorded verification | macOS: reproduce the self-hosted Stage-2 symbol-table HirType use-after-free during MIR lowering on aarch64-apple-darwin and verif |
| 883 | P2 | blocked | verification | recorded verification | Owner claude. Verify #14154 (merged, TODO 510) natively on the P4 binary: native-build test/fixtures/compiler/text_accum_release_n |
| 886 | P2 | blocked | verification | recorded verification | Owner claude. Native runs of #14444 (Optional interpolation renders Option::Some(v)/Option::None; d.get bare per owner decision 20 |
| 887 | P2 | blocked | verification | recorded verification | Owner claude. Drop the 5 p4rel lane workarounds once a builder carries #14419 (merged): the local @workaround commits in the P4 so |
| 891 | P2 | blocked | verification | recorded verification | Owner claude. Follow-up of merged PR #14492. Stale oracles pin Option::Some(..) under plain {x} through the seed: test/01_unit/com |
| 895 | P2 | open | implementation | exact bug link | SFFI authority census: drive sffi_hir_call_rows over the whole resolved tree (CLI/driver entry) and make interpreter, JIT, native, |
| 907 | P2 | open | implementation | exact bug link | Option narrowing follow-ups from option_narrow_trait_field_assign: (1) DONE PR #15732: seed E-OPTION-UNGUARDED-ASSIGN in src/compi |
| 910 | P2 | open | implementation | exact bug link | SFFI contract-inventory remaining divergent externs after the rt_exec, rt_array_bytes_basis_ptr, async_yield, rt_serial_read (2026 |
| 923 | P2 | open | verification | recorded verification | Verify all four resource SFFI pilot cases on a rebuilt compiler. Require compile-time diagnostics for double close and use after c |
| 936 | P2 | blocked | verification | recorded verification | B6-05 Windows HIR V4 Job Object acceptance: execute live Windows suspended exec + JOB_OBJECT_RETIRE + memory-limit decode checks v |
| 1124 | P3 | open | verification | recorded verification | Seed JIT boxed closure-call fallback leaks HeapFloat boxes: an open f64 lambda called 1e6 times grows RSS to ~118 MB, and closures |
| 1191 | P3 | open | verification | recorded verification | [host: self-hosted-full-cli] add the stream slot to the KernelLaunch grammar (frontend feature) and verify with a rebuilt compiler |
| 1198 | P3 | open | triage | exact bug link | [host: starfive-board] prove compiler admission of the RV64 policy object and a StarFive board run (verification-pending; PR #1603 |
| 1242 | P3 | blocked | unclassified | exact bug link | Wire HirForwardDecl lowering pass into production compiler pipeline once C2/M4 alias fn/me forwarding parser grammar and MIR chain |
| 1247 | P3 | open | implementation | exact bug link | Reconcile raw SFFI declarations with their owners after the x86 cleanup. Remove stale entries and require zero new or stale signat |
| 1249 | P3 | open | verification | recorded verification | Replay one Windows Phase 3b HIR worker on the affected Phase 3a compiler with SIMPLE_PHASE_RSS=1. Attribute the recorded 12 GiB to |
| 1284 | P3 | open | verification | recorded verification | Verify all four bodyless shapes with run and native-build on a source-matched compiler. Require actual parse diagnostics for A and |
| 1299 | P3 | open | implementation | exact bug link | Complete the declaration-side arity census by tracing each remaining wiped symbol to its original implementation. Compare recovere |
| 1300 | P3 | open | implementation | exact bug link | On Linux with qemu-system-aarch64 and AAVMF, build arm64-desktop-engine2d media with an admitted compiler. Capture BOOTAA64.EFI Li |
| 1302 | P3 | open | implementation | exact bug link | Resolve the AArch64 full-CLI HIR readoption memory failure. Produce Stage 3 and Phase 4, deploy the full CLI at bin/simple and rec |
| 1306 | P3 | open | implementation | exact bug link | Replay the recorded Stage 3 driver build with a freshly admitted Stage 2. Locate and repair any parser crash, then retain the comm |
| 1313 | P3 | open | implementation | exact bug link | Isolate the remaining global-counter and timing races in the compiler library suite. Compare serial and eight-thread runs, diagnos |
| 1314 | P3 | open | implementation | exact bug link | Implement CSG-007 per-entry trash collection before enabling authoritative reader-pin deletion. Use the move_to_trash name timesta |
| 1318 | P3 | open | implementation | exact bug link | Collect the remaining public symbol collisions from a Stage 3 bootstrap. Disambiguate exports by owner and compile cross-module ca |
| 1325 | P3 | open | implementation | exact bug link | Profile the software raster cost in effect_engine_compare_spec and glass_pipeline_screenshot_spec on a Stage 3 native or JIT lane. |
| 1344 | P3 | open | implementation | exact bug link | Profile surfaces_from_modules on the 18-module source-HIR case and resolve external_runner private app.io.file_shell references. R |
| 1348 | P3 | open | implementation | exact bug link | On Windows run module_loader project_import_from_importer_outside_any_project_resolves with TEMP under an unrelated source tree. V |
| 1349 | P3 | open | implementation | exact bug link | Run module_resolver test_single_file_mode on Windows with TEMP under a Unicode path containing spaces below src. Verify external p |
| 1353 | P3 | open | implementation | exact bug link | Separate native-build startup and reusable work by timing identical, one-file-edited and cold builds. Attribute the measured 209-s |
| 1354 | P3 | open | performance | exact bug link | On Linux measure interpreted native-build worker RSS separately from the coordinator and relate peaks to HIR import closure size.  |
| 1355 | P3 | open | implementation | exact bug link | On a quiet host with an admitted pure Simple compiler and over 930 seconds available, run driver_entry_import_scan_cost_spec.spl.  |
| 1356 | P3 | open | implementation | exact bug link | Trace the Windows Phase 3b seven-line native-build probe after codegen. Identify the blocked stage and demonstrate successful x86_ |
| 1358 | P3 | open | implementation | exact bug link | On Linux native builds verify receiver propagation for Any-annotated locals and document where erased dispatch still requires a ty |
| 1359 | P3 | open | implementation | exact bug link | Complete the hosted native and JIT implementation inventory for TLS 1.3 and Ed25519 externs. Verify hosted calls against known vec |
| 1360 | P3 | open | implementation | exact bug link | Run the original struct-capturing channel example on Linux with backed rt_channel functions. Confirm the exact channel operation t |
| 1361 | P3 | open | implementation | exact bug link | Bound the pure Simple driver worker cost and run check-native-trailing-default-param.shs within its existing memory and timeout li |
| 1364 | P3 | open | implementation | exact bug link | Connect CudaExec to per-cell Simple-to-PTX compilation for jit(remote(cuda(...))). On a CUDA host verify a computed result and kee |
| 1367 | P3 | open | implementation | exact bug link | Correct baremetal Cranelift optional scalar unwrap so the result is the payload rather than a box address. Exercise present and ab |
| 1369 | P3 | open | implementation | exact bug link | Run pipeline execution native parity cases under Windows MSVC with MSYSTEM set. Verify admitted constructs, generic await and try  |
| 1371 | P3 | open | implementation | exact bug link | Reconcile the 1312 remaining private import pairs by moving consumers to exported APIs or documenting intended exports. Recheck im |
| 1379 | P3 | open | implementation | exact bug link | Preserve read-only struct receiver semantics through HIR and lowering to avoid copying CoreLexer on peek. Demonstrate bounded regi |
| 1380 | P3 | open | implementation | exact bug link | Complete recoverable unwind ABI lowering for supported backends. Exercise Mach-O recovery with a real unwind and verify unsupporte |
| 1381 | P3 | open | implementation | exact bug link | Resolve ownership of HirExpr type population before enabling method resolution in the real compile pipeline. Verify typed calls re |
| 1383 | P3 | open | implementation | exact bug link | Bisect remaining compiler-loading spec CPU overhead between 02c60c366cd and 2bf12145c3f, including for-in and E1003 guards. Compar |
| 1385 | P3 | open | implementation | exact bug link | Recreate the Stage 3 closure-walk import order that evaluated Span.empty before Span was registered. Verify module initializers re |
| 1388 | P3 | open | implementation | exact bug link | Provide a host-issued exact-operation recovery receipt and summary set matching the manifest for semantic_live_execution_r100_v1_s |
| 1391 | P3 | open | implementation | exact bug link | Capture the pre-fix and post-fix TestDB records for the compiler library build memory reproducer and prevention specs under a 6 Gi |
| 1392 | P3 | open | implementation | exact bug link | On an admitted release runtime with frontend phase counters, profile the tiny frontend fixture. Retain phase timings, compiler ide |
| 1397 | P3 | open | implementation | exact bug link | Replay Stage 3 native AST parsing of multiple files in one invocation. Compare parser state with isolated parses and record exit s |
| 1400 | P3 | open | implementation | exact bug link | Triage the remaining SPIPE005 assertion-free and setup-only examples. Replace empty passes with behavioral assertions and audit pe |
| 1405 | P3 | open | implementation | exact bug link | Replay the Stage 3 driver build on a host meeting the memory admission estimate. Capture HIR progress after parsing and distinguis |
| 1407 | P3 | open | implementation | exact bug link | Replay Stage 3 MIR lowering with RuntimeError call tracing and record the first failing call or clean phase completion and exit st |
| 1408 | P3 | open | implementation | exact bug link | Lower values_equal after full HIR construction on a source-matched self-build. Preserve the MIR trace and verify the worker exits  |
| 1409 | P3 | open | implementation | exact bug link | Measure Stage 3 no-GC parse and HIR retention separately. Release stale phase data and verify peak memory against the bootstrap bu |
| 1410 | P3 | open | implementation | exact bug link | Capture module-surface progress receipts between final parse and HIR entry on a full Stage 3 build. Check ordering and module coun |
| 1411 | P3 | open | implementation | exact bug link | Verify Stage 3 surface freeze and HIR lowering complete before running the blocked MC/DC rt_hal checks. Retain phase and coverage  |
| 1412 | P3 | open | implementation | exact bug link | Run Stage 3 HIR type checking with sufficient available RAM. Capture worker exit or signal and require the parent to report a fail |
| 1418 | P3 | open | performance | exact bug link | Verify the outstanding standard suite cases on a current self-hosted runtime, including treesitter_facade_compat. Separate parser  |
| 1420 | P3 | open | implementation | exact bug link | Verify struct and class parameter mutations against the documented semantics across interpreter and native execution, including ab |
| 1426 | P3 | open | implementation | exact bug link | Test a call through an unresolved off-path import in default and strict modes. Verify nonzero status and actionable diagnostics fo |
| 1428 | P3 | open | implementation | exact bug link | Verify native weak-stub cases C1 through C3 and the three remaining legacy externs. Require unregistered calls to produce an error |
| 1429 | P3 | open | implementation | exact bug link | Exercise missing names in use lists with strict mode both enabled and disabled. Verify the default policy against the corpus befor |
| 1431 | P3 | open | implementation | exact bug link | Run the VHDL artifact manifest spec with a tools-full self-hosted Stage 3 or 4 runtime. Record runtime provenance, memory budget a |
| 1433 | P3 | open | implementation | exact bug link | Complete the native 8K frame-switch build and collect the missing JIT row and 200-frame measurements. Reject fallback rendering as |
| 48 | P3 | open | verification | recorded verification | Lambda default parameters not yet supported |
| 594 | P3 | blocked | implementation | exact bug link | Second-trait dispatch cost: redirect_to_trait_vtable emits a chain of N header compares per call site (N = classes for which the t |
| 85 | P3 | open | verification | recorded verification | Lambda default parameters not yet supported |
| 904 | P3 | blocked | verification | recorded verification | Execute test/01_unit/compiler/lint/hir_origin_table_spec.spl multi-hop scenarios plus test/02_integration/compiler/robust_hir_mult |

### Deduplicated planning union

- 508 unique associated nonterminal bug IDs across the nine tool queues.
- 369 unique associated nonterminal TODO IDs including non-campaign work.
- 261 unique TODO candidates selected by explicit verification work kind, exact bug link, or qualification wording. This is a broad triage queue, not a count of proven verification-only tasks. Review the rest for poorly tagged repair/verification work.
