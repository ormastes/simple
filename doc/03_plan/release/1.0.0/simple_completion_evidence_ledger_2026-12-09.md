# Simple completion: evidence ledger, December 9, 2026

Continuation of [the completion plan](simple_completion_plan_2026-12-08.md), not a replacement acceptance contract. Repository observation pin: `d46a28501a091d917993ed1d8c17abdd2ed86947` on `release/1.0.0`. PR states below were observed on December 9 KST; future work must update the ledger against a new pin. **No M0–M5 milestone has been qualified.** Merged means the named change landed, not that every acceptance criterion of its parent task passed. Drafts and local artifacts are not release content. Absence of new evidence in this pass is not proof that functionality is absent from the repository.

## Developer server and shared boundaries

| Plan key | Evidence observed at the pin | Remaining acceptance |
|---|---|---|
| A1 | Partial: [M0 inventory](completion_m0_inventory_evidence_2026-12-08.md), [path dates](completion_path_dates_2026-12-08.sdn), [exact tracking join](completion_tracking_links_2026-12-09.sdn), [historical/relative link recovery](completion_trace_link_recovery_2026-12-09.md) landed in #15499, #15531, #15565 and #15599. | Resolve each in-scope initiative to decisions, owning implementation, tests and current receipts; review unresolved/ambiguous links. |
| A2 | Blocked qualification: #15543, #15583 and #15592 landed scoped compiler/worker fixes; #15584 and #15612 remain drafts. Attempt 6 produced Stage 2 but full CLI native build failed at unresolved `SdnValue` in `src/lib/io_runtime.spl`; matrix exit 1. | Installed candidate manifest and clean install, executable assertion, actual MIR/TLDR suite counts; no Stage 3/full SDK claim. Six full attempts exhausted; targeted diagnostics do not reset that cap. |
| A3 | Partial: [#15605](https://github.com/ormastes/simple/pull/15605) supervised headless loopback dashboard actual native status/dashboard/404/bind/TERM/restart/port reuse; [#15610](https://github.com/ormastes/simple/pull/15610) realm-bound project authority native fixture. | Bind actual verified transports and per-domain writers; two projects/users CLI/browser permitted/denied results, session restart policy. No authenticated remote deployment receipt. |
| A4 | Partial: [#15616](https://github.com/ormastes/simple/pull/15616) W0 shared/private home correction and pin/legacy behavior; 24 Linux isolated wrapper scenario observations, [manual](../../../06_spec/03_system/app/spipe/feature/spipe_local_knowledge_setup_spec.md). PowerShell static only. | Real upstream workspace delegation, Windows execution, W1–W6 scope resolver, versioned edits/conflicts, cache invalidation, review/promotion and web/LLM parity. |
| A5 | Open: no new authoritative offline settlement result in this pass. | Defect/feature/issue transitions, offline alias convergence/conflict and rebuild equivalence; closure links exact reproducer and current test. |
| A6 | Open: existing Messenger dispatch and policy-gated sender remain baseline findings. | Two real clients, durable reconnect/history, logical send identity and remote acknowledgement/uncertainty, provider grants. |
| A7 | Open: no new SMTP/IMAP deployment result. | Two independent clients/accounts, durable spool recovery, temporary/permanent outcomes, relay denial, mailbox ID backup/restore. |
| A8 | Partial: #15565/#15599 exact tracking joins; these do not execute web Caret. | Actual authorized query snapshot, feature/layer filters and evidence links; preserve pass/fail/skip/not run/stale/linked-only; pagination beyond old window and exact failure/bug drill-down. |
| A9 | Open: original orchestrator diagnostic remains narrower than installed qualification. | Real workload/container ID across CLI/web, restart convergence, drift repair and rollback; Linux then other advertised hosts/providers separately. |
| A10 | Draft [#15546](https://github.com/ormastes/simple/pull/15546) at `d40d8de6848c`: native reduced queue model passed wire/identity/fence/conflict checks, not the durable deployment. | Actual durable store/CAS, restart recovery, all five failures, live authorized test-repository write/readback; no authorization for arbitrary remote publication. |
| A11 | Open: no integrated backup/restore proof. | Isolated restoration of all service identities/cursors/outbox before controlled egress, migration/retention/rotation/drain operations. |

## Language and public library specifications

| Plan key | Evidence | Remaining acceptance |
|---|---|---|
| S1 | Partial: [frontend source route inventory](completion_s1_frontend_source_routes_2026-12-09.md) landed #15598; 31 files, 172 routes, 1,335 references; 149 actual paired token codes in focused native probe. | Edition clause inventory and normative decisions, positive/negative coverage across advertised execution modes. Token wire mapping is not semantics coverage. |
| S2 | Open: baseline API guard is 639 per-module symbols in 41 export-bearing files; no installed SDK denominator. | Compare exact installed exports/reexports/overloads/profile implementations both directions, working import examples and exclusions. |
| S3 | Partial source review: dictionary insertion order and checked-send contract reviewed in plan; #15505 recorded the checked adapter mismatch. | Pinned clause/API reviewer inputs, fabricated/contradictory/missing/stale finding acceptance and ownership. |
| S4 | Draft [#15551](https://github.com/ormastes/simple/pull/15551) at `95e2e3004281`; native provider retry and delivery observed, open-empty receive still failed (nil vs raw zero ambiguity). Generic/dictionary native verification not complete. | Fix accepted rule in production owners; real positive/negative before/after evidence for each advertised backend. Preserve raw ABI, do not invent nil from payload zero. |
| S5 | Open: baseline generated index is one feature/two warnings, not whole edition. | Deterministic generated manuals, links, current evidence and distinct linked/executed/pass/fail/waived/uncovered denominators. |

## Release and self-hosting

| Plan key | Evidence | Remaining acceptance |
|---|---|---|
| C1 | Partial local diagnostic: active `app.pkg.lock` canonical codec v2, exact Git/path fields and invalid-schema/duplicate rejection ran exit 0 at `f400c3e846df` using admitted attempt-six compiler; this was not landed at pin. Original facade/file-owner runtime compatibility remains unverified. | Actual cold/cache/frozen offline locked installs, unavailable target, corruption, interruption and previous/new generation integrity; source/SPK/native installer receipts. |
| C2 | Partial: [literal release workflow reachability](completion_c2_release_literal_reachability_2026-12-09.md) landed #15586 (11 roots, 247 run blocks, 1,773 nodes, 2,758 edges). | Actual dynamic process inventory, port first-party release logic, clean self-hosted SDK with Python/Node/external shell absent after Phase 1. |
| C3 | Partial: [Stage 2 ELF/archive audit](completion_c3_stage2_linked_symbols_2026-12-09.md) landed #15608; 2,415 defined `rt_` names, 553 absent from historical registry; 290 object candidates, 33 byte-identical and 216 equal outside known relocations. | Actual resolved HIR/linked provenance, all first-party C bodies incl non-`rt` names, subsystem replacement plus ABI/semantics/stress/benchmarks; object similarity is not equivalence. |
| C4 | Open: no matched full Simple/C performance proof. | Agreed confidence procedure, p95/RSS/size/allocation, target regressions and cancellation/resource release under pressure. |
| C5 | Partial: 7,252 exact tracking pairs, 6,464 present/788 absent at #15565; #15599 recovers additional exact history/navigation links, not normative coverage. | Reviewed ambiguity/duplicate aliases, requirement-to-current executable evidence and all mandatory proof/coverage gates. |
| C6 | Partial: #15594 restored Carbon monotonic version floor gate and actual 16-pack check passed. | Platform/feature/ABI candidate support matrix, clean two-builder payload identity, signatures/licenses, upgrade/rollback/install on each Tier 1; no publication or tag. |
| C7 | Partial: #15583/#15592 native worker and source/package-index repairs, #15598 token mapping, #15605 local DevHub. | Shared owner consolidation, SOSIX enforcement, budgets, stable errors, cross-interface operation identity; clean SDK full everyday tool workflow. |

## Simply

The [Simply draft #9](https://github.com/ormastes/simply/pull/9) at `110971ae07f28cbe997122860d9d7d440096fa16` contains source-only generated coverage of 21 projects and 158 tools; 182 routes include home/index surfaces. It remains a draft, not live publication, and the site's source-only status must not imply an installed SDK release.

| Plan key | Evidence | Remaining acceptance |
|---|---|---|
| P1 | Draft catalog routes, child tools and aliases; installed artifact command proof absent. | Verified release/package entry point inventory, SPM links resolve exact artifacts; port release-owned generators under C2. |
| P2 | Draft shared glass theme and actual browser comparisons. | Product theme-capable capture settings and accessibility review across actual shipped apps. |
| P3 | Two source-only workflow captures (CMake and Neovim) in draft; no installed SDK product workflow claim. | Actual themed workflow per project/tool and full media provenance including package digest, fixture, platform and result. |
| P4 | Draft pin records 386 matched images by joining byte-identical HTML and stylesheet inputs to retained captures and independent replay: 182 desktop routes across both themes and 11 mobile routes across both themes. | Complete regression coverage on changed/published templates, product capture and install evidence gates. |
| P5 | No publication authorization; draft intentionally unmerged. | Versioned site/media publish only after qualification and authorization, verified user path to tested workflow. |

## Milestone decision

- M0 **not qualified**: inventory and source evidence improved, installed candidate rejected. M1–M5 remain unqualified; their original dependencies and acceptance criteria still apply.
- Attempt-six admitted Stage 2 binary SHA-256 `11634635f66634cc8f8f56a6a5667d63ddc17f98282b99c747e570e225c53464` is an identified diagnostic producer only. The standalone runner image is not qualified; do not substitute it or a seed for the installed toolchain.
- The first release demonstration remains outstanding in its entirety: installed locked dependency, authorized DevHub bug and SSpec, SCV remote-write recovery, exact web Caret result, and Simply tested install/capture. Mail and container live acceptance remain separate.
- Continue by closing scoped drafts with exact-head review and actual evidence, then re-evaluate the full acceptance matrix. No source-only or fixture-only result closes a broader installed/deployed gate.

## 2026-12-10 Addendum — Pure-Simple Runtime, Startup & Bootstrap Replan

While retaining all December 9 evidence above intact, workstreams `C2`, `C3`, `C4`, and `C6` now track the 10 December 2026 [pure-Simple runtime, startup and bootstrap decision plan](pure_simple_runtime_startup_bootstrap_plan_2026-12-10.md) and its synchronized [Carbon Review & Replan](pure_simple_runtime_startup_bootstrap_carbon_review_replan_2026-12-10.md) (`b3e6a1b885d`), including the explicit versioned C3 ABI transition (`v1-legacy-rt` → `v2-pure-simple`), target-authoritative `@naked` startup (`release/support.sdn` Linux x86_64 & Windows x64/MSVC), genuine SHS bootstrap with SOSIX process supervision, and dual-baseline `UCB95 <= 1.000` perf/memory/storage gates.

## 2026-12-11 Addendum — Plan 4 Common Bootstrap on Linux (Carbon Sync)

All `76` open common Linux bootstrap records (`26` TODOs + `50` Bugs pinned at `7dfdc5d890`) are tracked under the synchronized [Plan 4 Decision Plan](plan4_common_bootstrap_linux_plan_2026-12-11.md), [Plan 4 Carbon Review & Replan](plan4_common_bootstrap_linux_carbon_review_replan_2026-12-11.md) (`f53641eedff`), [Plan 4 Carbon Architecture v1](../../../04_architecture/infra/plan4_common_bootstrap_linux_carbon_v1.md), and [Plan 4 Carbon Detail Design v1](../../../05_design/infra/plan4_common_bootstrap_linux_carbon_design_2026-12-11.md).

