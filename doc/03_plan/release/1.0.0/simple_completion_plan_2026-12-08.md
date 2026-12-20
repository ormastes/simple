# Simple completion plan
## Self-hosted toolchain, developer server, specifications and Simply

**Planning window:** September 1–December 8, 2026 (Korea time). **Original review pins:** [Simple release/1.0.0 at 5942f0b5de97][simple], [Simply at 11a58e7713f6][simply]. **Synchronized review base:** [ff6e828e593](https://github.com/ormastes/simple/tree/ff6e828e5937837384401ffb911645efb2cbad29). **Deliverable:** implementation backlog, reviewed specification wording and release acceptance criteria. This is a continuation of the [production readiness plan](simple_1_0_production_readiness_2026-12-06.md) and [Carbon replan](simple_1_0_production_readiness_carbon_review_replan_2026-12-06.md), not a new authority or a qualification receipt. Source review is not execution.

**First release demonstration:** start from a clean installed SDK and locked project; file a bug in DevHub, reproduce it, link a feature and SSpec, fix it and publish an admitted candidate via SCV. Interrupt the delivery worker after the remote write. Restart and show one topic at the intended commit, exact verification in web Caret, and a Simply tool page with the tested installation command and actual themed capture. Mail and container execution have separate live cases below.

## 1. September–December inventory

Original supplied Git-blob comparison of Markdown paths under doc/01_research and doc/03_plan; added / modified / removed relative to previous snapshot. Counts are document changes, not completion; transient or reverted changes are invisible.

| Period ending | Research | Plans | Ending revision |
|---|---:|---:|---|
| August 31 opening | — | — | 79126c258229 |
| September 30 | 121 / 2 / 0 | 184 / 53 / 0 | af2ccf6ea6f7 |
| October 31 | 85 / 11 / 0 | 214 / 26 / 0 | bde473280a08 |
| November 30 | 54 / 2 / 0 | 197 / 18 / 0 | c49d57cdb240 |
| December 8 original pin | 34 / 2 / 5 | 159 / 27 / 52 | 5942f0b5de97 |
| Opening to closing | 289 / 9 / 0 | 702 / 73 / 0 | 1,073 surviving added/changed Markdown paths |

The separate [November initiative audit][nov] records 259 documents, 111 initiatives: 12 implemented, 82 partial, 2 missing, 13 active in December, 2 research-only at its own baseline. Neither inventory is a release qualification. Clause-level disposition of all 1,073 paths remains open. See [M0 inventory evidence](completion_m0_inventory_evidence_2026-12-08.md) and its SDN ledger for the reproduced counts, synchronized path identities and partial initiative join.

| Input | Backlog implication |
|---|---|
| September [bug evidence][bug], [wiki][wiki], [wiki lanes][wiki-plan], [distributed textual DB][textdb] | Reuse scope resolver, local-first changesets, stable IDs and exact evidence; preserve provisional identities through settlement. |
| September runtime groups [#405](https://github.com/ormastes/simple/pull/405), registry [#452](https://github.com/ormastes/simple/pull/452) | Join registry groups to resolved foreign calls and linked symbols; symbol-name matches alone cannot establish C dependency. Reuse export checking for API coverage. |
| October [SSpec unification](https://github.com/ormastes/simple/pull/2787), [SCV solver][solver], [DevHub survey][survey] | Extend existing owners; distinguish hosted adapters from emulator tests. |
| November [audit][nov], [Caret trace][caret] | Preserve B2-07 mail/Jira pagination repairs, B9-01 A2UI, B9-03 orchestration and B11-07 platform gaps. |
| December [orchestrator diagnostic][orch], [foreign calls](https://github.com/ormastes/simple/pull/14527), [live gateway][live], [spec index][spec] | Test real publication recovery, installed orchestrator, and complete edition coverage with denominators. |

### Correct stale findings
- B1-07 five MIR type-lowering suites contain assertions at the original pin ([example][mir]); execute all five on the installed compiler and record counts.
- B1-01 fourteen directory-TLDR/aspect files contain assertions ([directory][features]); exercise invalidation, single flight, concurrency, allowlist, corruption, warm timing and persisted-receipt reuse.
- DevHub already dispatches messenger; the [send port][messenger] was policy-gated stub at original review; qualify actual provider acknowledgements and room persistence.
- [Typed channel][channel] already exposes checked rejected-value results. Use the checked contract rather than creating a duplicate API.
- [SCV topic contract][topic] and December 7 [live receipt][live] show publication, PR merge and reconciliation; still need durable scheduling, uncertain-result recovery and deployed topology qualification.
- Original [spec index][spec] lists one feature and two warnings; original [API guard][api] counts 639 symbols in 41 export-bearing files. Neither is the installed SDK denominator.
- Simply already has a glass stylesheet, generated homepage, project index, SDN catalogs and pinned proof workflow; extend those owners.

### Astra review of synchronized release delta

Read-only review of 169 commits in `5942f0b5de97..ff6e828e593` (GPT-6.2 Astra, high reasoning). No fresh execution or deployment receipts.

| Change | Plan adjustment |
|---|---|
| [e9f68038829](https://github.com/ormastes/simple/commit/e9f68038829) — SCV pinned on-demand snapshots and SDN read-set revalidation, `src/lib/scv/read_through_snapshot_v1.spl` and unit spec | A10 reuses this snapshot mechanism; compiler admission/unit evidence is not durable queue E2E. |
| [69738f7e22c](https://github.com/ormastes/simple/commit/69738f7e22c) — Caret UTF-8 byte indexing and MCP SDK JSON scanners; `test/01_unit/lib/text/non_ascii_mcp_sdk_scanners_spec.spl` | A8 includes non-ASCII trace payloads; SDK scanner assertions are not browser/CLI workflow qualification. |
| [07239030b32](https://github.com/ormastes/simple/commit/07239030b32) — bootstrap verification flags | A2/C2 use `scripts/bootstrap/bootstrap.shs --verify-only --verify-runtime=<binary>` for selected runtime verification, plus separate clean installed SDK acceptance. |
| [c940a8dd5f2](https://github.com/ormastes/simple/commit/c940a8dd5f2) — package registry acceptance fixes (#782, #784, #785, #786), archive/graph/activation/preflight specs | C1 maps to the existing package acceptance lane rather than duplicating it; rerun the installed package scenarios. |
| [b8872d34b78](https://github.com/ormastes/simple/commit/b8872d34b78) — Zstd decoder, PBKDF2 ABI and library-spec census updates | S2/C3 incorporate current census and provider-specific regressions, not a blanket library coverage claim. |
| [969ded7a413](https://github.com/ormastes/simple/commit/969ded7a413) — seed coverage/text length/CUDA diagnostics and wait-verify shards | C5 distinguishes seed evidence from self-hosted producer results; retain open installed acceptance. |

Astra found no product-path or corresponding cross-product system-spec changes for DevHub, wiki/tracker, mail/messenger, product orchestrator or Simply in this range. Their original open gates carry forward; the separate Simply repository remains at its original review pin. The final three rows are merge-range source observations from the merge owner, not independent Astra findings.

## 2. Developer server ownership and deployment

Deploy DevHub alongside the SCV gateway; no competing domain writers. CLI, browser, semantic API and agents use typed commands and the same authorization. Separate delivery worker, mail listener and host execution agent privilege/restart boundaries. Local single-host and distributed deployments share contracts.

| Component | Write owner and interface |
|---|---|
| DevHub | Bindings, sessions, routing; existing SSO/secrets/grants; authenticated TLS for remote users. |
| Wiki / SPipe LLM wiki | Versioned Markdown in owning scope; raw capture, synthesis, normative docs and evidence distinct; shared resolver, revision-check edit, links and review. |
| Bugs/issues/features | BugDB defect lifecycle, Feature DB capabilities, TestDB runs; issue workflow references those IDs and owns its assigned fields; provider revisions mapped. |
| Messenger | Caret rooms, members, IDs, cursors and authorized outbox; hosted sessions/subscriptions/provider adapters. |
| Mail | Mailbox identity, raw messages, durable spool and recipient outcomes; reuse SMTP/IMAP/MIME/TLS/credentials. |
| Web Caret | TraceGraph and textual DB/proof owners remain authoritative; authorized A2UI projections match TUI and agent snapshots. |
| Orchestrator | Desired state and journal; enrolled agent holds granted execution capability; shared plan/authorize/apply API and reconcile observed state. |
| Queue / GitHub worker | Gateway frozen intent and publication authority; queue leases/attempts/retries; immutable outbox references; distinct notification and trace consumers. |
| Simply/SPM | Simply discovery/rendering; registry identity/version/compatibility/signatures/artifacts; catalog relations to package and receipt. |

SPM roles: local developer, shared team, offline. SDN bindings, secrets by reference, distinct read/edit/wiki promotion/send/publish/execution grants. Enforce attribution and grants on streams, search, attachments, snapshots and cache exports. Operator CLI: startup, doctor, migrations, drain, backup, restore, rollback. Remote outage leaves local development and textual reads usable.

**Wiki correction:** September path wording is historical. Current [SPipe setup guide](../../../07_guide/app/llm/spipe_local_knowledge_setup.md) defines reusable core `SPIPE_HOME=~/.spipe`, private `SPIPE_WORKSPACE=~/spipe`, private common link to core. Preserve pinned legacy/reversed layouts until explicit migration; do not overwrite occupied routes. Retain contradictory claims with sources/applicability; enforce project authorization before retrieval, cache or embeddings. Cite accessible revisions.

## 3. Implementation backlog and acceptance

Labels below are plan keys, not new canonical IDs. Map to existing Feature DB, BugDB, requirement and SSpec IDs; avoid duplicate tracks. Each owner records failed-before evidence where relevant and exact installed results.

| Key / owner | Work and dependency | Required evidence |
|---|---|---|
| A1 SCV/tracking | Join inventory and November IDs to accepted decisions, owners, code, tests, receipts. Separate Git and document dates; classify superseded/delivered/partial/missing/research-only/unverified. | Reproducible disposition of every in-scope initiative at fixed commit; shared tickets referenced. |
| A2 build/release | Installed candidate manifest with compiler, SDK, tool versions, build profile, platform, dependencies, digests; reproduce startup/handoff failures. | Clean install, compiled executed assertion, discovered/executed/skipped counts, exit status, binary ID; zero executions never qualify. |
| A3 DevHub (A2) | Team host with SSO, sessions, project RBAC, service grants, async bounds/cancellation/audit/health and roles. | Two projects/users permitted and denied CLI/browser reads/writes; restart restores sessions or reauthenticates per policy. |
| A4 wiki/SPipe | W0–W6 scope resolution, history/diff/backlinks/search/cited LLM drafts, base revision and conflicts. | Same authorized revision/citations across web/LLM; independent drafts preserved; revocation invalidates cache; explicit normative promotion. |
| A5 tracking/DB | Bugs/issues/features, dependencies/owners/milestones/duplicates/transitions, textual WAL, atomic provisional aliases; separate row/schema/code conflict solvers. | Offline creation and online edits converge or actionable conflict; rebuild index reproduces IDs/status; closure links reproducer, regression and configuration. |
| A6 messenger | Caret rooms/store/outbox, hosted chat/history paging/reconnect/membership revocation/attachments/read status; provider-specific capabilities. | Real two-client exchange, restart preserves order; retry retains one local identity; remote ack or explicit uncertainty; external DB read-only. |
| A7 mail | Authenticated submission, SMTP transfer, spool and mailbox access; TLS/MIME/routing/quota/retry/bounce/IMAP IDs and flags. | Two independent clients/accounts; recovery from interruption, temporary retry and permanent recipient outcome; unauthorized relay denied; restore preserves IDs/content. |
| A8 web Caret | Existing trace query/A2UI, snapshots, feature/layer filters, gaps, evidence drilldown, requirement→research/feature→SSpec→design/code→run/proof. | Failed SSpec shows exact commit, MDSOC+ layer, feature, assertion and bug; distinguish pass/fail/skipped/not run/stale/linked-only; scope beyond 256 paths. |
| A9 orchestrator | Offline plan→reservation→authorization→signing→host submit→reconcile/cancel; CLI/web status/log/events/rollout/rollback; provider capability table and host-held credential. | Real container ID shared CLI/web; one desired generation after restart; recovery and rollback; Linux Podman first, Windows Docker/other advertised providers separately. |
| A10 SCV queue | Durable existing topic publisher worker per §4; fairness, disk budget, backpressure/retention/replay. | Five failures plus real authorized test repository delivery. |
| A11 ops (A3–A10) | Migrations/checkpoints/retention/key rotation/restore; queue age, failed attempts, disk, spool age, index lag, reconcile latency. | Isolated restore with egress disabled verifies aliases/wiki revisions/mail IDs/cursors/trace/outbox before delivery resumes. |

Mail: internal controlled SMTP peer first. Public mail advertising separately gates DNS/MX, SPF/DKIM/DMARC, abuse controls, monitoring and interoperability. Distinguish acceptance, append, remote acceptance and final outcome; lost remote response can be ambiguous. [SMTP](https://www.rfc-editor.org/rfc/rfc5321), [submission](https://www.rfc-editor.org/rfc/rfc6409).

## 4. Durable SCV → GitHub delivery

1. Admit existing prepared candidate, request/repo ID, expected base/head, candidate OID, frozen tree and policy. Durable enqueue before acknowledgement. If separate stores, tail source transaction and checkpoint replayable cursor after admission.
2. Schedule per repo/ref, fenced expiring leases, attempt history, capped retries and fairness. Full in-process channel returns value; durable job remains pending.
3. Revalidate admitted scope/base, deterministic topic, guarded ref write, single mutation owner, readback repo/OID. Different OID is conflict, uncertain result reconciles before mutation. Respect provider limits.
4. Record remote observation with identity/time; topic publication, PR review, observed merge, validated acceptance and native import are distinct. Validate required checks, ancestry and merged tree. Webhooks are verified/deduplicated reconciliation hints; catch-up sweep repairs missed deliveries.
5. Operator depth/age, pause, failures, dead letters, read-only view and audited replay retain operation ID. Distinguish denial/conflict/transient/ambiguity.

| Failure | Expected |
|---|---|
| After durable admission before dispatch | Original job/digest discovered on restart |
| Remote write succeeds, response lost | Exact readback; original job receives one published result |
| Lease expires during old worker | Stale worker cannot commit newer state or destructively overwrite ref |
| Base/ref advances | Conflict in Caret; new authorization required for rebase |
| Outage/rate limit + duplicate webhook | Local work continues within capacity, bounded ordered retry, one observation per delivery, catch-up sweep |

See [topic writer][topic], [live receipt][live], [GitHub App guidance](https://docs.github.com/en/apps/creating-github-apps/about-creating-github-apps/best-practices-for-creating-a-github-app).

## 5. Language and library specs

Extend existing spipe_docgen, SSpec and export owners. One edition manifest per language release and one installed API manifest per SDK/profile. General normative rules are not inferred solely from isolated examples.

| Key | Work | Release test |
|---|---|---|
| S1 language | Inventory grammar/semantics: names/imports/macros, inference/types, ownership/lifetime/mutation, control/errors, concurrency, unsafe/SFFI, layout, editions. Stable anchors and accepted decisions. | Supported clauses have sources, normative rule, positive/negative cases or justified N/A; separate result each execution mode. |
| S2 stdlib/packages | Installed exports/reexports/overloads/traits/profile implementations; signatures, ownership/allocation/blocking/cancellation/errors/target/stability/examples/aliases. | Bidirectional installed export comparison; canonical sections, empty project examples; exclusions justified. |
| S3 SPipe/wiki | Reviewer evidence bundle: pinned clause/API, decisions, code, profiles, history, tests and latest run; quote, class, counterexample, proposed fix, owner, confidence. | Fabricated API, contradiction, missing negative case and stale result yield findings; uncertainty routed to owner. |
| S4 maintainer/runner | Fix stale prose, violated contract or wrong oracle in respective owner; ambiguity requires decision. Execute before/after behavioral fix. | Explicit compatibility approval, producer/backend/profile/actual/expected/result; reopen regressions. |
| S5 docgen/Caret | Versioned reference/report and reverse links; separate linked/executed/pass/fail/waived/uncovered denominators. | Deterministic normalized output twice, byte-identical anchors/docs; broken/orphan/stale/unsupported claims fail. |

**Dictionary iteration wording:** accepted insertion order across keys, values, entries and ordinary iteration. Updating an existing key preserves position; remove/reinsert appends; growth preserves survivors. Explicit sort for sorted serialization. Test b,a, update b, enough fillers for growth, remove/reinsert b; a before fillers, b last, matching values. Interpreter/JIT/AOT and claimed runtime modes separately, fallback separately. [Decision][dict].

**Bounded channel wording:** `Sender.try_send_checked(value)` returns unsent value with Full, Closed, UnsupportedTransfer; full may be retried. Legacy send/try_send collapse failures to SendError.Closed(value). Capacity-one test: send A, recover B on Full, receive A, resend B, receive B once, close and recover C as Closed; provider fixture for UnsupportedTransfer and compatibility checks. [Owner][channel]. Apply both to owning docs/SSpec and regenerate; wording review is not engine execution.

## 6. Original release work

| Key / owner | Work | Done |
|---|---|---|
| C1 SPM/SPK/Simply | Existing [registry packages][pkg], authenticated lock replay, declared locked deps policy (repair or fetch), undeclared import add command, ambiguous candidates, same IDE/LSP resolver; distinguish library/tool/SDK/target app. | Cold/cache/offline/frozen, stale/missing lock, missing target/corrupt artifact, interrupted install atomic generation, source/SPK/native receipts. |
| C2 bootstrap/build | Inventory actual release-reachable Python/JS/shell/PowerShell/wrappers/CI/generated/subprocesses; port first-party to Simple/SHS; main SHS entry and minimal documented Phase 1 scripts, SDK runner. | Clean source→self-hosted→installed tools→test→package without external Python/Node/shell tooling after Phase 1; spawned process audit; external samples distinguished. |
| C3 runtime/backend | Resolved HIR, link/symbol/loader maps and registry; include native/embedded/generated C and non-rt names; preserve public rt ABI; pure Simple over SOSIX/nogc async mut. | Matched semantics/ABI/platform stress and C/Simple benchmark before removal; link maps and clean bootstrap no hidden fallback; explicit platform/driver boundaries. |
| C4 correctness/perf | Freeze workload, hardware/flags, cache state, measurement; collections/UTF8/I/O/channels/allocation/startup/services, cancellation/resource release. | Strict faster/equal claim time ratio Simple/C ≤1.00 under agreed confidence procedure (inverse throughput); inconclusive needs data; p95/RSS/size/allocation/regressions by target. |
| C5 trace/tests | Reconcile all source/requirement/research/feature/architecture/SSpec/bug/proof IDs in TraceGraph; review ambiguous links and aliases; incremental local checks/full CI. | Every mandatory behavior reviewed and evidenced or gap; branch/range/property, backend differential, invariants/proofs and positive/negative cases; skipped/dropped explicit. |
| C6 compatibility/release | Support/ABI matrix, producer handoffs, package formats, compiler RC/tool versions pinned separately; signature/provenance/license/rollback/closure. | Two clean reproducible unsigned payloads and final signed identity; upgrade/downgrade/rollback/reinstall every advertised Tier 1 target. |
| C7 MDSOC+ tools | Shared parser/IR/runner/cache/solver/trace/semantic UI/text services; SOSIX/config ownership/async budgets/error codes/help/debug reports; prioritize TODOs by release reachability. | Forbidden dependency caught, reproducible defects; CLI/TUI/web/LLM operation parity; clean SDK build/test/debug/trace/spec/install. |

Carryovers: B9-01 A2UI, B9-04 decorator default/strict conformance; B9-02/03 SOSIX host replacements, restart and installed Phase 4; B9-05 actual two-process display/input; B9-06 inference/specialization/safe any/thin SFFI by profile. B11-10/12 compiler/tools, B12-05/06 registry/SCV, B12-08 SSO. GPU/mobile/browser gate only advertised combinations. Preserve original [ledger][nov]. Reuse Carbon pack graph, qualification receipt and release authority; do not add duplicate scheduler or manifest. **C7 baseline audit:** the synchronized checkout fails compiler-sync-io audit with 12 violations (sync-library imports in compiler common/frontend/HIR/semantics/backend/driver and app CLI/I/O, blocking-runtime imports in MIR/backend/driver/app CLI). No source, script or configuration changed in this documentation lane. Track the existing failures as release gaps, not document regressions; do not relax the baseline to make the audit green.

## 7. Simply home, every project and every public tool

At [Simply pin][simply], existing docs/index.html, projects.html and glass.css; [release descriptor][simply-release] pins Simple v1.0.1-beta.1 at 62eada434c05, distinct from Simple source review and project revision.

- Home: genuine workflow screenshot, concise purpose, search, projects/tools/install, evidence next to release.
- Projects: stable proposed projects/<project-id>/, name/purpose/theme capture/surfaces/install or source/example/release/dependencies/spec/issues/verification; redirects for aliases.
- Tools: proposed tools/<tool-id>/, invocation/result/package/version/platform/parent/related tools; enumerate installed entrypoints including embedded tools, aliases canonicalized.
- Extend existing SimpleOS-derived [glass theme][glass] blue/violet accents, readable opaque code panels, contrast, focus, margins, responsive typography, light/dark/system/reduced motion, 320 CSS px and keyboard usability. Shared theme token version; selectable terminal text.

All 21 original [catalog][catalog] IDs, grouped by capture assignment:

| Projects | First qualified capture |
|---|---|
| simple, simple-llm-cli-tools, svllm | compiler build/test, real tool result, supported inference fixture |
| simple-ide, simple-browser, simple.nvim, simple_obsidian_tools | symbol navigation, rendering, plugin action or note lookup |
| simple-os, simple-baremetal, simple-qemu, simple-riscv, simple-mllvm-qemu-rtl | supported sample; actual hardware/emulator/simulated RTL labelled |
| simple-erp, simple-ubs, simple-restaurant, simple-payment, simple-spostgre | synthetic transaction/query and result |
| simple_cuda_example, simple_deeplearning_study, simple_game, simple_cmake_tutorial | documented sample, device output/result/scene/build |

Tool candidates SPM, SCV, DevHub, Caret, orchestrator, compiler, build/test, docgen, debugger, T32 CLI, LSP; resolve actual names/packages before publication. Compare generated IDs to catalog and entrypoint inventories separately; additions enter capture queue.

| Key | Work | Acceptance |
|---|---|---|
| P1 catalog (C1) | Join project/tool/package/release/repo/entrypoint/platform/availability/evidence; generate routes; port existing generators to Simple/SHS with output parity (C2). | One page per public ID; alias redirects; source-only labelled; SPM offered commands resolve artifact. |
| P2 theme (P1) | Shared tokens/hierarchy/frames and explicit product capture setting. | Home, GUI, CLI, service light/dark mobile/desktop; contrast/compositing, keyboard, wrapping, reduced motion. |
| P3 product (A2,P2) | Launch pinned installed product, versioned fixture, themed SSpec workflow and semantic ready event; real GUI/web capture, terminal+transcript, service admin workflow, library example output. | Project/tool, app/SDK rev, package/theme digest, workflow/fixture, platform/viewport, result/time/media digest/alt text, sanitized fixture. |
| P4 site CI (P1–P3) | Separate site baselines for all detail routes and home; pin browser/fonts/viewport/theme/scale; controlled image comparison. | All routes light/dark, representative mobile/desktop; template changes rechecked; missing capture/link/unreadability/wrong theme/overflow caught. |
| P5 release (C6,P4) | Publish versioned media+HTML after links/accessibility/package/evidence; responsive/lazy media, history addressable. | Simply→project→tool→verified install→same workflow; blocked or last-verified labelled honestly. |

Example captures: IDE symbol lookup and test result; DevHub synthetic bug/SSpec and same Caret issue; orchestrator actual container ID and rollout; SPM locked resolution. Product capture and site regression screenshot have independent provenance.

## 8. Delivery sequence and decision

| Milestone | Depends | Demonstration |
|---|---|---|
| M0 baseline | Original inventory | A1–A2, scope/links, installed binary ID, support matrix, exact denominators |
| M1 collaboration | M0 | A3–A5/A8, first S1–S5 clauses, wiki+bug+reviewed fix+real Caret test |
| M2 delivery | M0/SCV grants | A10 crash/readback/drain; A5 aliases; distinct enqueue/publish/merge/accept receipts |
| M3 services | M1/host+transport | A6–A7/A9 real chat/mail, independent retrieval, deployment restart convergence |
| M4 ecosystem | M0, parallel M1–M3 | C1–C7, S1–S5, P1–P5, clean bootstrap/C retirement/perf, manuals and themed pages |
| M5 candidate | M1–M4/A11 | Clean advertised hosts, restore, frozen offline install, conformance/failure runs, package/page/capture alignment |

Record revision, package/toolchain digest, fixture, OS/arch/backend/profile, action, timing, assertions, status, evidence and owner. Mandatory failure/block/substituted producer/missing current receipt prevents qualification. Partial target/product status remains visible. Blocked pages may document the block, not claim qualification.

### Immediate queue
1. Attach refreshed B1 findings and execute MIR/TLDR suites on same installed candidate.
2. Land checked-send and dictionary ordering owning docs/SSpec, regenerate manuals and Caret coverage.
3. DevHub textual issue/wiki to web Caret; concurrent edits, cross-project denial, web/CLI parity.
4. Durable SCV worker, interrupt after remote write, recover original identity by readback in authorized test repo.
5. Real captures starting Simply home, IDE, SPM, orchestrator; all routes from full inventory.
6. Independently qualify mail/messenger/container providers; complete runtime replacement, package compatibility and platform gates before promotion.

## Source map (original review pins)

Earlier saved designs complement these repository records:
- [Production readiness](https://chatgpt.com/library?file_id=libfile_fde3_f-8f0e3ab2ddb08191bc76852b46b8c542_d42b59d4f8f08191864ae013c9e4242e&account_id=personal) · [Caret trace](https://chatgpt.com/library?file_id=libfile_fde3_f-27e307c1e4fc81919aca3b9f109cac15_d42b59d4f8f08191864ae013c9e4242e&account_id=personal)
- [Developer hub and messenger](https://chatgpt.com/library?file_id=libfile_0d07cbaa5df08191b0a735d457ae9dcf&account_id=personal) · [Distributed textual DB](https://chatgpt.com/library?file_id=libfile_6bcc022357408191a4a45f51bebcaf98&account_id=personal)
- [Bootstrap and release separation](https://chatgpt.com/library?file_id=libfile_fde3_f-84da934a90688191944eb6cf5c1a7771_d42b59d4f8f08191864ae013c9e4242e&account_id=personal) · [SPK completion](https://chatgpt.com/library?file_id=libfile_fde3_f-787671325ffc819189569b2fc2a11e98_d42b59d4f8f08191864ae013c9e4242e&account_id=personal) · [Shared app infrastructure](https://chatgpt.com/library?file_id=libfile_fde3_f-a3b5a990b3b481919a798201060c19d4_d42b59d4f8f08191864ae013c9e4242e&account_id=personal)

[simple]: https://github.com/ormastes/simple/tree/5942f0b5de97677e47caa25d7e311b9b42ab5ff6
[simply]: https://github.com/ormastes/simply/tree/11a58e7713f61c6a11e3ebe49444dff890fea747
[nov]: https://github.com/ormastes/simple/blob/5942f0b5de97677e47caa25d7e311b9b42ab5ff6/doc/09_report/november_2026_plan_research_audit_2026-12-06.md
[wiki]: https://github.com/ormastes/simple/blob/5942f0b5de97677e47caa25d7e311b9b42ab5ff6/doc/01_research/local/spipe_scope_aware_llm_wiki_2026_09_09.md
[wiki-plan]: https://github.com/ormastes/simple/blob/5942f0b5de97677e47caa25d7e311b9b42ab5ff6/doc/03_plan/agent_tasks/spipe_local_knowledge_setup.md
[textdb]: https://github.com/ormastes/simple/blob/5942f0b5de97677e47caa25d7e311b9b42ab5ff6/doc/01_research/app/tools/scv/simple_distributed_textual_databases_scv_jj_github_2026-09-13.md
[bug]: https://github.com/ormastes/simple/blob/5942f0b5de97677e47caa25d7e311b9b42ab5ff6/doc/01_research/infra/spipe/spipe_bug_management_debug_knowledge_evidence.md
[solver]: https://github.com/ormastes/simple/blob/5942f0b5de97677e47caa25d7e311b9b42ab5ff6/doc/03_plan/app/tools/scv_sdn_solver_gateway_master_plan_2026-10-26.md
[survey]: https://github.com/ormastes/simple/blob/5942f0b5de97677e47caa25d7e311b9b42ab5ff6/doc/01_research/app/devhub/service_interface_survey_2026-10-31.md
[caret]: https://github.com/ormastes/simple/blob/5942f0b5de97677e47caa25d7e311b9b42ab5ff6/doc/03_plan/app/llm_caret/caret_suite_final_ui_extension_traceability_plan.md
[orch]: https://github.com/ormastes/simple/blob/5942f0b5de97677e47caa25d7e311b9b42ab5ff6/doc/03_plan/agent_tasks/orchestrator_native_qual_diag_20261204.md
[live]: https://github.com/ormastes/simple/blob/5942f0b5de97677e47caa25d7e311b9b42ab5ff6/doc/08_tracking/evidence/scv_gateway_live_deploy_verify_2026-12-07.sdn
[spec]: https://github.com/ormastes/simple/blob/5942f0b5de97677e47caa25d7e311b9b42ab5ff6/doc/06_spec/README.md
[mir]: https://github.com/ormastes/simple/blob/5942f0b5de97677e47caa25d7e311b9b42ab5ff6/test/01_unit/compiler/50.mir/mir_lowering_types_table_spec.spl
[features]: https://github.com/ormastes/simple/tree/5942f0b5de97677e47caa25d7e311b9b42ab5ff6/test/03_system/app/compiler/feature
[messenger]: https://github.com/ormastes/simple/blob/5942f0b5de97677e47caa25d7e311b9b42ab5ff6/src/app/devhub/cmd_messenger.spl
[channel]: https://github.com/ormastes/simple/blob/5942f0b5de97677e47caa25d7e311b9b42ab5ff6/src/lib/nogc_sync_mut/concurrent/typed_channel.spl
[topic]: https://github.com/ormastes/simple/blob/5942f0b5de97677e47caa25d7e311b9b42ab5ff6/doc/05_design/scv_gateway_github_topic_v1.md
[api]: https://github.com/ormastes/simple/blob/5942f0b5de97677e47caa25d7e311b9b42ab5ff6/doc/08_tracking/api_surface/README.md
[dict]: https://github.com/ormastes/simple/blob/5942f0b5de97677e47caa25d7e311b9b42ab5ff6/doc/07_guide/language/dict_iteration_order.md
[pkg]: https://github.com/ormastes/simple/blob/5942f0b5de97677e47caa25d7e311b9b42ab5ff6/doc/03_plan/agent_tasks/simple_registry_package_distribution.md
[catalog]: https://github.com/ormastes/simply/blob/11a58e7713f61c6a11e3ebe49444dff890fea747/data/projects.sdn
[simply-release]: https://github.com/ormastes/simply/blob/11a58e7713f61c6a11e3ebe49444dff890fea747/data/simple_release.sdn
[glass]: https://github.com/ormastes/simply/blob/11a58e7713f61c6a11e3ebe49444dff890fea747/docs/glass.css
