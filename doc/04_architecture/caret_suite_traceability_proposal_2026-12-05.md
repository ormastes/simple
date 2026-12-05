# Caret Suite traceability: research, architecture and implementation plan

**Decision proposal · 5 December 2026**  
**Repository baseline:** `ormastes/simple`, `release/1.0.0`, [70539ada9444](https://github.com/ormastes/simple/commit/70539ada944442c96bc4d59261dce18b48a6888b). Findings below come from source inspection. Runtime behavior, current branch-protection settings and performance require qualification on the implementation candidate.

## 1. Decision and first delivery

Use the existing TraceGraph to answer three questions in Caret: **Why does this behavior exist? Which code and public interfaces implement it? What evidence verifies it on this revision and target?** Keep the authoring workflow in SPipe, architecture membership in MDSOC, observations in TestDB and defect lifecycle in BugDB. Caret and Slop display these facts through shared queries.

Ship one complete feature before indexing the entire repository. A small queue or controller feature with a public command, reset path and finite state machine makes a useful pilot. Select a requirement in Caret, navigate back to its draft and research, open its executable acceptance SSpec, inspect its public-interface tests and state coverage, then add a state writer missing its required invariant. The pilot succeeds when Caret names the uncovered writer, CI rejects verification, and an unrelated warm build pays no documentation-scanning cost.

## 2. Research findings on the release branch

| Area | Source-backed finding | Implementation consequence |
|---|---|---|
| Feature inventory | Feature DB already has fields for research, requirements, plan, architecture, design, specs, implementation and tests. Some rows contain empty or placeholder values. [Feature DB](https://github.com/ormastes/simple/blob/70539ada944442c96bc4d59261dce18b48a6888b/doc/08_tracking/feature/feature_db.sdn) | Import records with provenance. Report unresolved fields explicitly. |
| Graph scope | The default query scope registers one trace-feature declaration and a restricted set of add-only authorities. The selected declaration closure is capped at 256 paths. [Scope owner](https://github.com/ormastes/simple/blob/70539ada944442c96bc4d59261dce18b48a6888b/src/app/traceability/snapshot/query_scope_v1.spl) | Add a trusted namespace/owner registry and paged per-feature partitions. A repository-wide view must expose its completeness. |
| Trace semantics | The model has features, requirements, criteria, research, architecture, decisions, layers, bugs, tests, observations, origins and typed edges. [Model](https://github.com/ormastes/simple/blob/70539ada944442c96bc4d59261dce18b48a6888b/src/lib/common/traceability/model.spl) | Extend versioned schemas only for semantics missing from this model. Preserve old readers and distinguish inference from explicit declarations. |
| Caret layout | Wide GUI/TUI place roster, details and composer on the left, active agent session on the right. The extension already registers a trace tree under the Caret container. [TUI](https://github.com/ormastes/simple/blob/70539ada944442c96bc4d59261dce18b48a6888b/src/app/llm_caret/workbench/tui_layout.spl) · [GUI](https://github.com/ormastes/simple/blob/70539ada944442c96bc4d59261dce18b48a6888b/src/app/llm_caret/workbench/gui_page.spl) · [Extension](https://github.com/ormastes/simple/blob/70539ada944442c96bc4d59261dce18b48a6888b/src/lib/editor/extensions/builtin/caret_workbench_ext.spl) | Extend the registered explorer and bind both surfaces to the same selection. |
| Evidence | The default IDE loader opens worktree requirements with empty qualifications. The trace command executor can request TestDB evidence explicitly. The annotation sidecar scans explicit spec roots on worktree previews. [IDE host](https://github.com/ormastes/simple/blob/70539ada944442c96bc4d59261dce18b48a6888b/src/app/editor/trace_view_host.spl) · [Command executor](https://github.com/ormastes/simple/blob/70539ada944442c96bc4d59261dce18b48a6888b/src/app/traceability/query_cmds_main_v1.spl) · [Snapshot builder](https://github.com/ormastes/simple/blob/70539ada944442c96bc4d59261dce18b48a6888b/src/app/traceability/query_snapshot_v1.spl) | Wire eligible observations to the IDE and supply exact-snapshot declaration/SSpec inventories for CI. |
| MDSOC and bugs | Separate queries already count requirement status by dimension and join scenario attempts to modules. Slop supports attaching attempts. Its defect lifecycle tracks validation, regressions and recurrence. [Requirement matrix](https://github.com/ormastes/simple/blob/70539ada944442c96bc4d59261dce18b48a6888b/src/lib/common/traceability/query_matrix_v1.spl) · [Scenario matrix](https://github.com/ormastes/simple/blob/70539ada944442c96bc4d59261dce18b48a6888b/src/app/traceability/query_scenario_matrix_v1.spl) · [Defect lifecycle](https://github.com/ormastes/simple/blob/70539ada944442c96bc4d59261dce18b48a6888b/src/app/slop/defect_lifecycle_v1.spl) | Keep their different denominators visible. Bind real selected attempts and BugDB records. |
| Enforcement | The workspace guard supports staged/ref checks and manifest policy. A certification script compares textual REQ definitions and references, with optional strict failure. The required workflow has a fast diff-based lane. [Guard](https://github.com/ormastes/simple/blob/70539ada944442c96bc4d59261dce18b48a6888b/scripts/check-workspace-root-guard.shs) · [REQ checker](https://github.com/ormastes/simple/blob/70539ada944442c96bc4d59261dce18b48a6888b/scripts/check/cert/check-req-traceability.shs) · [CI](https://github.com/ormastes/simple/blob/70539ada944442c96bc4d59261dce18b48a6888b/.github/workflows/required-gates.yml) | Reuse their entry points. A matching ID in prose can guide migration but cannot qualify a case. |

## 3. SPipe workflow and identity

The existing [SPipe lifecycle](https://github.com/ormastes/simple/blob/70539ada944442c96bc4d59261dce18b48a6888b/doc/04_architecture/spipe_complete_lifecycle.md) records requirement hardening before architecture and fail-first BDD afterward. Add an earlier reviewable acceptance contract, then attach the red execution once the harness exists. One stable scenario ID survives both steps.

| Stage | Recorded relationship | Required at promotion |
|---|---|---|
| Draft requirement | Feature owns the original intent, source, open question and revision. | To enter research, identify the question and owner. A draft may be untested. |
| Research | Finding addresses a draft question or cites an external clause. Record alternatives and rationale. | To accept a finding, give its source locator and conclusion. Preserve rejected findings. |
| Concrete requirements/features | Concrete REQs refine one or more drafts and reference the findings that changed the decision. Features group related behavior. | To approve a REQ, provide measurable criteria, owner and origin. Splits create new IDs; merges retain links to every predecessor. |
| Acceptance SSpec | Named scenarios express the adopted behavior from the feature, research and concrete REQs. Connect scenarios to individual ACs. | To mark acceptance specified, cover each applicable AC with an observable precondition, action and oracle. Include error and boundary scenarios as applicable. |
| Architecture/design | ADR chooses an approach, architecture assigns a component/layer, design binds the contract to symbols, ports, state and writers. | To mark design ready, resolve required architectural and formal obligations. A new discovery can reopen a REQ at a new revision. |
| BDD integration/unit and implementation | Integration cases exercise public contracts; unit cases target branches, values and transitions. The runner records fail-first and later attempts. | To verify a feature, meet its applicable coverage and evidence policy at the selected snapshot, target and build profile. |
| Bug and prevention | Bug links to repro, affected AC/interface/module, fix revision, preventive test or rule, and validation attempt. | Track fixed, verified, closed and reopened separately. Retain the original failing observation and recurrence history. |

**Path and identity rule.** One logical feature key can appear in research, requirements, design and specs. The feature key groups the artifacts; it cannot identify individual requirements. A shared research finding may support two features without being copied. Give ID-bearing sections stable anchors. Record both the original draft and concrete REQ so a reader can ask which promises were narrowed, split, deferred or rejected.

**Worked example (illustrative).** Draft D1 requests reliable controller reset. Finding R1 identifies outstanding commands as a separate risk. D1 refines to Q1, reset returns the queue to idle, and Q2, accepted commands receive a defined completion. Acceptance scenario S1 verifies the observed idle state; S2 exercises reset during a pending command. A later change to Q2 marks S2 and its dependents for review. Q1 and S1 keep their own evidence identities. The common feature path stays stable.

### SSpec, external PDF and generated manual

Support both directions: a reviewed external specification can supply clauses for acceptance scenarios; authored SSpec can generate the readable specification manual. The [NVMe importer](https://github.com/ormastes/simple/blob/70539ada944442c96bc4d59261dce18b48a6888b/src/app/nvme_spec_import/main.spl) consumes local specification text and its [generator](https://github.com/ormastes/simple/blob/70539ada944442c96bc4d59261dce18b48a6888b/src/app/nvme_spec_import/gen_scenarios.spl) emits scaffolds with different strengths of evidence. Generalize the provenance contract:

1. Record PDF edition, digest, clause/table/field identifier, page if known, extraction tool/version and reviewed obligation. Preserve extraction uncertainty and source-access restrictions.
2. Bind the obligation to the AC and scenario. Distinguish manual review, generated scaffold, executable oracle and observed attempt. An assertion that documentation contains a token establishes only that specific fact.
3. Generate manuals from versioned SSpec. Mark output with source digest, generator and generated anchor. CI regenerates affected outputs and compares them. A manual generated from S1 adds no independent acceptance credit.
4. On an edition change, identify changed or removed clauses and flag only dependent obligations for review. Retain prior evidence for historical queries.

## 4. Numbering, ownership and prevention of ad hoc documents

Introduce a proposed idempotent SPipe operation, `spipe artifact ensure`. Input is feature, artifact kind, owner, purpose and request key. Output is an existing file and section, or a reserved identity with canonical destination and template. Begin by importing existing IDs and paths. Keep live references stable through aliases, renames and tombstones.

| Decision | Rule |
|---|---|
| Numbering | Issue human-readable namespace numbers, e.g. REQ-QUEUE-0042, under a stable registry identity. Reserve atomically by namespace with uniqueness on both ID and request key. Retried requests return the same result. Never recycle retired numbers. |
| Concurrent/offline agents | Prefer a single reservation authority when connected. Offline agents use a disjoint leased block or a provisional unique ID. Resolve it transactionally before landing, update references and retain an alias. A common-base “largest number plus one” is unsafe across branches. |
| New section or new document | Default to the existing owner document and allocate a section for an independently traceable record. A new file needs an approved artifact kind, canonical path and distinct owner/purpose. Research alternatives may share a document. New ADRs may have their own files. |
| Folder rules | Start with selected paths under research, requirements, architecture, design, generated specs and test roots. Rules define legal names, templates, folder ownership, allowed contents and output mode. Example template: `doc/05_design/<domain>/<feature>.md`. Apply existing conventions per root and preserve explicit exceptions. |
| Legacy debt | Baseline exact path, record and violation fingerprint. Fail new debt and regressions. Shrink the baseline as records migrate. Generated, vendor, archive and temporary paths have explicit classifications. |
| Policy and authority | Evaluate changes to governance against trusted base policy. A feature declaration can submit claims within its delegated scope. New roots, exemptions and namespace delegations require the designated policy owner. |

**Repair experience.** An agent attempting to create a second reset-design file should receive the rule ID, proposed path, existing owner file and section, and an action to open it. A valid filename with an invented REQ ID still fails. A broken upstream target points to all affected downstream cases. Avoid mass inserting REQ comments into private helpers; use component ownership and typed symbol mappings, with explicit links for behavioral exceptions.

## 5. Shared architecture and Caret interaction

```mermaid
flowchart TD
  A[SPipe declarations and source docs] --> G[Snapshot trace graph]
  B[MDSOC and compiler symbols] --> G
  C[SSpec case definitions] --> G
  G --> Q[Scope and qualification query]
  D[TestDB and coverage receipts] --> Q
  E[BugDB and formal receipts] --> Q
  Q --> V[Caret and Slop]
  Q --> T[CLI, MCP and CI reports]
```

Use typed, versioned records with these minimum keys:

| Record | Identity and evidence |
|---|---|
| Artifact or section | Stable ID, kind, owner, lifecycle, feature memberships, snapshot, content digest and locator. |
| Relationship | From/to IDs, relation kind, declaration or extraction rule, source span, authority and revision. Preserve unresolved/conflicting claims for diagnosis. |
| Obligation | AC, test level, target applicability, required cases/bins/properties, policy revision and reviewed exclusions. |
| Attempt | Scenario/case/parameter ID, attempt ID, snapshot and definition digest, target/backend/configuration, outcome, capture completeness and artifact digests. |
| Selection | Repository, snapshot, graph generation, selected entity, worktree or agent, optional attempt, step and target. Share this selection across GUI, TUI, SPipe links and MCP queries. |

Keep TestDB as observation writer, BugDB as defect writer and SPipe as workflow owner. Publish immutable graph generations atomically. A failed or cancelled refresh can display the last successful generation with its identity and stale flag. Deduplicate module counts by canonical ID across feature memberships. Read historical sources from their selected snapshot and show an explicit missing-source state.

### Screen design

| Surface | Content and interaction |
|---|---|
| Left control column | **Agents / Trace** tabs, selected worktree and scope. Trace opens a feature tree with draft, research, REQs, ACs, architecture, design, bugs and tests. Selecting an agent can scope a preview; pinning a revision preserves an ongoing review. |
| Right workspace | Preserve **Session** and add **Evidence**. Evidence opens the selected artifact, revision, status and repair action. Back returns to the same selection and filters. Use the same selection in a compact TUI drawer. |
| Feature lifecycle table | One feature per row, with separate columns for approved requirements, specified ACs, passed acceptance, unit branches/values, public integration contracts, open bugs, proof obligations and last eligible revision. Show numerator, denominator, target and unknown counts. |
| Requirement inspector | Upstream draft, findings and source clauses; downstream scenarios, architecture, design, implementation, coverage and bugs. Select an edge to see who asserted it and where. Offer bounded forward and reverse graph navigation. |
| Scenario → MDSOC | Feature × layer table for one attempt, with independent declared, changed, observed, failed-check and architecture-violation overlays. Selecting a cell lists canonical modules and pinned sources. Selecting a step highlights only hits attributable to that step. |
| Timeline and formal details | Ordered Given/When/Then transitions, expected/observed output, assertions, traces and counterexamples. Display capture off, partial capture and no hit under complete capture distinctly. Separate scenario result from formal result. |
| Bug or change review | Navigate from changed module to affected interfaces, scenarios, bugs, previous failures and regression attempts. Show inferred impact separately from observed runtime hits. |
| CLI/MCP/SPipe | Reuse existing list/show/refs/missing/matrix/links/explain/diff/report and TestDB query owners. Publish the same scoped result in SDN and render a human-readable table. No client calculates its own verification verdict. |

## 6. Coverage model and target policy

Each coverage record carries **metric, target, eligible denominator, observed numerator, exclusions with rationale, source revision and completeness**. A missing inventory yields unknown coverage. Keep raw counts when a denominator is zero; label reviewed non-applicability explicitly. Drill down to individual missing cases.

| Level | Inventory and proposed target | Required evidence |
|---|---|---|
| Acceptance | Applicable ACs/normative obligations mapped to observable scenarios. Account for every applicable AC before feature verification. | Definition, oracle and current passing attempt for every required scenario/parameter. Display clause→AC mapping coverage separately. |
| Unit branch | Reachable decision outcomes by module and build configuration. Configure per-feature threshold; require all designated critical outcomes or a reviewed unreachable rationale. | Instrumented branch IDs and hit counts. Keep MC/DC separately where policy requires it. |
| Unit value/range | Define legal partitions, both boundaries, adjacent out-of-range values, enum cases, reserved patterns and required cross-products. | Oracle result per bin; sampled partitions and exact finite enumeration have distinct labels. |
| RTL/VHDL | For small domains, target every applicable value, reachable FSM state, legal transition and designated state × input combination. Include reset/clock semantics and a declared policy for unknown/high-impedance values. | DUT observation and scoreboard/assertion per obligation. Show unreachable proof or rationale separately. Record simulator, configuration and capture mode. |
| Integration | Inventory the complete **target-visible public surface** from exports/ports/protocol metadata. For each operation, enumerate applicable success, error, ordering, reset and interoperability contracts. Target 100% of applicable public contracts exercised and checked. | A test through the public boundary with the relevant provider and an externally observable oracle. Show both operation reach and contract coverage. |
| Formal | Count required properties, source bindings, writers, assumption discharges and model/proof receipts. | Configuration-specific proof, check, monitor, replay and unsupported outcomes. |

A two-bit command exercised at all four values while idle gives **4/4 binary input values**. For a controller with three reachable states where all commands apply in each state, the same run covers **1/3 states and 4/12 state–command pairs**. Transition coverage also needs the observed destination. For a wide datapath use explicit partitions and formal properties or reduced models; record each claim’s domain so a reduced model cannot earn full-width exhaustive simulation credit.

## 7. Lean, TLA+ and generated assertions

After design identifies state ownership, bind each required scenario property to its model predicate, implementing symbols, initialization sites, state writers, calling assumptions and target profile. Extend the existing [MIR binding and writer analyzer](https://github.com/ormastes/simple/blob/70539ada944442c96bc4d59261dce18b48a6888b/src/compiler/50.mir/scenario_property_binding_v1.spl), [formal receipt owner](https://github.com/ormastes/simple/blob/70539ada944442c96bc4d59261dce18b48a6888b/src/compiler/00.common/assurance/formal_receipt.spl) and TLC runner/replay paths.

1. **Classify** a property as precondition, state invariant, transition rule, postcondition or temporal property. Store its stable ID, assumptions, state abstraction and proposition digest.
2. **Bind and generate.** For the executable subset, generate checked entry conditions, postconditions, or invariant checks after initialization and at complete observable transitions. For VHDL, specify clock edge, reset polarity, sampling phase and simulation/synthesis profile. Keep multi-write atomic transitions intact.
3. **Check assumptions.** Identify the caller guarantee, boundary validator, active monitor or reviewed environmental assumption for each premise. A premise used in a proof must remain visible at the implementation boundary.
4. **Evaluate evidence.** Lean records theorem, proposition match and trust audit. TLC records model/configuration, explored bounds, assumptions/fairness and result. Preserve counterexample traces and replay through concrete projections when available. General liveness requires an appropriate temporal check; translating it to a single instantaneous assertion would change its meaning. [TLC model scope](https://lamport.azurewebsites.net/pubs/spec-and-verifying.pdf)
5. **Gate and display.** For profiles requiring implementation assurance, an unbound writer, uncovered reset path, stale theorem, missing required monitor or unsupported translation yields a named diagnostic at the owning symbol. Display model checked, theorem proved, assertion emitted and assertion exercised independently. Keep heavyweight collection opt-in outside analytic or expressly instrumented profiles.

## 8. Enforcement without slowing ordinary builds

Use one rule implementation with separate adapters for Caret lint, SCV record/freeze and CI. Introduce a small versioned policy registry referencing existing manifests. Scope each rule by path, artifact kind, lifecycle transition and profile.

| Gate | Inputs and work | Result |
|---|---|---|
| Caret / LSP | On create, rename or metadata edit, validate the path and record against the local registry. | Early diagnostic with existing owner, allocator or repair action. |
| SCV | At record/freeze, use the existing changed-path stream. Check additions/copies and rename destinations, metadata edits and incoming references on deletion/rename. Evaluate staged bytes for staged snapshots; support the native SCV delta when Git is absent. | Fail known violations before publication. For private preview, retain an explicit incomplete state if the required index is unavailable. |
| Required PR CI | Independently reconstruct base/candidate IDs and inspect exact blobs, including paths absent from sparse checkout. Validate changed roots and dependent obligations. Recheck policy, allocator and namespace changes using trusted policy. | Reject violations, incomplete mandatory checks and unregistered exceptions. Publish structured diagnostics with candidate identity. |
| Merge / landing | Re-evaluate uniqueness and relevant relations on the actual combined candidate. If GitHub merge queues are enabled, wire the required workflow to the merge-group event. | Prevent two individually valid allocations/edits from colliding at landing. [GitHub merge queue guidance](https://docs.github.com/en/repositories/configuring-branches-and-merges-in-your-repository/configuring-pull-request-merges/managing-a-merge-queue) |
| Analytic / release | Full inventory, obligation reconciliation, heavy test/proof runs, generated-doc reproducibility, and periodic incremental/full equality checks. | Enforce the selected release policy and retain receipts; ordinary compile/link remains independent. |

**Fast-path algorithm.** Use the supplied delta and a precompiled prefix matcher. For each governed path, consult its ID, owner, reverse references and negative lookups. A new conflicting owner can invalidate a previously unique mapping. Index tracked source/spec/manifest dependencies as well as document paths. An unrelated source edit may bypass filename checks; an edited exported interface still invalidates the right evidence asynchronously. Broaden invalidation for schema/rule/registry changes. Bound each dependency closure; a budget overflow requires an explicit full audit or incomplete result.

**Cache key.** Bind the validated tree or SCV snapshot, policy/registry/schema/checker versions, artifact digests, dependency membership and parent generation. Publish only a complete generation using atomic replacement. Do not treat an old worktree result as approval for a staged or merged tree. CI independently establishes its trusted inputs.

**Build budget.** Ordinary compile/link never launches the documentation validator. A build that performs SCV capture may use an in-process prefix check and reuse validation. Measure no-op build, one unrelated source edit, governed document edit, registry edit and concurrent agent snapshots with the same source and cache state, with and without the guard. Record median/p95 wall time, added process count, docs opened, CPU and peak RSS. Acceptance targets: zero new processes and zero doc reads on warm unrelated builds; no detectable ordinary compile/link regression beyond measured baseline noise. Test cold-start and cache-miss costs separately. The existing CI fast lane aims at under a minute; measure incremental trace cost within that budget before making it mandatory.

### Proposed diagnostic contract

| Example code | Failure | Action |
|---|---|---|
| TRACE-PATH | Illegal filename or second canonical document | Open existing owner section or allocate the appropriate artifact. |
| TRACE-ID | Duplicate, invented, retired or provisional landing ID | Resolve reservation or apply recorded alias. |
| TRACE-REF | Dangling/conflicting relationship after a move, deletion or split | Show surviving source and unresolved target. |
| TRACE-STAGE | Promotion without a required scenario or document decision | List outstanding obligations and their owner. |
| TRACE-EVIDENCE | Stale digest, incomplete capture, wrong target or missing oracle | Show mismatch and exact applicable run request. |
| TRACE-FORMAL | Required assumption/writer/invariant has no accepted binding | Show symbol, missing check and affected properties. |

## 9. Rollout, migration and acceptance

| Phase | Primary owners and delivery | Exit evidence |
|---|---|---|
| 0. Baseline | Traceability + SPipe inventory one feature and measure present build/SCV behavior. Import existing IDs read-only. | Reproducible list of resolved, ambiguous and missing records for a pinned revision. |
| 1. Govern creation | SPipe allocation, folder rules, changed-path checker, Caret repair action. Run in advisory mode; baseline historical violations. | Two agents race for the same ID; retry and offline reconciliation produce one canonical result. |
| 2. Enforce landing | SCV and required CI call shared validator, operate on exact snapshots and enforce new debt. | Hooks bypassed locally still fail in CI; sparse checkout and merge collision fixtures give the correct verdict. |
| 3. Connect Caret | Workspace selection, left Trace tab, evidence pane, TestDB qualifications, matrices, BugDB and generated-manual navigation. | One real scenario displays identical IDs, counts, provenance and missing items in GUI, TUI, CLI and MCP. |
| 4. Coverage and formal | Public-interface denominator, instrumented branches/ranges, RTL state/transition capture, Lean/TLC bindings and generated checks. | The pilot reproduces both a failing behavior and an unbound writer, then qualifies the corrected candidate. |
| 5. Expand | Register further feature namespaces incrementally, test graph invalidation, benchmark at repository scale and qualify release policy. | Full audit agrees with incremental output; measured build and SCV budgets hold. |

**Acceptance SSpec journeys.** Exercise public entry points with independently checked outputs. Use unit fixtures for isolated rules and integration fixtures for component boundaries.

| Journey | Observable result |
|---|---|
| A draft splits after research; its feature path moves | Both REQs retain the original intent and finding. Old links resolve through stable identity. |
| Two agents request the same artifact; a third invents a valid-looking filename | Retries resolve to one owner. SCV and CI reject the unregistered creation and identify the repair destination. |
| A registered file is deleted while its consumer is unchanged | The dependent reference fails on the exact candidate. A raw Git push cannot bypass required CI. |
| A PDF clause becomes an SSpec scaffold and manual | The clause is mapped, the manual opens at the correct anchor, and behavioral coverage stays pending until a meaningful oracle runs. |
| A public API gains an error path on one backend | The target denominator increases. Other backends retain their inventories. A successful happy-path run leaves one visible missing contract. |
| An SSpec passes but instrumentation is disabled | Acceptance outcome reads pass; architecture hits read not collected. A partial page displays its continuation/completeness. |
| Two features share an executed module | Both MDSOC cells link to the module; aggregate distinct-module count includes it once. |
| A VHDL run exercises every command only in idle | Caret shows 4/4 values, 1/3 states and 4/12 applicable crosses for the example model. |
| A new reset writer bypasses a generated invariant | Analytic verification identifies the source site even if existing functional tests pass. A matching proof, emitted check and observed check each retain their own status. |
| An old passing run arrives after switching agent/revision | The active view keeps its selection; the old attempt is accessible only in its own history. |
| A counterexample reproduces a closed bug | BugDB shows the prior fix and current failing attempt; regression recurrence is visible from the affected AC. |
| The trace index is missing, stale or corrupt | Preview reports incomplete; mandatory CI cannot return clean. Rebuilding yields the same graph as a cold audit. |
| A developer runs an unrelated warm build | Benchmark confirms measured fast-path criteria and records SCV capture separately from compiler/linker time. |

**Completion criterion.** From either Caret surface, a reviewer can select a real acceptance scenario and inspect its origin, design, implementation, coverage gaps, formal bindings and current evidence. An agent attempting an unregistered document or unsupported lifecycle promotion receives the same actionable diagnostic in SCV and CI. These claims require source-matched runtime receipts and measured build results before rollout.
