# Simple — Deterministic Architecture for AI Development

## Final consolidated architecture, DSL, TLA+ backend and implementation design

**Date:** 2026-11-30 (Asia/Seoul)  
**Document status:** Final consolidation of the conversation; proposed architecture for repository review  
**Scope:** Frontend, interpreter, domain plugins, extensible backends, STile, TLA+/TLC, Lean, runtime invariants, MDSOC+, SSpec, SDoctest, build runner, LSP/MCP, Caret and admission policy.

This document replaces the earlier conversational proposals and the domain/backend DSL amendment with one self-contained design. It preserves the user's decisions: a slim frontend, readable DSLs, independently extensible backends, shared Lean/TLA+ specification grammar, diagnostic-only full runtime invariant scans, sound incremental checks, and permanent prevention of recurring AI coding defects. Accepted repository ADRs remain authoritative until deliberately revised.

**What was done for this revision:** the preceding reports and amendment were reconciled; important repository and primary-tool documentation were checked; a native TLA+ build-runner model was executed with SANY/TLC and four negative controls. The Simple plugin, exporter, CLI, Lean integration, runtime monitors and repository documentation changes below are implementation designs. They have not been implemented or qualified by producing this document. Appendix A contains the exact tested model, configuration and results.

## Contents

1. [Executive decisions](#1-executive-decisions)
2. [Repository baseline and research](#2-repository-baseline-and-research)
3. [Architecture and ownership](#3-architecture-and-ownership)
4. [Grammar and frontend rebuild policy](#4-grammar-and-frontend-rebuild-policy)
5. [Common verification DSL](#5-common-verification-dsl)
6. [Semantic IR and backend comparison](#6-semantic-ir-and-backend-comparison)
7. [Concrete TLA+ backend design](#7-concrete-tla-backend-design)
8. [Lean backend and proof binding](#8-lean-backend-and-proof-binding)
9. [Diagnostic and incremental runtime invariants](#9-diagnostic-and-incremental-runtime-invariants)
10. [Domain and backend package SDK](#10-domain-and-backend-package-sdk)
11. [Early validation and diagnostics](#11-early-validation-and-diagnostics)
12. [Incremental compilation and evidence reuse](#12-incremental-compilation-and-evidence-reuse)
13. [Cost profiles and performance](#13-cost-profiles-and-performance)
14. [STile (Simple Tile) and backend DSL extensions](#14-stile-simple-tile-and-backend-dsl-extensions)
15. [Executable architecture and MDSOC+](#15-executable-architecture-and-mdsoc)
16. [AI development and defect prevention](#16-ai-development-and-defect-prevention)
17. [Simulation and test adequacy](#17-simulation-and-test-adequacy)
18. [Evidence, protected verification and admission](#18-evidence-protected-verification-and-admission)
19. [LSP, MCP, Caret and the feature map](#19-lsp-mcp-caret-and-the-feature-map)
20. [Subsystem verification priorities](#20-subsystem-verification-priorities)
21. [Repository documentation and design updates](#21-repository-documentation-and-design-updates)
22. [Implementation roadmap and bootstrap](#22-implementation-roadmap-and-bootstrap)
23. [Acceptance criteria](#23-acceptance-criteria)
24. [Metrics, risks and limits](#24-metrics-risks-and-limits)
25. [Glossary](#25-glossary)
26. [References](#26-references)

[Appendix A — Executed TLA+ model and reproduction](#appendix-a-executed-tla-model-and-reproduction)

## 1. Executive decisions

### 1.1 The architecture to build

Simple should turn important engineering decisions into enforceable constraints and qualifying evidence. This applies equally to human and AI-generated code. The compiler's ownership of language semantics, the architecture system's ownership of permitted composition, and an independent admission authority together create the foundation.

| Decision | Required behavior |
|---|---|
| Slim core | Core parsing, typing, ownership, essential effects and safety remain in the frontend. |
| Readable DSLs | Use existing libraries, trailing blocks and custom-block facilities; keep concise model syntax in a domain package. |
| One generic seam | Complete a generic capture/dispatch contract only where existing facilities are insufficient. Do not add one core AST variant per domain. |
| Backend extensions | Allow independently versioned, explicitly scoped backend dialects within a domain. |
| Common specification | Share supported predicate/transition semantics among Lean, TLC, runtime checkers and SSpec. |
| Concrete TLA+ provider | Implement an isolated, version-pinned SANY/TLC backend, followed by the common DSL exporter and trace binding. |
| Diagnostic-only full scans | Optional whole-state runtime invariant evaluation occurs only in diagnostic runtime. |
| Incremental production checks | Production uses qualified local/delta/index checks with a valid baseline and complete mutation coverage. |
| Early failures | Unknown required attributes, missing lowerings, unsupported semantics and incompatible packages fail at the earliest authoritative stage. |
| Default deep diagnostics | Diagnostic builds and default lint select applicable affected C2/C3 analysis automatically, within explicit budgets. |
| Existing assurance authority | Extend current receipts and FormalStatus; never create a competing “verified” boolean. |
| Protected acceptance | Implementation agents cannot weaken the policy or executable verifier that admits their own change. |
| Measured cost | No unused providers or per-node verifier callbacks on ordinary compilation; measure overhead and total worker memory. |
| Defect prevention | Reproduce, identify the cause, fix it, and add the cheapest reliable lasting guardrail. |

**A domain plugin can prevent repeated frontend changes.** This holds when the new feature fits the qualified generic capture, semantic-fact and provider ABI contracts. A genuine change to core safety, type semantics or an incompatible host ABI can still require a frontend update.

**TLA+ can specify invariants about a system, but TLC is not an ordinary runtime assertion engine.** A shared specification may also generate supported native predicates, incremental monitors and implementation trace checks. Their evidence has different strength and must be reported separately.

### 1.2 Enforcement order

Prefer invalid-state prevention through types and APIs, then architecture boundaries and reliable compiler checks, then appropriate static analysis, formal verification and execution tests. Executable documentation and agent instructions explain and expose those mechanisms. They do not replace deterministic enforcement where it is practical.

This is a selection guide, not a claim that every type check is stronger than every proof. Choose the method that establishes the needed property at an acceptable cost and with explicit assumptions.

## 2. Repository baseline and research

### 2.1 Audit scope

The detailed repository evidence carried forward is pinned to main commit **6a7fa7e1b0e97c7b9c0a0cb1ed665c32151953e4**. The earlier inspection also observed release/1.0.0 commit **4a01986e26d376608287636261e130ff898cbea6**, but did not perform an equivalent source audit there. Reconcile the chosen implementation branch in M0. A source declaration or documented test count is not evidence that a deployed compiler, loader or CI path has been exercised.

| Located foundation or gap | Consequence for this design |
|---|---|
| BlockRegistry exists, imports concrete built-ins and registers them statically. | Reuse it; separate the registry contract, immutable session catalog, composition root and package loader. Dynamic extensibility is still to qualify. [S-REG] |
| Custom-block documentation proposes brace/indentation capture; domain-region research identifies fixed top-level AST/parser/HIR/editor paths. | Complete a generic seam where needed; do not claim that arbitrary domains already require no frontend change. [S-BLOCK] [S-REGIONS] |
| Trailing blocks and no-parentheses calls have a documented surface; the macro specification is partial. | Prefer existing expressive syntax, without treating every proposed macro feature as working. [S-TRAIL] [S-MACRO] |
| Lean contracts and FormalStatus already distinguish model proof, source refinement, backend refinement and artifact qualification. | Preserve their ownership and exact claim distinctions. [S-LEAN] [S-STATUS] |
| Existing release receipts include trust, replay, mutation, non-vacuity and failure outcomes. | Wire actual tool executions into those reducers; avoid a second evidence authority. [S-RECEIPT] [S-GATE] |
| Dynamic composition assurance already addresses interfaces, signatures, compiler lineage and composition obligations. | Qualify loader wiring and epochs instead of presenting the whole concept as new. [S-COMPOSE] |
| MDSOC dependency checking can return no violation when an endpoint is unassigned. | In strict managed scopes, unknown classification must be an explicit coverage failure. [S-LAYER] |
| Shared traceability is documented as implementation design, with deployment/qualification still open; configured roots are opt-in. | Extend that shared graph and qualification evaluator; report actual extraction coverage. [S-TRACE] [S-TRACECFG] |
| SDoctest excludes several design, plan, research and generated-spec trees. | Extract selected examples into owned runnable fixtures or deliberately enable their scope. This file is not automatically tested. [S-DOCTEST] |
| BuildRunner uses the shared scheduler and analysis single-flight infrastructure. | Reuse scheduling, caches and observation writers; do not build another scheduler inside the verifier. [S-RUNNER] |
| Required-gates selects policy from BASE but documents that dispatcher/checker scripts still execute from HEAD. | Close this concrete trust gap: trusted policy alone is insufficient if candidate code implements the check. [S-CI] |
| Required workflow documents checks under one minute and pre-push under twenty seconds. | Preserve those budgets. A broader two-minute affected lane is separate. [S-CI] |
| README describes shard compilation as default and file compilation as optional at the audited revision. | File-based incremental compilation remains a design preference until source and performance qualification support changing the default. [S-README] |

### 2.2 Research that changes the design

| Primary source | Application to Simple |
|---|---|
| OpenAI harness engineering | Mechanically enforce architecture and maintain repository knowledge. Simple's stricter admission policy is its own design choice. [R-HARNESS] |
| MLIR extensible dialects and IRDL | Useful precedents for versioned operations, types, attributes and declarative constraints. They do not require embedding MLIR in Simple. [R-MLIR] [R-IRDL] |
| TLA+ tool documentation | Separate parser, checker and tool capabilities; isolate process-global state and qualify actual binary behavior. [R-TLC] |
| Lean proof validation | Validate the intended statement and transitive assumptions, beyond successful elaboration or a familiar theorem name. [R-LEAN] |
| CCF verification | Separate model proofs from implementation trace replay and preserve their different claims. [R-CCF] |
| Veil and Quint | Evaluate optional transition-system/model-testing adapters behind the common coordinator. Do not make either the definition of Simple's verification semantics. [R-VEIL] [R-QUINT] |
| FoundationDB simulation | Control time, scheduling and external interfaces to reproduce failures. [R-FDB] |
| Csmith, EMI and Alive2 | Use diverse compiler oracles, input-scoped transformations and supported translation validation. [R-CSMITH] [R-EMI] [R-ALIVE] |
| Google mutation testing | Prioritize meaningful changed-code mutations; a passing suite needs evidence that it catches defects. [R-MUTATION] |
| Build Systems à la Carte and Riker | Separate scheduling from rebuilding, and track complete positive and negative dependencies. [R-BUILD] [R-RIKER] |
| SLSA v1.2 | Bind provenance to the expected artifact and producer; provenance alone does not establish semantic correctness. [R-SLSA] |

The earlier discussion's talk and PR-volume claims are motivation, not acceptance evidence. This final design does not derive quality targets from self-reported PR or revert counts.

## 3. Architecture and ownership

### 3.1 Composition

```mermaid
flowchart TD
    S["Ordinary SPL and imported interfaces"] --> F["Slim frontend"]
    S --> C["Generic region capture"]
    C --> D["Selected domain parser"]
    X["Scoped extension packages"] --> D
    F --> H["Typed HIR and shared facts"]
    D --> I["Typed domain IR"]
    H --> P["Early target preflight"]
    I --> P
    P --> B["Selected providers"]
    B --> A["Executable artifacts"]
    B --> E["Checks and proof receipts"]
    E --> Q["Trusted qualification"]
    A --> Q
    Q --> G["Candidate admission"]
```

The diagram shows ownership, not a requirement for a global phase barrier. Independent files and jobs can progress once their actual dependencies are available.

| Logical owner | Responsibility | Boundary |
|---|---|---|
| compiler.frontend | Core syntax, symbols, types, necessary safety/effects and generic attachment | No CUDA/TLA+/Lean-specific semantics or solver dependencies |
| compiler.shared.contract | Stable IDs, source maps, fact views, sparse attachments, diagnostics, ABI | No concrete provider imports |
| extension.registry | Imported identities, immutable catalogs, schema/ABI negotiation, trust | No arbitrary runtime grammar mutation |
| domain package | Readable domain parser, semantics, IR, exported signatures, dependencies/effects | Cannot bypass core checking of generated SPL |
| backend extension dialect | Scoped additional syntax and semantic operation contracts | Does not implicitly select a provider |
| provider/backend | Lowering, mandatory validation, codegen, analysis, verification or execution | Depends on shared/domain contracts, not frontend internals |
| build.runner | Existing DAG scheduling, resource pools, caches and publication | Does not duplicate verifiers |
| verify.coordinator | Obligation selection, cost/risk policy and job composition | Does not implement every solver or proof engine |
| existing assurance/traceability | Receipts, qualification, dependency facts and admission | Sole authority for claim promotion |
| LSP/MCP/Caret | Common diagnostics, capabilities, progress and feature views | No divergent semantic rules |

Preserve immutable published revisions. A builder may use mutation privately; publication freezes the relevant data and its ownership. Read-only fact slices remain pinned for the lifetime of provider jobs. Cancelled or superseded work cannot publish into a newer generation.

### 3.2 Domain declarations and core types

A domain may export a typed signature summary before core body checking. The host validates that summary and checks references using ordinary visibility and type rules. The domain receives a bounded snapshot of approved host facts, not mutable AST/HIR pointers.

Specify the ordering of declaration collection, domain signature extraction, core resolution and domain checking. Unsupported cycles between generated signatures and unresolved host types are errors until an explicit fixed-point protocol is qualified. Opaque capture is not permission to hide dependencies: the domain must report generated-code, captured-expression, SFFI, AOP and other relevant edges.

## 4. Grammar and frontend rebuild policy

### 4.1 Compare the choices

| Approach | Readability | Initial core change | Subsequent domain change |
|---|---|---|---|
| Ordinary functions, types and trailing blocks | Good for local DSLs | None when existing features suffice | Update library; recheck affected users |
| External .sverify/.stile/.tla/.lean files | Domain-native and concise | None for the core parser | Update selected domain/tool package |
| Existing custom block in a supported context | Concise | Possibly none in that exact context | Existing handler contract; packaging still needs qualification |
| One generic region in required declaration/expression contexts | Concise and uniform | One bounded change if absent | Update domain packages within the stable seam |
| New core keywords and AST variants per backend | Initially concise | Repeated | Repeated compiler/editor coupling; reject this design |
| Unrestricted global grammar injection | Unpredictable composition | Large ongoing cost | Reject |

**Use the current grammar where it is adequate. Complete one generic seam where it is not.** Do not require users to express temporal models through long nested builder calls just to avoid that bounded change.

### 4.2 Minimal host envelope

~~~ebnf
DomainRegion ::= DomainName "{" CapturedPayload "}" ;
DomainName   ::= identifier ;
~~~

The host captures the region name, raw payload span, source revision and context. It does not acquire the words `model`, `action`, `next`, `theorem`, `grid` or vendor opcodes as global keywords. The imported region alias resolves to the parser package.

For MVP, use an identifier alias such as `verify`, `stile` or existing `lean`. Qualified names can be added to the generic contract if already supported; they are not necessary for MVP.

The outer capture mechanism needs a fixed lexical specification for nested braces, quotes, escapes and comments. It cannot simultaneously ignore arbitrary foreign lexical conventions and correctly balance every brace in foreign strings. Text that cannot satisfy the contract uses an external file or an explicitly delimited raw mode. Test adjacent identifiers, maps, generics, attributes, macros, nested regions, malformed input and error recovery.

An indentation envelope such as `verify:` is desirable when it fits Simple's conventions, but is a later generic enhancement unless existing support is confirmed. Resolve collisions with declarations, colon syntax and trailing blocks with grammar/lexer fixtures. A printed two-token example is not proof of LL(1).

### 4.3 Backend extension levels

| Level | Mechanism | Example | Ownership |
|---|---|---|---|
| E0 | Typed library | `tile.load(...)` | Library interface |
| E1 | Typed attribute/intrinsic | `@nvidia.pipeline(stages: 3)` | Imported declaration plus bounded schema |
| E2 | Clause at a declared domain hook | An extension clause in a kernel/model | Domain grammar dispatch |
| E3 | Named nested region | `nv{ ... }` within `stile{ ... }` | Independent extension parser |
| E4 | Foreign source region or file | Existing `lean{ ... }`, native .tla or PTX | Explicit semantics, effects and trust boundary |

Prefer E0/E1 when they communicate the concept well. E2 can evolve independently of the core frontend, but changing its surrounding production can require a new domain parser. E3 permits extension grammar changes without rebuilding either the frontend or the parent domain parser when the hook, payload and result schema stay compatible.

Extensions register legal contexts, typed results, effects and required capabilities. No global keyword or precedence mutation, load-order overrides, implicit macros or silent alias collision. A backend may ship an extension package, but changing its emitter must not silently change source grammar.

### 4.4 What rebuilds

| Change | Frontend executable | Domain parsing/typing | Provider output |
|---|---|---|---|
| New imported extension using an existing seam | Reuse | Affected regions/interfaces | Affected targets |
| E3 extension grammar update | Reuse | Extension payload and dependents | Affected only |
| Portable domain grammar change | Reuse | That domain's parsed payloads | Affected only |
| Backend emitter optimization | Reuse | Reuse unless semantic dependency changed | Regenerate selected artifacts |
| TLA/Lean engine update | Reuse | Usually reuse | Requalify relevant tool evidence |
| Core grammar/safety change | Rebuild as needed | Affected semantic closure | Requalify |
| Incompatible generic ABI | Rebuild affected hosts/plugins | Invalidate by ABI policy | Requalify |

For dynamically deployed plugins, demonstrate unchanged frontend checksum. A statically bundled distribution may need relinking while frontend objects remain unchanged. Report these separately.

## 5. Common verification DSL

All syntax newly introduced in this section is **proposed**, not a claim that the current Simple parser accepts it. Existing Lean contract forms remain supported according to their current documented subset. Examples assume an explicit import has bound the local region alias verify to the verification domain; omitted import setup does not imply global registration.

### 5.1 Small readable example

~~~simple
verify{
    model BoundedCounter:
        const limit: Nat
        assume positive_limit: limit > 0

        state count: Nat = 0

        action increment:
            require count < limit
            next count = count + 1

        invariant bounded: count <= limit
        terminal done: count == limit
        temporal complete: eventually count == limit
        fair weak increment

    theorem add_zero(n: Nat): n + 0 == n
}
~~~

The portable source names no provider. A TLC configuration gives `limit` a finite value; Lean may prove the parameterized statement when its proof obligations are discharged. TLC checking a finite counter instance does not prove `add_zero` for every natural number.

Without an explicit step, the model transition relation is the disjunction of declared actions with fully specified instantiation domains, with stuttering semantics. An uninstantiated parameterized action is an error, not an implicit quantifier over an unbounded type. Parameterized actions require explicit finite instantiation for explicit-state checking:

~~~simple
verify{
    model ResourcePool:
        const capacity: Nat
        const requests: Set<Nat>
        state used: Nat = 0

        action acquire(n: Nat):
            require used + n <= capacity
            next used = used + n

        action release(n: Nat):
            require n <= used
            next used = used - n

        step:
            choose n in requests
            any:
                acquire(n)
                release(n)

        invariant valid_capacity: used <= capacity
}
~~~

When present, the **step** block replaces the default action composition. The **choose n in requests** clause existentially binds n over that finite set for the following choice suite. Calls within **any** are nondeterministic alternatives: one selected action occurs per transition, not a sequence of calls. Declared actions are not implicitly added outside that explicit relation.

For example, a test configuration may set capacity to 2 and requests to {0, 1, 2}. A proof ranges over the declared assumptions; an explicit-state check covers its configured finite instances. Fairness is intentionally absent here because a capacity safety property does not require eventual acquisition.

### 5.2 Compact grammar

This is a domain grammar outline. Layout, expression precedence, binders, diagnostics and exact type spelling require versioned grammar fixtures.

~~~ebnf
VerifyUnit   ::= (ModelDecl | TheoremDecl | BoundInvariant
                  | IncrementalDecl | ExtensionRegion)* ;
ModelDecl    ::= "model" Name ":" ModelSuite ;
ModelItem    ::= ConstDecl | Assumption | StateDecl | ActionDecl
               | StepDecl | Invariant | TerminalDecl | TemporalDecl | Fairness
               | ExtensionRegion ;
ConstDecl    ::= "const" Name ":" TypeRef ;
Assumption   ::= "assume" Name ":" PureProp ;
StateDecl    ::= "state" Name ":" TypeRef "=" PureExpr ;
ActionDecl   ::= "action" Name [Parameters] ":" ActionSuite ;
ActionStmt   ::= "require" StateProp
               | "next" StateField "=" PreStateExpr ;
StepDecl     ::= "step" ":" ChoiceSuite ;
ChoiceStmt   ::= "choose" Name "in" FiniteSetExpr
               | "any" ":" ActionCallSuite ;
Invariant    ::= "invariant" Name ":" StateProp ;
TerminalDecl ::= "terminal" Name ":" StateProp ;
TemporalDecl ::= "temporal" Name ":" TemporalProp ;
Fairness     ::= "fair" ("weak" | "strong") ActionRef ;
TheoremDecl  ::= "theorem" Name Parameters ":" PureProp ;
BoundInvariant ::= "invariant" Name Parameters ":" PredicateSuite ;
IncrementalDecl ::= "incremental" Name ":" StrategySuite ;
ExtensionRegion ::= ImportedAlias "{" CapturedPayload "}" ;
~~~

Reuse ordinary Simple expression conventions where the meaning is the same. Domain expressions are not unrestricted executable SPL: model code cannot call IO, consult the host clock, follow arbitrary pointers or execute uncontrolled recursion.

Bindings, runtime activation and finite checker configurations belong in existing project metadata or explicit supported clauses. Do not add a large configuration language to the core grammar.

### 5.3 Semantic rules

1. State initializers define Init. Reject cyclic or order-dependent initialization in MVP.
2. Every `next` right-hand side reads the pre-state. Updates occur simultaneously.
3. Fields omitted by an action remain unchanged. The IR records those frame conditions explicitly.
4. Duplicate or potentially conflicting writes are rejected unless a precisely defined operation handles them.
5. `require` is action enabledness: a false guard disables that model transition. It is not a runtime exception.
6. A native method is not automatically one atomic model action. Its abstraction and linearization boundaries require a binding.
7. Quantified variables have explicit scopes and types. TLC must have enumerable instance domains; unbounded choices require a different qualified route or an error.
8. Pure, State, Action and Temporal properties are distinct semantic sorts. `eventually` and fairness are not ordinary bool functions.
9. Mathematical Nat/Int and machine integers are different. Encode wrap, trap, saturation, casts and overflow exactly, or justify the abstraction.
10. Unsupported semantics are errors. No uninterpreted placeholder, ignored fairness clause or weakened property counts as a pass.

A **terminal** predicate declares an expected halt. The TLC exporter adds an explicit unchanged transition only for those declared terminal states while leaving deadlock checking enabled. Require that no real nonstuttering action remains enabled in a terminal state, or use a separately specified allowed-stopping construct. Temporal stuttering alone does not tell TLC that a disabled action relation is an expected terminal state. Never classify every stuck state as terminal or add an unconditional unchanged action to suppress deadlocks. Apply fairness to the real action relation, not the generated terminal loop.

Weak fairness for an aggregate action does not imply fair treatment of every task. Per-instance fairness must specify its domain and intended scheduling meaning. Stuttering is allowed by the temporal specification; a progress claim needs appropriate assumptions.

### 5.4 Existing contract syntax stays

Retain the supported existing `@verify`, `@ghost`, `@trusted`, `in:`, `out(ret):`, `out_err(err):`, `invariant:`, `decreases:`, `old()`, `proof uses:` and module-level `lean{...}` route. Preserve its current qualifications, including pure-function scope and limited old-state access. Generating an obligation or proof stub is not proving it. [S-LEAN]

The new domain IR can consume this supported contract subset without forcing every program to migrate into `verify{}`. A proposed nested Lean proof region must bind to the exact canonical obligation; its implementation is separate from existing module-level support.

## 6. Semantic IR and backend comparison

### 6.1 Shared meaning, specialized representations

The verification domain owns a small typed representation for pure expressions, state references, action relations, temporal formulas and source bindings. Its transition subset is **Transition IR**. Tile IR remains separate. Both may reuse IDs, spans, immutable arenas and ABI records; neither requires a universal compiler IR framework.

Required verification records include symbol/type IDs, pre/post references, binder scopes, initial predicates, guards, updates/frame conditions, allowed actions, properties, assumptions, fairness, semantic numeric modes, source maps and optional implementation projections. Canonical serialization and deterministic ordering give stable identities.

Do not invent arbitrary semantic equality from textual hashes. A canonical hash identifies the exact supported representation; a transformation claiming equivalence needs its own validation.

### 6.2 Backend comparison

| Subject | TLA+/TLC backend | Lean backend | Native/SSpec backend |
|---|---|---|---|
| Finite state-machine safety | Explore configured reachable states | Prove invariants over admitted semantics | Check selected concrete executions |
| Parameterized mathematical property | Only explicit finite instances if requested | Kernel-checked theorem under assumptions | Concrete executable tests |
| Temporal progress | Supported finite-model liveness with fairness | Qualified temporal library and proof | Bounded monitor/watchdog; no general proof of eventuality |
| Incremental invariant design | Explore abstract mutation/interleaving cases | Prove preservation and summary relation | Execute generated/qualified delta checks |
| Implementation conformance | Project and validate traces | Separate refinement relation or replay | Deterministic replay and regression |
| Code-generation correctness | Not implicit | Separate backend/refinement proof | Differential/translation checks |
| Main deliverable | Scoped checking receipt and counterexample | Proof receipt, assumptions and binding | Execution receipt and failure fixture |

A shared grammar does not promise identical capabilities. Every provider advertises semantic support and refuses obligations it cannot represent. The coordinator may use multiple providers for one property without treating their outcomes as interchangeable.

### 6.3 Qualification of exporters

For small finite models, compare the native reference evaluator, generated TLA+ state transitions and executable Lean model where supported. Check simultaneous updates, unchanged fields, guards, empty domains, enum equality, finite maps, numeric boundaries and stuttering. Include deliberately wrong exporters and source-map fixtures.

Agreement between generated outputs is useful but can miss a shared frontend bug. Maintain hand-authored golden models and independently reviewed semantics. Full verification of the exporter is a later, distinct assurance project.



## 7. Concrete TLA+ backend design

### 7.1 Package and responsibilities

Use the logical provider identity **backend.verification.tla**. Map it to existing repository conventions during M0. Separate three components so each has a narrow contract:

| Component | Input | Output |
|---|---|---|
| TLA+ exporter | Validated Transition IR, selected properties and model configuration | Deterministic .tla/.cfg, source map, dependency manifest |
| SANY/TLC adapter | Native or generated model, pinned tools and explicit job request | Raw artifacts, normalized result, resource/completion record |
| Trace/evidence integration | Tool trace, implementation projection and actual receipt contracts | Canonical trace, qualifying evidence and replay disposition |

Native .tla/.cfg is the first supported input. This enables useful checking before embedded DSL work. The DSL exporter follows behind the same provider interface. Importing arbitrary native TLA+ back into the common DSL is not an MVP requirement.

The provider is an independently installable formal backend. It does not generate the ordinary application executable, require Java in host-only bootstrap, or call a model checker at runtime assertion sites.

### 7.2 Job lifecycle

1. **Resolve:** locate the exact provider, Java runtime, tool digest, trusted module closure, model inputs and configuration from the lockfile/cache.
2. **Preflight:** validate requested capabilities, property inventory, constants, supported semantic fragment, resource limits, fairness and reductions.
3. **Prepare:** produce deterministic files and source maps in a private generated-output directory. Compute the complete input identity.
4. **Parse:** execute SANY; collect syntax/semantic diagnostics without claiming a model check has passed.
5. **Check:** execute TLC in a separate bounded process with fixed argument vectors, cancellation and process-tree termination.
6. **Collect:** combine exit status, versioned message protocol, property selection, terminal completion record and expected artifacts.
7. **Decode:** parse supported counterexample values with a versioned parser; retain raw logs independently.
8. **Publish:** atomically store the scoped receipt and artifacts only for the still-current job epoch.
9. **Qualify:** existing assurance policy determines whether this evidence satisfies the selected obligation.

Official tooling describes thread/process-state constraints relevant to embedding SANY and TLC. Subprocess isolation is the MVP choice; long-lived in-process integration adds a lifecycle burden without helping the ordinary compiler path. [R-TLC]

Use a sanitized environment, allowed read roots and private write roots. Pin classpaths and module search paths. Candidate-supplied Java overrides or executable build helpers are separate untrusted inputs, not trusted verifier code. No shell interpolation, network downloads during checking, inherited secrets or unbounded output collection.

### 7.3 Capabilities are tested, not inferred

A provider manifest should distinguish capabilities such as:

~~~yaml
# Logical data view; encode with the repository's existing SDN conventions.
provider: backend.verification.tla
input_formats: [tla.cfg, simple.transition_ir.v1]
operations:
  parse_model: required
  finite_safety: required
  finite_temporal: qualified_by_tool_profile
  framed_messages: qualified_by_tool_digest
  trace_json_export: separately_qualified
  trace_json_import: separately_qualified
  implementation_trace_validation: separately_qualified
  unbounded_proof: unsupported
~~~

Do not advertise the exporter before it exists. For the external MVP, the supported-input list contains only native models. Capability fields refer to conformance-tested behavior, not aspirations.

**Fresh validation finding:** the official v1.7.4 jar used for Appendix A identifies itself as TLC 2.19 and rejects `-dumpTrace`. Current upstream development documentation describes JSON trace options. Therefore, this tested tool profile uses a pinned `-tool` message-frame adapter; JSON import/export requires a separately pinned and tested tool build. A request requiring unavailable JSON support returns Unsupported. [R-TLC] [R-TLC-REL]

The `-tool` protocol frames numeric message codes, but state payloads remain text in this profile. Parsing arbitrary tuples, maps, records, sets and model values into a canonical trace is additional adapter work. Framed output is not proof that typed replay already works.

### 7.4 Commands and process contract

Appendix A used the following shape with the exact jar recorded there:

~~~sh
java -cp tla2tools.jar tla2sany.SANY BuildRunner.tla
java -Xmx512m -cp tla2tools.jar tlc2.TLC \
  -tool -workers 1 -metadir states \
  -config BuildRunner.cfg BuildRunner.tla
~~~

The SDK launches these as argument arrays. Commands shown here are reproducible shell presentation, not a requirement to launch through a shell.

A later qualified profile may use JSON flags, different worker settings or other supported options. It must prove that behavior with positive, violation, invalid-input, cancellation and resource-failure fixtures. Current-main documentation alone cannot establish a released binary's API.

### 7.5 TLA+ lowering contract

| Common construct | TLA+ representation or obligation |
|---|---|
| Constants/configuration | CONSTANTS plus exact assigned values/definitions |
| State fields | VARIABLES with a stable vars tuple |
| Initializers | Init predicate over all declared state |
| Pure/state predicates | Operators with explicitly scoped binders |
| Action guards | Conjunction of enabledness conditions |
| Simultaneous updates | Primed equalities or functional updates based on pre-state |
| Omitted updates | Explicit UNCHANGED/frame conditions |
| Action choice | Disjunction and finite existential instantiation |
| Invariants | Named configured state predicates |
| Stuttering | Explicit temporal behavior semantics over vars |
| Declared terminal states | Explicit terminal unchanged transition; retain unexpected-deadlock checks |
| Progress/fairness | Named temporal properties and precise WF/SF obligations |
| Machine arithmetic | Exact bit-width behavior or a reviewed abstraction, never implicit mathematical promotion |

Reject partial operations without appropriate domains/guards, unsupported recursion, unbound state, mismatched quantifiers and constructs whose meaning the exporter cannot preserve. Stable name mangling must avoid collisions and map every generated obligation back to source.

A constant assumption must be checked or incorporated according to its meaning. It cannot silently disappear when switching tools. The current Apalache feature table, for example, distinguishes parsed constructs from constructs actually used by the solver; its adapter needs separate qualification. [R-APALACHE]

### 7.6 Result and completeness model

Use provider outcomes within existing receipts, separate from FormalStatus:

| Outcome | Meaning |
|---|---|
| PassedWithinScope | Selected exploration completed with no reported violation for the recorded configuration |
| Violated | A selected property failed; keep the violation even if trace export failed |
| InvalidModel | Model/configuration failed parsing, typing or semantic validation |
| Unsupported | The requested construct, mode or output is unavailable |
| Unavailable | Required package/tool/runtime could not be resolved |
| Timeout / ResourceExhausted | Checking did not finish within the declared budget |
| Cancelled | Work was stopped before completion |
| ToolError | Unexpected process/protocol failure |
| Inconclusive / NotRun | No qualifying completed result |

Trace status is independent: Complete, Incomplete, Unavailable or NeedsMapping. A missing trace cannot turn a violation into success. A checker that selected zero required properties cannot produce a qualifying pass.

Record model/config/import/property/assumption hashes; Java/tool/provider identity; actual mode, reductions and budgets; counts/depth where available; completion status; raw log and trace digests; source maps; and the trusted collector identity. A finite TLC pass is **not automatically FormalStatus.ModelProven**. Store it as scoped evidence and let the existing authority preserve the stronger proof/refinement distinctions.

### 7.7 Safety, liveness and meaningful coverage

**Reject a TLC liveness job that enables symmetry reduction.** The official symmetry guidance rules out this combination. Safety symmetry also requires a genuine symmetry of the modeled system and properties. [R-SYMMETRY]

Keep fairness and environment assumptions explicit. A scheduler progress claim may require fair action instances, bounded failures, available resources and a defined retry policy. A small monotonic model can use weaker assumptions than a production retrying scheduler.

Finite-domain checking, bounded exploration, simulation and inductiveness checks are different modes. Report the actual mode and bounds. A wall/state limit stopping a search is not successful exhaustive exploration. State constraints and abstraction restrictions are reviewed assumptions because they can remove the failing behavior.

Non-vacuity requires meaningful initial states, enabled actions, expected coverage and appropriate witnesses for critical premises. A failed witness search is incomplete evidence, not proof that the premise is impossible. Deliberate mutants must fail for the intended reason.

### 7.8 Model-to-code binding

A binding manifest identifies real implementation symbols, state projections, operation identities, transaction/linearization boundaries, stuttering steps, failures and observation points. The model cannot prove that mapping merely because an annotation says `refines`.

Diagnostic/simulation observation should record the initial state, exact build/configuration, task and lease identities, producer epochs, causal/order information, source mapping and a completeness marker. Do not create a distributed total order by sorting timestamps. Use an ordering abstraction suitable for the property.

Trace validation establishes conformance of observed behavior under its projection. It does not establish refinement of every possible execution. CCF's separation of models, proofs and implementation replayers is a useful precedent. [R-CCF] [R-TRACE]

Counterexample handling has two destinations:

- Preserve the model counterexample as an exact formal regression.
- Create an SSpec/Spy replay only after supplying concrete inputs, scheduling/fault events and a realizability mapping. Otherwise mark NeedsMapping.

A liveness counterexample may contain a lasso or infinite stuttering. Preserve that model witness; use a bounded progress regression or a separate proof argument for implementation work, not a claim that an infinite execution was replayed.

### 7.9 First models and the checked seed

Appendix A's native model checks dependency publication order, worker ownership, state consistency, nonterminal progress availability and eventual terminal completion for three tasks and two workers. It passed; removing readiness, ownership, cancellation or fairness protections produced the corresponding failures.

This is adapter seed evidence. The production build-runner model must add exact dependency/artifact digests, nonwrapping authority epochs, stale-producer rejection, lease changes, retries, cancellation races and crash publication boundaries. At finite retry or epoch exhaustion, model an explicit failure terminal state. Do not hide exhaustion with a state constraint.

The loader model follows: ABI/signature agreement, active epochs, in-flight handles, no unload during use, atomic activation, rollback and stale publication rejection. Bind both models to existing scheduler/loader owners rather than new parallel implementations.

## 8. Lean backend and proof binding

### 8.1 Role

Lean is a proof provider over supported semantics, not the default executable compiler backend for arbitrary SPL. Reuse Simple's existing Lean generation, proof units and assurance contract. Extend its admitted subset deliberately. [S-LEAN]

For a state invariant I, the common model can generate obligations for initialization and preservation by each permitted transition. A theorem proving those obligations under a correct reachability semantics can establish model safety. Merely proving preservation without establishing the initial predicate, assumptions and relation to the intended transition system is insufficient.

### 8.2 Job flow

1. Generate deterministic definitions and expected proposition identities from validated IR.
2. Keep the obligation and its semantic definitions under trusted review; proof automation may fill the proof without redefining the challenge.
3. Resolve pinned Lean/Lake and import closures.
4. Build in an isolated bounded worker; metaprograms and build steps can execute code.
5. Check the actual elaborated statement and transitive definitions, not just its printed name.
6. Audit holes, admitted axioms, trusted definitions, imports and native-evaluation assumptions.
7. Recheck stored proof terms and compare against independent challenge definitions where risk policy requires.
8. Publish the exact theorem, dependency closure, assumptions and implementation/refinement binding.

Lean's current validation guidance distinguishes theorem validity from intended meaning and describes stronger rechecking/comparison mechanisms. Native evaluation trust details are version-sensitive, so a fixed source grep or one hard-coded axiom-name blacklist is insufficient. [R-LEAN]

### 8.3 Common syntax and optional proof extensions

The theorem statement stays portable:

~~~simple
verify{
    theorem increment_positive(n: Nat): n + 1 > 0
}
~~~

A proof sidecar or optional extension supplies strategy. Existing native Lean escape remains useful:

~~~lean
theorem increment_positive (n : Nat) : n + 1 > 0 := by
  omega
~~~

This proof body requires the appropriate pinned Lean environment; it was not executed in this revision. A future nested proof hook must attach it to the exact generated proposition. It must not accept an unrelated theorem with the same display name.

Optional strategy names such as arithmetic, induction or simplification can help multiple providers, but they are hints for proof construction. They never change the proposition or turn unsupported proof automation into a pass. Full Lean tactics stay in an explicit extension/sidecar.

Veil is a candidate Lean transition-system adapter with proof and exploration facilities. Keep direct Lean and Veil roles separately qualified and distinguish their proof results from model-checking results. [R-VEIL]

### 8.4 Assurance boundary

Preserve the existing progression:

- ModelProven: a qualified model theorem.
- SourceRefined: an established relationship to actual source semantics.
- BackendRefined: the required compiler/backend relationship.
- ArtifactVerified: the exact artifact satisfies the strong release policy.

These are not automatic consequences of one another. A model proof or sampled trace cannot alone remove a production assertion, establish an ABI-compatible hot swap, or certify a binary.

## 9. Diagnostic and incremental runtime invariants

### 9.1 Final runtime policy

**Full optional invariant scans are diagnostic-only, including initialization, restore and fallback paths.** Ordinary robust production uses qualified local or incremental checks. Essential safety, authorization, input validity, ownership and required error handling remain mandatory regardless of diagnostic settings.

| Runtime profile | Optional invariant behavior |
|---|---|
| Fast | Mandatory checks plus policy-selected cheap local/delta guards |
| Robust | Qualified incremental/index/summary checks at defined boundaries |
| Diagnostic | Full invariant evaluation and delta/full comparison on consistent snapshots |
| Verification CI | Diagnostic test binaries, model/proof tools, simulation and deeper campaigns |

Offline TLC/Lean work does not create a production assertion cost. Native monitor cost depends on the compiled checks, maintained indexes and mutation protocol.

### 9.2 Shared predicate, explicit incremental strategy

~~~simple
verify{
    invariant valid_tasks(tasks: TaskMap):
        forall t in tasks.values():
            valid_task(t)

    incremental valid_tasks:
        elementwise valid_task
}
~~~

~~~simple
verify{
    invariant capacity_ok(pool: Pool):
        pool.resources.sum(resource_size) <= pool.capacity

    incremental capacity_ok:
        aggregate sum(resource_size)
        reuse pool.used
}
~~~

These strategy clauses are proposed domain syntax. `reuse pool.used` is a request to validate an existing summary, not permission to trust whatever value is stored there. Binding manifests or derived facts identify every read and mutation trigger.

### 9.3 The preservation contract

For concrete state x, maintained summary m, full predicate I(x), summary relation R(x,m), and event e, establish:

~~~text
I(x) ∧ R(x,m) ∧ AllowedMutation(x,e) ∧ DeltaAccepts(x,m,e)
    ⇒ I(x′) ∧ R(x′,m′)
~~~

Here x′ and m′ are the actual atomically published implementation values. A proof about an idealized update function is useful only with a qualified binding to that implementation.

The baseline I(x) and R(x,m) comes from correct construction, an exact trusted snapshot/summary receipt, or diagnostic qualification with matching identities. Do not secretly scan all production state because baseline evidence is missing. A mandatory monitor must refuse unsupported admission/operation, or use another sound enforcement mechanism consistent with policy.

A truly mandatory global property that cannot be maintained within the selected production profile must drive an API/data-structure redesign or an explicit policy decision. It cannot be relabeled optional to meet a latency target.

### 9.4 Mutation coverage and atomicity

Cover insertion, deletion, replacement, bulk import, deserialization, restore, rollback, aliases, SFFI, unsafe mutation, reentrancy, concurrent writers and hot replacement. Untracked mutation invalidates the monitor's claim before affected state is trusted.

Data and summaries commit together. Evaluate at the transaction/publication or linearization boundary, not between arbitrary field writes that temporarily violate an invariant. Reject before publication where feasible; rollback must not expose invalid state. Monitor failure itself requires defined error handling.

Diagnostic comparison evaluates full and incremental predicates against the same consistent revision. A scan racing with a writer is not a valid oracle. Test missing-trigger and stale-summary mutants; a monitor that always returns success must be caught.

### 9.5 Cost and limits

| Property | Candidate incremental mechanism | Conditional cost | Important limit |
|---|---|---|---|
| All elements valid | Check changed elements | O(k) | Valid baseline and complete writes required |
| Count/sum within limit | Old/new delta and maintained summary | O(k), often constant per item | Arithmetic, rollback and summary relation must match |
| Uniqueness | Count/index update | Expected O(k) with suitable hash index | New index may require O(n) memory; adversarial/worst-case cost differs |
| Dependency condition | Reverse-neighbor recheck | Affected subgraph | Worst case can touch the whole graph |
| Simple protocol safety | Per-entity state/epoch monitor | Often O(1) per event | Event identity/order/completeness are part of correctness |
| Arbitrary global predicate | No automatic generic delta algorithm | Potentially whole-state | Full execution remains diagnostic-only |

An “incremental” graph walk that routinely scans the whole graph is not a cheap default merely because it starts from one edit. Declare bounds; select specialized indexes or report that a cheap production lowering is unsupported.

Statically disabled optional instrumentation should produce no executed probes, allocations or monitor state at disabled sites, verified through code inspection and measurement. Runtime feature flags retain branch/state cost. Never claim measured zero overhead from an annotation alone.

## 10. Domain and backend package SDK

### 10.1 Versioned package components

| Package role | Contents |
|---|---|
| Portable interface | Typed functions, attributes, exported signatures, documentation, reference semantics |
| Domain | Parser, semantic validator, domain IR/schema, formatter and source mapping |
| Extension dialect | Explicit imports, legal hooks, optional parser, operation/type/effect contracts |
| Provider | Actual lowering/validation/verification entry tables and implementation |
| Target/tool profile | Exact capabilities, constraints, dependencies and conformance evidence |

Version public interface, grammar, semantics, schema, provider ABI and implementation independently. A portable domain can have multiple providers. Backend-specific requirements belong to the target schema unless they genuinely change portable semantics.

Manifests are indexed at installation or lockfile resolution. Normal compilation reads precompiled metadata for imported/selected packages only. Unknown required schema features, corrupt bounds, mismatched ABI or duplicate identities fail. Pin digests and trusted provenance; no network resolution on the ordinary compiler hot path.

### 10.2 Schemas stay bounded

The cheap generic evaluator supports typed presence, enums, equality, bounded ranges, divisibility, rank/shape, capability predicates and short logical combinations. It does not run arbitrary loops, IO, user callbacks or solvers.

Separate:

- Domain semantic requirements shared by all providers.
- Extension semantics and effects.
- Target-specific restrictions and tool/device capabilities.
- Actual registered lowering/verification implementation coverage.

Generate implementation coverage from real registration tables. A hand-written “supports everything” manifest cannot admit an unimplemented operation. Cross-operation constraints or expensive mandatory checks go to the selected validator before artifact admission.

### 10.3 Stable ABI and lifecycle

~~~c
/* Proposed C-compatible ABI; reuse existing compatible SDK where possible. */
int simple_provider_get_api(uint32_t host_abi_major,
                            const HostApiV1 *host,
                            ProviderApiV1 *out);
~~~

Use size/version prefixes, opaque handles, fixed-layout bounded slices, explicit ownership, result codes and structured diagnostics. No cross-boundary exceptions, language-native generic layouts, retained borrowed views or raw mutable HIR pointers.

Use role-specific coarse operations such as describe, parse_region_batch, validate_domain_batch, lower_batch, validate_target_batch, generate_batch and verify_job. Static built-ins may use a direct fast path with the same contracts and conformance tests. There are no provider callbacks for every ordinary AST node.

Pin the provider epoch while calls/handles exist. New work can use an atomically activated version; old work drains before unload and cannot publish as a newer epoch. Dynamic native plugins are trusted code, not a sandbox. Isolate untrusted parsers/tools when required by their trust profile.

Platform packaging follows actual loader policies: native shared libraries where supported; signed/static packages or WASM components where required; existing SimpleOS/bare-metal loading or static tables. Do not promise unrestricted dynamic loading on every platform.

## 11. Early validation and diagnostics

| Stage | When | Mandatory work |
|---|---|---|
| V0 package | Before source work where possible | Resolve imported domain/extension and selected backend; ABI/schema/trust/tool availability |
| V1 core/domain | Existing parse/type work and domain parsing | Names, visibility, typed arguments, grammar, effects, semantic restrictions and dependencies |
| V2 preflight | Reachable entries, specializations and target known | Required operation combinations, capabilities, metadata, external declarations and lowering coverage |
| V3 provider | Before artifact production | Concrete validators/lowerings, toolchain/link conditions and remaining target obligations |
| V4 admission | Before publication/use | Current epoch, exact inputs/artifact, required evidence and runtime guard obligations |
| V5 diagnostic/verify | Profile/risk selected | Applicable deeper analysis and formal/runtime campaigns |

Some V5 evidence is required by risk policy; its scheduling label does not make it optional. A required check runs, reuses valid evidence, or blocks the applicable admission.

Collect requirements during existing resolution only when a domain is used. Aggregate interned operation IDs, capability words, external symbols and source locations, retaining per-use operand/type/shape combinations. Unions of separately supported types and shapes do not prove every combination is supported.

Recheck affected generic instantiations, target conditionals and reachable dynamic possibilities. Use conservative requirements or explicit runtime dispatch guards when facts are unavailable statically. A source-only check can report domain-valid / target-not-checked; executable admission cannot silently drop target obligations.

~~~text
E-DOM-021  Required operation has no implementation

Source: compute.spl:17:9
Domain: compute.tile
Extension: compute.tile.ext.nvidia/<semantic-version>
Operation: nvidia.tma.load
Target: selected provider and digest

Reason: the selected provider has no qualified lowering for this operand form.
Required decision: use a supported target-specialized implementation or select
a provider that implements the exact operation semantics.

Status: target admission blocked
Fix: suggestion only
~~~

Unknown semantic attributes and required operations are errors. Optional hints can be ignored with a recorded diagnostic if portable semantics remain intact. An unsupported precision, memory order or safety requirement is never an optional hint.

## 12. Incremental compilation and evidence reuse

### 12.1 Separate cache layers

| Cache | Relevant identity |
|---|---|
| Core AST/capture | Source bytes, core grammar/capture version and parse flags |
| Domain parse | Payload, domain/extension grammar, aliases/imports and parser version |
| Typed HIR/interface | Core AST, imported signatures, core semantics and actually used domain facts |
| Typed domain IR | Parsed domain, semantic schemas, host facts, captures, specializations and effects |
| Target preflight | Requirements, actual implementation table, target/tool/device constraints |
| Artifact | IR, provider/ABI, target, optimization, linker/runtime inputs and mandatory checks |
| Model check | Model/config/imports/property set, assumptions/fairness/reductions, tool/adapter and completion scope |
| Proof | Exact propositions/definitions/imports, elaboration environment, kernel/tool and trust policy |
| Runtime monitor | Predicate, strategy, mutation coverage, source binding, state/summary schema and qualification |
| Candidate admission | Exact candidate/artifact, applicable policy, provenance and qualified evidence references |

A domain grammar change can invalidate domain payload parsing without invalidating unchanged core capture. An emitter update can retain HIR while regenerating target artifacts. A model-only check may survive an unrelated code edit; implementation-binding and candidate evidence must still be reevaluated.

### 12.2 Complete dependencies

Track presence and absence: files, symbols, providers, extension membership, enabled roots, glob populations, configuration, imported proofs and rule selectors. Adding a previously absent dependency must invalidate the conclusion that depended on its absence.

Use immutable content-addressed objects and atomic manifest publication with generation/lease checks. Corrupt, failed, cancelled and timed-out work cannot masquerade as completed success. Verify clean/incremental equivalence across add/delete/rename, changed build order and target switches.

### 12.3 Reusable result versus fresh admission

A reusable checker result keeps its original run identity and provenance. A new candidate admission may reference it only after validating equality of the complete relevant inputs and policy requirements. Do not invent a new run timestamp or reuse an old candidate approval.

Different policies may impose freshness or greater scope. A low-budget or incomplete result cannot satisfy a larger completed obligation. Record completeness, not just requested cost.

TLC checkpoint recovery, if supported, is for a qualified matching job identity. Reusing an old explored state graph after arbitrary model changes is not implied by incremental build caching. The MVP caches whole completed model/configuration jobs; it does not promise incremental theorem proving or general incremental state exploration.

## 13. Cost profiles and performance

### 13.1 Cost is separate from necessity

| Class | Examples | Fast | Diagnostic build | Default lint | Verification |
|---|---|---|---|---|---|
| C0 essential | Parsing, types, symbols, mandatory local safety/contracts | Always | Always | Reuse | Always |
| C1 low | Requirement summaries, cheap architecture/effect/preflight | Applicable | On | On | On |
| C2 medium | Incremental graph/effects, bounded data flow, ADR drift | If mandatory | On for affected scope | On | Affected |
| C3 high | Interprocedural analysis, selected bounded SMT/TLC, deeper alias/race/translation checks | If mandatory | On for applicable affected scope, budgeted | On, budgeted | Risk-selected |
| C4 extreme | Large proof/model campaigns, broad fuzz/mutation/simulation/hardware matrix | Required evidence only where policy demands | Deep/risk escalation | Explicit escalation | Required by risk/release policy |

Diagnostic build is not synonymous with an unoptimized debug binary. Generated debug information, runtime invariant instrumentation and offline analysis intensity are independent settings. Provide a clear diagnostic preset, while keeping those axes explicit in metadata.

Default CLI lint completes its selected work or reports incompleteness. LSP can debounce and schedule background work, but its partial status cannot substitute for a required CI result. Required timeout/unavailable/unsupported jobs block the applicable claim; advisory incompleteness is visible.

~~~sh
# Proposed spellings; reconcile with the existing CLI.
simple build --profile fast
simple build --diagnostic
simple build --diagnostic --deep
simple lint
simple lint --quick
simple verify --affected --risk auto
simple verify --model build.runner --backend tla
simple verify --full --release
~~~

### 13.2 Resource and latency policy

Example starting limits: two analysis workers, a combined 2 GiB analysis pool, sixty seconds per small model and a two-minute affected analysis budget. These are configuration examples, not measured promises or blanket limits on mandatory work.

| Metric | Proposed acceptance target or preserved constraint |
|---|---|
| Domain-free frontend overhead | <=1% median; investigate >3% p95 on fixed corpus |
| Domain-free storage | No new per-node bytes where feasible; no domain side-table allocation |
| Unused provider loads | Zero |
| Cross-ABI calls per ordinary AST node | Zero |
| Lightweight preflight | Target <=3% of frontend time on representative domain workloads |
| Statically disabled optional monitor | No executed probes, allocation or monitor state at disabled sites |
| Cached local LSP feedback | p95 <=200 ms for defined representative edits |
| Existing required fast lane | Preserve documented <1 minute target |
| Existing pre-push | Preserve documented <20 seconds target |
| Broader affected verification | Separate <=2 minute target on defined host/workload |
| Deep diagnostics | Report CPU, wall time, cache hits, completeness and combined peak memory |

Preserve the current fast gate's role: expensive required evidence may be produced in a separate lane and checked cheaply by admission. Absence of required evidence still blocks the relevant change. Do not quietly move all risk-required checking to after merge.

Measure startup, binary size, parse/type/domain/lower stages, allocation counts, RSS/PSS and combined worker peaks for cold/warm and clean/incremental cases. Reuse symbols, indexes, immutable facts and existing caches. Sparse metadata is an implementation choice, not a universal memory benchmark.

## 14. STile (Simple Tile) and backend DSL extensions

### 14.1 Preserve the domain and all qualified routes

Use **STile (Simple Tile)** and the region alias `stile`. Retain `compute.tile` and `@tile.kernel` as the typed-library surface. A kernel can be authored with ordinary SPL or the domain syntax when their semantics agree.

| Layer | Control |
|---|---|
| Tensor operations | Mathematical operations and precision |
| Portable tile algorithm | Grid, tiling, reduction, load/store and MMA |
| Explicit portable tile IR | Shapes, views/pointers, masks, tokens, memory order/scope, rounding |
| Backend extension dialect | Explicit vendor operations and architecture dependence |

Routes include CPU/SIMD reference, CUDA Tile C++, direct version-pinned CUDA Tile IR, CUDA/CUTLASS/PTX, TileLang and supported ROCm/Metal/Vulkan/SPIR-V adapters. TileLang is one adapter. No route promises universal operation or hardware coverage.

NVIDIA's Tile documentation defines target-specific types and memory semantics. Pin the installed SDK and matching specification. Prove an official example compiles before implementing direct export; do not guess a bytecode format or infer support from a later documentation version. [R-CUDA] [R-TILE-TYPES] [R-TILE-MEM]

### 14.2 Scoped vendor syntax

~~~simple
use compute.tile.*
use compute.tile.ext.nvidia as nv

stile{
    kernel fast_copy(...):
        nv{
            pipeline stages 3
            tma load ...
        }
}
~~~

This is a grammar sketch, not executable kernel code or literal NVIDIA API. `nv` imports an extension dialect; it does not select the backend. Build configuration chooses a provider that implements the exact operation semantics. A reference provider may emulate a qualified semantic operation or reject it explicitly.

An advisory pipeline preference may be ignored with a diagnostic. A required TMA operation, synchronization scope or FP32 accumulation guarantee cannot silently disappear.

### 14.3 Tile correctness

Keep shape/rank, alias, bounds, masks/tails, numerical modes and memory ordering in Tile IR. Tokens express dependencies; they are not arbitrary runtime arithmetic values and do not by themselves establish cross-block synchronization.

Preflight operand combinations, target features and required attributes. Enforce dynamic allocation/launch facts through checked dispatch where they cannot be known at compilation. Validate CPU versus device results under the language's permitted floating behavior, including NaN, infinity, denormals, overflow, odd dimensions and alias cases.

Start with a CPU oracle and one qualified NVIDIA route, then add direct Tile IR and an independent emitter comparison. Use sanitizers/device validation where supported, plus memory litmus tests and appropriate hardware runs. Record target/toolchain coverage separately from intended portability.

TLA+ can model buffer lifetime, launch/dependency ownership and runtime synchronization protocols. It does not automatically prove GPU instruction semantics, numerical accuracy or hardware behavior.



## 15. Executable architecture and MDSOC+

### 15.1 Executable Architecture Decision Records

An EADR is an ADR connected to machine-checkable obligations and qualifying evidence. Markdown explains intent, alternatives and consequences; existing SDN/shared graph facts identify the rules, scopes, bindings and review triggers. Keep one rule authority rather than copying semantics into independent dashboards and registries.

~~~yaml
# Logical record, not a new SDN syntax.
id: ADR-BACKEND-001
status: proposed
scope: compiler.backend
decision: frontend_has_no_concrete_provider_dependencies
rules: [ARCH-BE-001, ARCH-BE-002]
tests: [provider_isolation, static_dynamic_equivalence]
model_obligations: [Loader.NoUnloadInUse]
review_on: [public_signature, dependency_edge, abi, effect, policy]
exceptions: []
~~~

Architecture fingerprints include exported signatures, capsule edges, effects, manifests, ABI and domain extension semantics. Trigger review on meaningful structural change; do not rewrite every ADR on every commit. Preserve superseded decisions and their historical rationale.

Exceptions have an owner, scope, reason, issue, expiry/removal condition and regression. Expiration blocks its applicable gate. Removal is tested; it does not blindly revert an old commit. Agents may propose exceptions or rule changes but cannot use their own unreviewed change to authorize the implementation.

### 15.2 Coverage before green status

Strict managed scopes must classify both endpoints of each dependency. Distinguish “no violation” from “extractor missing,” “unknown endpoint” and “no matching objects.” A required rule whose selector becomes empty must fail coverage unless an independently approved optional-scope rule permits it.

ArchUnit provides useful precedents for dependency tests, empty-selection handling and controlled baselines. Simple should use its own semantic graph and MDSOC enforcement. [R-ARCHUNIT]

The dependency inventory includes:

- Direct imports and public/private visibility.
- Domain-generated declarations and captured host expressions.
- Macro expansion and generated code.
- SFFI and foreign escapes with declared dependencies/effects.
- AOP weaving, dependency injection and composition bindings.
- Dynamic loader manifests, interface contracts and runtime capabilities.

A generic raw region cannot be accepted as dependency-free because the core parser leaves it opaque. The domain must report attributed edges; missing extraction is explicit incomplete coverage.

### 15.3 Priority rules

| Rule | Enforcement |
|---|---|
| Frontend imports concrete verifier/GPU backend | Architecture error |
| Backend imports another concrete backend | Error unless explicit approved composition |
| Circular managed capsule dependency | Error |
| Platform operation outside HAL/SOSIX boundary | Error or existing qualified escape policy |
| Bypass of public module interface | Error |
| Undeclared IO/global mutation in restricted scope | Type/effect/architecture error where supported |
| Dynamic module missing declared dependency/capability | Loader admission error |
| Unload with live calls/handles | Runtime/loader rejection and model obligation |
| Unsupported domain op hidden in generated code | Required semantic/preflight error |
| Duplicated infrastructure or excessive coupling | Measured lint/review finding; do not overstate heuristic certainty |

Start with an explicit census and controlled legacy baseline. Ratchet down known violations without allowing candidate changes to expand the baseline. Test the rules with positive and negative fixtures, including indirect paths.

## 16. AI development and defect prevention

### 16.1 Deterministic agent workflow

The agent works from an obligation packet: feature/requirement IDs, relevant ADRs, capsule boundaries, accepted interfaces, failing regression, required verification and cost limits. It edits the implementation and obtains real tool evidence. The trusted authority decides whether the exact candidate meets policy.

Use another model or human review for judgment, alternatives and specification quality. Agreement between reviewers is not a substitute for executable evidence. Likewise, a test/proof generated by the same agent needs an independently controlled statement and acceptance rule.

### 16.2 Robustness profile

| Common failure | Primary prevention |
|---|---|
| Invented API | Early symbol resolution and imported signature checking |
| Stub or hard-coded success | Acceptance/property tests and meaningful mutants |
| Swallowed error | Must-use/error effects and control-flow checks |
| Sleep used as synchronization | Reliable blocking/synchronization rules plus concurrency tests |
| Hidden global state | Capability/effect and architecture boundaries |
| Duplicate helper/framework | Ownership/structure analysis and review |
| Unnecessary optional/primitive boundary types | Semantic type/API lint |
| Unsafe scope expansion | Protected unsafe policy and actual boundary checks |
| Quadratic repeated lookup | Data-flow/performance diagnostic with supported evidence |
| Mocking the implementation under test | Test-boundary policy and real integration cases |
| Disabled tests or weakened expectations | Protected test/policy review |
| Untracked fallback | Explicit capability/error/fallback contract |
| Outdated examples or false completion claims | Executable acceptance and evidence-linked documentation |

Reliable semantic violations can be errors. Similarity, complexity and intent heuristics should remain appropriately labeled findings, not claims of perfect detection.

### 16.3 Mandatory bug-prevention lifecycle

1. Register and reproduce the defect with exact environment/input.
2. Classify the root cause, including whether a test/model/policy blind spot allowed it.
3. Create a regression that fails on the defective version or documented mutant.
4. Fix the cause.
5. Add the cheapest reliable recurring-prevention mechanism.
6. Run the selected regression and affected obligations.
7. Close the issue with exact evidence and remaining scope.

No defect requires a new compiler feature by default. An API restriction, localized test, schema check or model property may be sufficient. A temporary workaround has a removal condition and owner. If the current production defect cannot be reproduced, say so; a deliberate mutant is a labeled negative control, not a fabricated historical failure.

### 16.4 Comments and executable documentation

| Information | Policy |
|---|---|
| Obvious code restatement | Lint/review cleanup where useful |
| Thread-safety, nonblocking or bounds claim | Prefer types/effects/contracts and qualified verification |
| Complexity claim | Support with applicable analysis or benchmark assumptions |
| Architecture rationale | ADR/EADR with stable links |
| API example | SDoctest or explicitly owned runnable fixture |
| Workaround/TODO | Tracked issue, owner and removal condition |
| Unsafe justification, hardware errata, protocol references | Preserve and maintain |
| License notices | Preserve |
| Unverifiable assumption | Label clearly and review; do not pretend it is a theorem |

There is no blanket comment ban and no quality metric based on comment count. SDoctest must cover the intended examples explicitly; several documentation trees are excluded in the audited configuration. [S-DOCTEST]

## 17. Simulation and test adequacy

### 17.1 Deterministic simulation

Use existing SOSIX/HAL and Spy/replay boundaries to substitute virtual time, controlled scheduler, seeded randomness, simulated network/filesystem/device behavior and allocation failures. Inject selected reset, power-loss and interrupted-publication events. Keep the native production route independent of disabled instrumentation.

FoundationDB demonstrates the value of controlled interfaces and deterministic scheduling. For Simple, capture implementation/tool/configuration digests, inputs, schedule and fault events as well as the seed; a seed alone may not reproduce behavior after code changes. [R-FDB]

Concurrency simulation over sequential interleavings does not establish every weak-memory or device behavior. Add the appropriate language-memory-model tests, native stress/litmus cases and hardware lanes. CHESS, Shuttle, Loom and GenMC are references for different controlled-execution scopes, not interchangeable universal validators. [R-CHESS] [R-SHUTTLE] [R-LOOM] [R-GENMC]

Crash testing must represent the selected persistence contract: writes, flushes, barriers, torn/partial operations where applicable and recovery. Killing a process is not equivalent to simulating all power-loss behaviors. CrashMonkey is a useful bounded crash-consistency precedent. [R-CRASH]

### 17.2 Compiler verification

Compare defined observable behavior across interpreter, native, LLVM, WASM and qualified device/reference routes; bootstrap stages; optimization levels; static/dynamic providers; clean/incremental builds; architecture configurations; and compilation order.

Generate well-defined programs, preserve side-effect/error semantics and use operation-specific floating rules. Divergence is a defect candidate, not proof that the majority backend is correct. Different paths can share the same lowering bug.

Use metamorphic relations and equivalence modulo inputs to strengthen oracles. Apply Alive2 only to supported LLVM transformations and bounds; do not infer correctness of all Simple HIR/MIR passes from an LLVM-only result. Translation validation for Simple IRs is separate scoped work. [R-CSMITH] [R-EMI] [R-ALIVE]

### 17.3 SSpec properties, mutation and UI tests

Extend existing SSpec/SPipe facilities with seeded generators, shrinking and replayable cases before adding syntax. Useful properties include round-trip serialization, parse/format equivalence, collection semantics, immutable revision preservation, bounded resource accounting and permitted protocol/UI transitions.

Prioritize changed critical code for mutation: remove guards, reverse comparisons, bypass ownership, weaken bounds, ignore errors or skip state transitions. Require the intended failure and consider equivalent or unreachable mutants. Do not impose a repository-wide 100% mutation target. [R-MUTATION]

Test the verification machinery itself: malformed proof receipts, fake success output, missing properties, unimported model dependencies, wrong source maps, untracked mutations and timeout paths.

Caret and shared UI tests should model state transitions, focus/selection, cancellation, late results and cross-platform behavior. Bombadil is a candidate exploration reference; use the shared UI protocol and concrete regression ownership rather than a new independent result system. [R-BOMBADIL]

## 18. Evidence, protected verification and admission

### 18.1 Preserve FormalStatus

The existing vocabulary is authoritative:

~~~text
NotChecked
Specified
ModelProven
SourceRefined
BackendRefined
ArtifactVerified
TrustedBoundary
AdmittedDevelopment
Unsupported
Failed
Stale
~~~

Do not reorder or reinterpret these as a simple numeric score. Model checking, proof, test execution, trace conformance, coverage and admission are separate dimensions. A finite TLC receipt need not invent a new proof level. Only existing qualifying artifact evidence permits the strong ArtifactVerified claim. [S-STATUS] [S-GATE]

### 18.2 Evidence fields

Use the existing receipt schema/reducers and add only missing typed fields through their compatibility process:

| Dimension | Required content |
|---|---|
| Subject | Exact model, source slice, implementation projection, IR or artifact |
| Obligation | Stable property/rule/requirement and expected scope |
| Execution | Producer/tool/provider digest, invocation, mode and original run identity |
| Inputs | Complete positive/negative dependency closure and configuration |
| Semantics | Numeric modes, assumptions, fairness, bounds, abstractions and trust |
| Outcome | Completion, failure/inconclusive state and separate trace availability |
| Coverage | Selected/population inventory, meaningful witnesses and negative controls |
| Artifacts | Logs, counterexamples, proof terms, source maps and digests |
| Policy | Qualification policy/trust version and authorized exceptions |
| Admission | Fresh candidate/artifact identity and referenced qualifying receipts |

A signed receipt from an unexpected producer or for another artifact is invalid. Provenance supports authenticity and origin under a trust policy; it does not itself establish the program's invariants. [R-SLSA]

### 18.3 Close the observed policy/checker trust gap

The audited workflow documents a real limitation: BASE selects the manifest, while candidate HEAD supplies some dispatcher/checker code. A candidate can weaken the executable check while leaving the selected rule unchanged. [S-CI]

The new admission path must resolve **both policy and executable checker/dispatcher bytes** from a trusted base or separately authorized verifier release. Candidate code and tests execute as untrusted subjects in isolated workers. The trusted collector validates the execution and receipts.

Agents may propose checker, assumption, invariant, test or policy changes. Evaluate those changes using the old trusted authority, negative controls and independent promotion. They cannot become the authority for their own acceptance simply by being present in the PR.

Implementation note: the trusted BASE gate runner permits only the candidate protected-bootstrap manifest and its uniquely matching ordinary empty seal as validated data. The complete BASE path inventory, banner kinds, syntax shells and strict seal algorithm remain authoritative. BASE permission, hash, physical/index/reference, syntax and path checks must accept those inputs; candidate checker programs, seal policy, gate list and dispatcher never cross this data exception. The runner repair must land in trusted BASE first, followed by a fresh candidate event that selects that BASE; candidate code cannot authorize its own checker change.

### 18.4 Risk-based autonomy

| Change | Required admission evidence |
|---|---|
| Formatting/documentation | Deterministic format/link checks; SDoctest where applicable |
| Defect fix | Failing-before/passing-after regression, affected tests and diagnostics |
| Internal refactor | Affected behavior/equivalence checks and diagnostics |
| Public API/domain schema/ABI | Compatibility, EADR review and provider conformance |
| Compiler transformation | Differential and applicable semantic/translation checks |
| Scheduler/cache/loader | Required models, trace/replay or simulation, concurrency regressions |
| Security/verifier/CI policy | Independent protected review and required evidence |
| NVMe/storage data integrity | Defined formal, crash-simulation and hardware obligations |

Auto-merge eligibility is a repository policy decision after these conditions are met, not a default capability assumed by the document.

Bind admission to the actual integration candidate. A changed base, merge result, target, artifact or policy requires re-evaluation or justified complete input reuse. Use the hosting platform's supported protected-check/merge-candidate mechanisms; do not assume unavailable account features or deployed branch settings. [R-GITHUB]

## 19. LSP, MCP, Caret and the feature map

Use one traceability graph:

~~~text
Requirement → Feature → ADR/rule → Capsule → Public API → Implementation
    → Test / Model / Proof / Trace binding / Benchmark
    → Qualifying evidence → Candidate admission
~~~

This compact notation is a relationship inventory. The actual store should extend existing graph owners, immutable snapshots and observation writers rather than add another status database.

LSP delegates region highlighting, formatting, completion and source mapping to the owning domain/extension. If a plugin is missing, it may show an opaque region outline with an explicit unavailable diagnostic; it cannot claim semantic validation.

The compiler, interpreter, LSP, MCP, Caret and CI expose the same structured diagnostic contract: rule/property, source spans, dependency/action, target/provider identity, explanation, repair type and verification command. Safe mechanical edits can be automated; behavior/architecture changes remain reviewable proposals.

Caret separates implemented, tested, model-checked within scope, trace-validated, model-proven, refined, artifact-qualified, stale and incomplete. No single misleading green “verified” badge for incomparable results.

Proposed commands, adapted to existing CLI ownership:

~~~sh
simple arch decisions
simple arch check --affected
simple arch explain ARCH-BE-001
simple feature inspect compiler.bootstrap
simple feature verify compiler.bootstrap
simple verify drift
simple verify counterexamples
simple bug prevention BUG-1042
~~~

MCP consumers receive typed job/status/evidence data, not only prose logs. Verifier jobs never edit source or acceptance policy as a hidden side effect.

## 20. Subsystem verification priorities

| Priority | Subsystem | Primary obligations | Complementary evidence |
|---|---|---|---|
| P0 | Build runner/bootstrap | Dependency identity/order, current owner, cancellation, no stale publication | TLC, negative controls, actual trace/replay |
| P0 | Backend/module loader | ABI, active epoch, safe activation/unload/rollback | TLC, composition receipts, concurrent tests |
| P0 | Async immutable publication | No read-before-init, frozen revision, atomic publication | Model, ownership checks, delta diagnostics |
| P0 | Verification/admission | Trusted policy/checkers, exact subject, no false success | Protocol fixtures, receipt mutants, integration checks |
| P1 | Distributed cache | Digests, generation/lease fencing, crash-safe manifest publication | Model, fault injection, clean/incremental equivalence |
| P1 | Caret/orchestration | Task ownership, retries, duplicate/late completion, cancellation | Model, deterministic UI/system scenarios |
| P1 | NVFS/container | Durable roots, crash recovery, resource lifetime | Formal model, persistence simulation, native testing |
| P1 | SimpleOS/NVMe | Queue/ring bounds, reset generation, completion once, ownership | Lean for arithmetic, protocol models, hardware |
| P1 | Compiler passes | Semantic preservation and supported type/effect invariants | Differential, metamorphic, translation validation |
| P2 | SSO/security | Revocation/credential epochs and authorization assumptions | Model, mandatory guards, independent review |
| P2 | Tile runtime | Buffer/launch/dependency lifetime and synchronization | Model, CPU/device comparison, hardware validation |

Select tools by defect class. Optional SMT, Apalache, Quint, Alloy, SPIN, CBMC and RTL tools are separate adapters with their own scope and trusted boundaries. Never describe a bounded C/RTL check or a structural model as a proof of the entire system.

For every critical subsystem, record the actual concrete implementation owner and observation boundaries before claiming model-to-code coverage.



## 21. Repository documentation and design updates

### 21.1 What this consolidation changes

| Earlier proposal | Final decision |
|---|---|
| No backend-specific DSL grammar | Allow explicitly scoped extension dialects; prohibit global grammar injection |
| Attributes/library builders as the only frontend-stable option | Keep libraries, but allow concise domain regions behind one generic seam |
| Separate TLA and Lean authoring styles | Common supported model/predicate grammar with optional backend proof/configuration extensions |
| TLA+ directly makes arbitrary code assertions | Separate model checks, source bindings, executable predicates and qualified incremental monitors |
| Full invariant checks may fall back in production | Full optional scans only in diagnostic runtime, including startup/restore/fallback |
| TLC JSON command assumed available | Pin and probe the executable; tested v1.7.4 uses framed output and rejects the JSON flag |
| Any passing formal tool means “proved” | Preserve scope-bearing evidence and existing proof/refinement/artifact distinctions |
| Protect only CI policy files | Protect checker/dispatcher implementation and expected producer as well |
| Two-minute CI target as the general requirement | Preserve existing <1 minute required / <20 seconds pre-push; separate broader lane |
| New registry/framework for every concern | Extend existing block, MDSOC, traceability, assurance and scheduler owners |

### 21.2 Documentation placement

The following is an implementation update map, **not a claim that repository files were modified**. Existing paths are identified by pinned sources; proposed new filenames should be reconciled with current numbered-directory conventions.

| Document/owner | Update |
|---|---|
| Existing custom-block proposal [S-BLOCK] | Replace unconditional arbitrary-payload/parse claims with a tested lexical envelope; specify generic contexts, registry snapshot, collisions, imports and source maps |
| Existing domain-region research [S-REGIONS] | Record actual bootstrap/self-hosted parser, AST/HIR, interpreter and editor status; distinguish completed seam from remaining fixed variants |
| Existing trailing-block and macro specs [S-TRAIL] [S-MACRO] | Link reusable constructs; preserve supported/partial distinctions and runnable fixtures |
| Existing Lean verification contract [S-LEAN] | Add the shared IR/DSL mapping and provider bindings; retain supported contract forms and exact assurance scope |
| Existing shared traceability design [S-TRACE] | Add domain/extension/model/projection/monitor facts and required receipts to the existing graph; retain one qualification authority |
| Existing MDSOC requirements/checker owner [S-LAYER] | Define strict managed coverage, generated/indirect dependencies and unknown-endpoint behavior |
| Existing gate registry and CI [S-GATEREG] [S-CI] | Record trusted checker identity, scoped formal requirements, fast/admission lane separation and negative controls |
| Proposed architecture ADRs | Slim frontend seam; extension dialect scope; verification evidence authority; runtime invariant policy; provider lifecycle |
| Proposed design: verification DSL | Grammar, type/property sorts, simultaneous actions, numeric semantics, frame rules, extension hooks and conformance fixtures |
| Proposed design: TLA backend | Native input, exporter, capabilities, invocation protocol, result/trace parsing, job lifecycle and receipt mapping |
| Proposed design: incremental invariants | Baselines, summary relation, complete mutation triggers, publication boundaries, invalidation and cost |
| Proposed design: backend SDK | ABI, registration, package versions, mandatory validators, implementation coverage and hot-swap epochs |
| Requirements/specs/tests | Stable acceptance IDs from §23, explicit source/fixture ownership and actual execution evidence |
| SDoctest configuration [S-DOCTEST] | Explicitly include/extract the selected runnable examples; keep unimplemented grammar examples illustrative |

An ADR can be drafted automatically from a proposed change and its structural impact. Acceptance, supersession, exception widening and policy weakening require the established review authority. Automatically maintaining links is different from automatically deciding architecture.

### 21.3 Logical implementation placement

| Logical module | Map to existing implementation |
|---|---|
| domain API and region registry | Existing shared contracts and block registry |
| verification domain | Existing contract/model facilities plus common parser and typed IR |
| backend.verification.tla | Exporter, pinned-tool adapter, message/trace decoder |
| backend.verification.lean | Existing Lean route, extended canonical binding and proof validation |
| verification.runtime | Supported full/delta lowering and monitor qualification |
| provider catalog/preflight | Existing package/loader/target contract owners |
| receipt collector/admission | Existing assurance modules and shared qualification evaluator |
| verification scheduler | Existing build-runner/shared scheduler and analysis single-flight |
| source mapping and UI | Common diagnostics, LSP/MCP/Caret owners |

Avoid adding a second graph database, module loader, test framework, scheduler or generic IR system.

## 22. Implementation roadmap and bootstrap

### 22.1 Milestones

| Milestone | Work | Completion evidence |
|---|---|---|
| M0 — Inventory | Pin implementation branch; map real APIs, parser lanes, build modes, assurance wiring, packages and performance | Source/status map, reproducible baseline, known-good bootstrap |
| M1 — Slim seam and trust | Qualify generic capture in needed contexts; separate static composition; close checker trust/architecture coverage gaps | Existing block behavior preserved; trusted negative controls; no concrete provider imports in frontend |
| M2 — Extension SDK | Import-scoped registration, package/schema versions, sparse facts, actual implementation coverage and preflight | Independently add one extension with unchanged frontend; unsupported/ABI/collision failures |
| M3 — Diagnostic policy | Shared C0–C4 scheduling, affected work, budgets, evidence cache and clear completion | Diagnostic/default lint run applicable C2/C3; required failures never pass |
| M4 — External TLA MVP | Native model jobs, SANY/TLC process adapter, pinned result protocol, receipts and diagnostics | Safe and bad fixtures through actual Simple CLI/admission; no bootstrap Java dependency |
| M5 — Common DSL and Lean | Verification parser/IR, deterministic TLA export, existing Lean compatibility and proposition identity | Same supported predicates across qualified routes; golden/exporter negative controls |
| M6 — Runtime and linkage | Diagnostic full/delta generation, baseline/trigger qualification, real trace projection and replay | No production full scans; missing-trigger detection; concrete model-to-implementation regression |
| M7 — STile and backend matrix | Typed/domain parity, one scoped vendor extension, CPU oracle and qualified NVIDIA routes; wider provider migration | Independent packages, target-specific negative cases, numerical and device coverage |
| M8 — Continuous architecture | EADR drift, feature views, property/mutation/differential campaigns, simulation and risk admission | Measurable recurrence reduction, trustworthy coverage and bounded operational cost |

M4 can begin after M0 using native .tla files; it does not wait for M1/M2 or a new DSL. Trust/coverage work and the external adapter can proceed in parallel. M5 uses the generic seam or external .sverify mode. Do not delay the first useful model/check/receipt/admission path until every backend has migrated.

### 22.2 First TLA+ vertical slice

The first production completion packet must contain:

1. One exact model and configuration linked to the actual build-runner or loader owner.
2. A safe run and meaningful deliberately broken cases.
3. Tool errors, missing tools, unsupported capability and timeout fixtures.
4. A trusted normalized receipt and an admission decision that accepts/rejects correctly.
5. Source-mapped diagnostics and preserved counterexamples.
6. At least one implementation binding/trace regression, or an explicit model-only scope until that binding is delivered.
7. Performance observations showing ordinary host builds do not load the provider.

Appendix A supplies a tested native seed, not completion of these Simple integration steps.

### 22.3 Bootstrap and release

| Stage | Policy |
|---|---|
| Phases 1/2 | Preserve the viable minimal compiler, host interface and known-good recovery path |
| Phase 3 | Host CPU path remains minimal/static where appropriate; no unselected Java, Lean, solver, GPU or MLIR dependency |
| Phase 3 extensions | Add selected cross-target/debug packages only after existing host admission |
| Phase 4 | Independently package configured debug/release provider matrix and qualify it |
| Release | Exact artifacts, target/tool coverage, required evidence, clean/incremental and static/dynamic conformance |

Retain current Hello World admission order, immutable producer artifacts, isolated outputs and rollback. A missing optional unselected backend cannot break an unrelated host-only build. A missing release-required backend blocks that release's completeness.

Use existing generated/cache roots and package conventions. Do not delete older working backend paths before equivalence and release qualification. If a frontend performance budget fails, optimize or explicitly review the change; do not remove mandatory correctness to make a benchmark pass.

## 23. Acceptance criteria

These are implementation acceptance requirements. Only the native seed executions explicitly marked in Appendix A have been run for this document.

### 23.1 Frontend, domains and providers

| ID | Scenario | Required result |
|---|---|---|
| FE-01 | Install a domain using the qualified seam | Dynamic frontend checksum unchanged; affected source rechecks |
| FE-02 | Change only E3 extension grammar | Parent domain parser and frontend reused; affected payload cache invalidates |
| FE-03 | Domain-free compilation | No domain metadata allocation or unused provider loading; measured budget |
| FE-04 | Capture ambiguity, malformed nesting, missing import or alias collision | Deterministic source-mapped error; no global syntax mutation |
| FE-05 | Generated/domain code introduces a dependency/effect | Attributed edge and mandatory checks appear |
| BE-01 | Missing required attribute/op/lowering | Earliest authoritative failure before artifact publication |
| BE-02 | Unknown required schema, corrupt bounds, ABI mismatch or unavailable package | Distinct non-success; no fallback claim of support |
| BE-03 | Optional hint versus semantic requirement | Hint may warn; precision/order/safety cannot weaken |
| BE-04 | Provider swap with in-flight handles | Safe drain/epoch behavior; stale publication rejected |
| BE-05 | Static versus dynamic provider | Equivalent defined behavior; relink distinguished from frontend rebuild |

### 23.2 Formal tools and source linkage

| ID | Scenario | Required result |
|---|---|---|
| TLA-01 | Safe seed and four negative controls | Expected property outcomes; native results in Appendix A, Simple integration still pending |
| TLA-02 | Tool exit/protocol malformed, missing completion or zero required properties | No qualifying success |
| TLA-03 | Requested unsupported JSON/other capability | Unsupported; requirement is not silently removed |
| TLA-04 | Liveness with symmetry | Preflight rejection |
| TLA-05 | Changed model/config/assumption/fairness/import/tool | Relevant receipt invalidates |
| TLA-06 | DSL export differs from independent reference/golden model | Failed exporter qualification |
| TLA-07 | Observed violation but incomplete trace | Violation retained; trace incompleteness visible |
| TLA-08 | Counterexample lacks concrete realizability mapping | Model regression retained; implementation replay marked NeedsMapping |
| LEAN-01 | Existing contract and native escape corpus | Supported behavior preserved |
| LEAN-02 | Same theorem name but changed proposition/definitions | Binding invalidates |
| LEAN-03 | Transitive sorry/admitted or unapproved native assumption | Strong proof qualification fails |
| LEAN-04 | TLC finite success or model proof only | No automatic source/backend/artifact promotion |
| TRACE-01 | Lost event, wrong initial state/epoch or unknown projection | Incomplete/refused conformance |
| TRACE-02 | Valid complete concrete trace contradicts model | Reproducible mismatch, not discarded observation |

### 23.3 Runtime invariants

| ID | Scenario | Required result |
|---|---|---|
| INV-01 | Fast/robust startup, restore, normal update and fallback | No full optional invariant scan |
| INV-02 | Insert/delete/replace/bulk/rollback | Qualified delta and full diagnostic results agree |
| INV-03 | Alias/SFFI/unsafe write bypasses trigger | Rejected/prohibited or monitor claim invalidated before trust |
| INV-04 | Restored summary has wrong state/schema/monitor/epoch | Rejected baseline |
| INV-05 | Concurrent/reentrant update and publication | Data/summary atomicity and consistent diagnostic snapshot |
| INV-06 | Missing-trigger or always-success monitor mutant | Intended test/qualification failure |
| INV-07 | Optional instrumentation statically disabled | No executed probe/allocation/state at disabled sites, measured |
| INV-08 | Diagnostics disabled | Mandatory safety/authorization/error checks remain effective |

### 23.4 Architecture, caching and trusted admission

| ID | Scenario | Required result |
|---|---|---|
| ARCH-01 | Managed dependency endpoint unassigned | Explicit coverage failure |
| ARCH-02 | Required selector becomes empty | Failure or protected explicit no-obligation decision |
| ARCH-03 | Macro/generated/SFFI/AOP/DI/dynamic edge bypass | Correct boundary checking and origin |
| ARCH-04 | Exception expires or candidate expands baseline | Applicable admission blocks pending authorized change |
| CACHE-01 | Previously absent dependency/provider/file appears | Correct dependent invalidation |
| CACHE-02 | Clean versus incremental edit/order/target sequences | Equivalent obligations, diagnostics and eligibility |
| CACHE-03 | Reuse of a completed result | Original run provenance retained; fresh candidate admission |
| TRUST-01 | Candidate replaces checker/dispatcher with success | Trusted verifier still rejects the failing candidate |
| TRUST-02 | Fake/wrong-artifact/unexpected-producer/stale receipt | Admission refuses |
| TRUST-03 | Base/merge candidate/policy changes after checking | Reevaluation or validated complete input reuse |
| TRUST-04 | Timeout, cancellation, OOM or missing required tool | Typed non-success; no admitted “fully verified” result |

### 23.5 Performance, documentation and releases

| ID | Scenario | Required result |
|---|---|---|
| PROF-01 | Diagnostic build/default lint | Applicable affected C2/C3 jobs selected automatically |
| PROF-02 | Resource/latency measurement | Main and combined worker costs reported; preserved fast budgets |
| TILE-01 | Portable versus vendor-extension kernel | Explicit capability/semantics; no hidden provider selection |
| TILE-02 | CPU, C++ and direct Tile IR routes | Only qualified target/tool profiles admitted; defined-output comparisons |
| TILE-03 | Tails, shapes, masks, alias and memory-order negative cases | Correct rejection or validated behavior |
| DOC-01 | Examples outside default SDoctest roots | Clearly illustrative or explicitly extracted and executed |
| BOOT-01 | Host-only bootstrap without optional toolchains | Existing supported host route succeeds |
| BOOT-02 | Release provider matrix | Completeness reflects executed coverage, not planned support |

## 24. Metrics, risks and limits

### 24.1 Measure outcomes

Track recurring defects by root-cause class; escaped critical defects; unclassified architecture edges; empty required scopes; stale/incomplete evidence; replay reproducibility; critical negative-control coverage; meaningful mutant survival; delta/full disagreements; bootstrap latency and memory; and repair attempts/tokens per qualified task.

Record denominators, workload and scope. PR volume, revert rate, comment count and one aggregate trust score cannot substitute for these observations.

### 24.2 Main risks and responses

| Risk | Response |
|---|---|
| Elegant DSL with incorrect semantics | Small typed core, explicit action/numeric rules, independent exporter fixtures |
| Generic extension seam becomes a universal compiler framework | Start with one existing block and two concrete domains; minimal shared utilities |
| Models drift from implementation | Explicit projection/refinement ownership, trace qualification and counterexample regressions |
| Incremental monitor misses writes | Complete mutation contract, atomic publication and missing-trigger mutants |
| Tool documentation differs from installed binary | Digest-pinned conformance and capability probing |
| Capability manifest overstates implementation | Generated actual entry coverage plus selected-provider validation |
| Agents alter the problem to make it pass | Trusted statements, assumptions, checker bytes and protected promotion |
| Evidence cache appears current incorrectly | Complete positive/negative inputs, immutable receipts and fresh admission |
| Heavy checking overwhelms development | Affected scopes, shared facts, bounded workers and explicit incompleteness |
| Migration destabilizes bootstrap | Small vertical slices, static recovery route, phase admission and rollback |

### 24.3 Validation and remaining work

**Executed for this revision:** SANY and TLC on the native finite model and four negative controls; a trace-flag capability probe; document structural/reference checks described in the delivery. The model checks are real but deliberately small.

**Not executed here:** Simple compilation, common DSL parser/exporter, a Simple TLA backend package, Lean proof compilation, model-to-production refinement, SSpec replay integration, incremental monitor generation, GPU/hardware qualification, or Simple performance benchmarks. Repository observations are targeted and pinned, not a full current release audit.

**Deferred:** whole-program TLA extraction, universal formal verification of every backend, unrestricted dependent typing, arbitrary global grammar plugins, a new graph database, and always-on production model checking. Add them only when concrete requirements justify their complexity.

The implementation priority is to close trust/coverage gaps and deliver one real model-to-tool-to-receipt-to-admission path, then extend shared syntax, runtime linkage and backend coverage using measured evidence.

## 25. Glossary

| Term | Meaning |
|---|---|
| Domain | Semantic area with a portable interface, optional grammar and typed IR |
| Domain plugin | Independently versioned parser/validator/lowerer for that area |
| Backend extension dialect | Explicitly imported scoped vocabulary and semantics; not the selected provider |
| Provider/backend | Implementation of lowering, codegen, analysis, proof/checking or execution |
| Region | Bounded payload captured by the core and parsed by its owner |
| STile | Simple Tile (formerly "Simple Tile DSL"); stile is the proposed region alias |
| Transition IR | State/action/temporal subset of the verification domain representation |
| Invariant | Predicate intended to hold at specified valid states or boundaries |
| Incremental monitor | Qualified preservation check using changes and maintained summaries |
| Refinement | Established relationship between concrete behavior and a specification |
| Trace projection | Explicit mapping from observed implementation state/events to a model |
| Stuttering | Step that leaves the relevant abstract state unchanged |
| Non-vacuity | Evidence that a selected obligation has meaningful scope/reachable premises |
| EADR | ADR linked to enforceable obligations and their evidence |
| Managed scope | Explicit population covered by strict architecture/verification policy |
| Receipt | Structured record of a particular check, subject, scope and original execution |
| Qualification | Evaluation of whether evidence supports a requested claim |
| Admission | Policy decision for an exact candidate/artifact |
| TCB | Trusted components and assumptions on which a claim depends |
| Negative dependency | Relevant absence or set-membership fact whose change invalidates work |

## 26. References

Sources below support repository observations and external tool/research claims. Architectural decisions, budgets and new grammar in this document are proposals. Repository links are pinned to the audited main revision; live external documentation must be paired with a pinned implementation toolchain.

### 26.1 Repository evidence

| ID | Source |
|---|---|
| S-README | [Pinned project README][S-README] |
| S-REG | [Block registry implementation][S-REG] |
| S-BLOCK | [Custom-block proposal][S-BLOCK] |
| S-REGIONS | [Domain-region research][S-REGIONS] |
| S-TRAIL | [Trailing blocks specification][S-TRAIL] |
| S-MACRO | [Macro specification and partial support][S-MACRO] |
| S-LEAN | [Lean verification contract][S-LEAN] |
| S-STATUS | [FormalStatus source][S-STATUS] |
| S-RECEIPT | [Evidence receipt source][S-RECEIPT] |
| S-GATE | [Verified release gate source][S-GATE] |
| S-COMPOSE | [Dynamic composition assurance][S-COMPOSE] |
| S-LAYER | [MDSOC layer checker][S-LAYER] |
| S-TRACE | [Shared traceability architecture][S-TRACE] |
| S-TRACECFG | [Traceability configuration][S-TRACECFG] |
| S-DOCTEST | [SDoctest configuration][S-DOCTEST] |
| S-RUNNER | [BuildRunner facade][S-RUNNER] |
| S-CI | [Required-gates workflow][S-CI] |
| S-GATEREG | [Canonical must-check gate registry][S-GATEREG] |

### 26.2 Primary tools and research

| ID | Source |
|---|---|
| R-HARNESS | [OpenAI — Harness engineering (2026)][R-HARNESS] |
| R-MLIR | [MLIR — Extensible and dynamic dialects][R-MLIR] |
| R-IRDL | [MLIR — IRDL][R-IRDL] |
| R-TLC | [TLA+ tools — Using the tools (development documentation)][R-TLC] |
| R-TLC-REL | [TLA+ tools — Pinned v1.7.4 release][R-TLC-REL] |
| R-SYMMETRY | [TLC — Model values and symmetry][R-SYMMETRY] |
| R-TRACE | [TLA+ — Implementation trace-validation manual][R-TRACE] |
| R-LEAN | [Lean — Validating a Lean proof][R-LEAN] |
| R-CCF | [CCF — Formal verification and trace validation][R-CCF] |
| R-VEIL | [Veil — Verification of transition systems using Lean][R-VEIL] |
| R-QUINT | [Quint — Model-based testing][R-QUINT] |
| R-APALACHE | [Apalache — Supported features and semantic limitations][R-APALACHE] |
| R-FDB | [FoundationDB — Engineering and deterministic simulation][R-FDB] |
| R-CSMITH | [Yang et al. — Finding and Understanding Bugs in C Compilers (2011)][R-CSMITH] |
| R-EMI | [Le et al. — Compiler Validation via Equivalence Modulo Inputs (2014)][R-EMI] |
| R-ALIVE | [Lopes et al. — Alive2: Bounded Translation Validation for LLVM (2021)][R-ALIVE] |
| R-MUTATION | [Google Research — Practical Mutation Testing at Scale (2021)][R-MUTATION] |
| R-BUILD | [Mokhov et al. — Build Systems à la Carte (2018)][R-BUILD] |
| R-RIKER | [Curtsinger and Barowy — Riker (USENIX ATC 2022)][R-RIKER] |
| R-SLSA | [SLSA v1.2 — Verifying artifacts][R-SLSA] |
| R-CUDA | [NVIDIA — CUDA Tile C++ API reference][R-CUDA] |
| R-TILE-TYPES | [NVIDIA — Tile IR 13.4 type system][R-TILE-TYPES] |
| R-TILE-MEM | [NVIDIA — Tile IR 13.5 memory model][R-TILE-MEM] |
| R-ARCHUNIT | [ArchUnit — Architecture tests, coverage and baselines][R-ARCHUNIT] |
| R-CHESS | [Microsoft Research — Finding and Reproducing Heisenbugs (2008)][R-CHESS] |
| R-SHUTTLE | [AWS Labs — Shuttle][R-SHUTTLE] |
| R-LOOM | [Loom — Rust concurrency model testing and limits][R-LOOM] |
| R-GENMC | [MPI-SWS — GenMC and weak-memory checking][R-GENMC] |
| R-CRASH | [Mohan et al. — CrashMonkey/B3 (OSDI 2018)][R-CRASH] |
| R-BOMBADIL | [Antithesis — Bombadil][R-BOMBADIL] |
| R-GITHUB | [GitHub — Rulesets and required checks][R-GITHUB] |

[S-README]: https://github.com/ormastes/simple/blob/6a7fa7e1b0e97c7b9c0a0cb1ed665c32151953e4/README.md
[S-REG]: https://github.com/ormastes/simple/blob/6a7fa7e1b0e97c7b9c0a0cb1ed665c32151953e4/src/compiler/15.blocks/blocks/registry.spl
[S-BLOCK]: https://github.com/ormastes/simple/blob/6a7fa7e1b0e97c7b9c0a0cb1ed665c32151953e4/doc/05_design/language/custom_blocks/custom_blocks_proposal.md
[S-REGIONS]: https://github.com/ormastes/simple/blob/6a7fa7e1b0e97c7b9c0a0cb1ed665c32151953e4/doc/01_research/infra/tooling/all_regions.md
[S-TRAIL]: https://github.com/ormastes/simple/blob/6a7fa7e1b0e97c7b9c0a0cb1ed665c32151953e4/doc/06_spec/feature/usage/trailing_blocks_spec.md
[S-MACRO]: https://github.com/ormastes/simple/blob/6a7fa7e1b0e97c7b9c0a0cb1ed665c32151953e4/doc/06_spec/feature/language/macro_spec.md
[S-LEAN]: https://github.com/ormastes/simple/blob/6a7fa7e1b0e97c7b9c0a0cb1ed665c32151953e4/doc/04_architecture/infra/misc/lean_verification_contract.md
[S-STATUS]: https://github.com/ormastes/simple/blob/6a7fa7e1b0e97c7b9c0a0cb1ed665c32151953e4/src/compiler/00.common/assurance/formal_status.spl
[S-RECEIPT]: https://github.com/ormastes/simple/blob/6a7fa7e1b0e97c7b9c0a0cb1ed665c32151953e4/src/compiler/00.common/assurance/evidence_receipt.spl
[S-GATE]: https://github.com/ormastes/simple/blob/6a7fa7e1b0e97c7b9c0a0cb1ed665c32151953e4/src/compiler/00.common/assurance/verified_release_gate.spl
[S-COMPOSE]: https://github.com/ormastes/simple/blob/6a7fa7e1b0e97c7b9c0a0cb1ed665c32151953e4/src/compiler/00.common/assurance/dynamic_composition.spl
[S-LAYER]: https://github.com/ormastes/simple/blob/6a7fa7e1b0e97c7b9c0a0cb1ed665c32151953e4/src/compiler/85.mdsoc/layer_checker.spl
[S-TRACE]: https://github.com/ormastes/simple/blob/6a7fa7e1b0e97c7b9c0a0cb1ed665c32151953e4/doc/04_architecture/infra/traceability.md
[S-TRACECFG]: https://github.com/ormastes/simple/blob/6a7fa7e1b0e97c7b9c0a0cb1ed665c32151953e4/config/traceability.sdn
[S-DOCTEST]: https://github.com/ormastes/simple/blob/6a7fa7e1b0e97c7b9c0a0cb1ed665c32151953e4/config/sdoctest.sdn
[S-RUNNER]: https://github.com/ormastes/simple/blob/6a7fa7e1b0e97c7b9c0a0cb1ed665c32151953e4/src/app/buildrunner/runner.spl
[S-CI]: https://github.com/ormastes/simple/blob/6a7fa7e1b0e97c7b9c0a0cb1ed665c32151953e4/.github/workflows/required-gates.yml
[S-GATEREG]: https://github.com/ormastes/simple/blob/6a7fa7e1b0e97c7b9c0a0cb1ed665c32151953e4/config/check/must_check_gates.sdn
[R-HARNESS]: https://openai.com/index/harness-engineering/
[R-MLIR]: https://mlir.llvm.org/docs/DefiningDialects/
[R-IRDL]: https://mlir.llvm.org/docs/Dialects/IRDL/
[R-TLC]: https://github.com/tlaplus/tlaplus/blob/master/USE.md
[R-TLC-REL]: https://github.com/tlaplus/tlaplus/releases/tag/v1.7.4
[R-SYMMETRY]: https://dl.tlapl.us/tlatoolbox/doc/model/model-values.html
[R-TRACE]: https://github.com/tlaplus/vscode-tlaplus/blob/master/resources/knowledgebase/tlc-trace-validation.md
[R-LEAN]: https://lean-lang.org/doc/reference/latest/ValidatingProofs/
[R-CCF]: https://ccf.dev/main/architecture/verification.html
[R-VEIL]: https://veil.dev/
[R-QUINT]: https://quint.sh/docs/model-based-testing
[R-APALACHE]: https://apalache-mc.org/docs/apalache/features.html
[R-FDB]: https://apple.github.io/foundationdb/engineering.html
[R-CSMITH]: https://www.flux.utah.edu/paper/yang-pldi11/
[R-EMI]: https://web.cs.ucdavis.edu/~su/publications/emi.pdf
[R-ALIVE]: https://doi.org/10.1145/3453483.3454030
[R-MUTATION]: https://research.google/pubs/practical-mutation-testing-at-scale-a-view-from-google/
[R-BUILD]: https://www.microsoft.com/en-us/research/publication/build-systems-la-carte/
[R-RIKER]: https://www.usenix.org/conference/atc22/presentation/curtsinger
[R-SLSA]: https://slsa.dev/spec/v1.2/verifying-artifacts
[R-CUDA]: https://docs.nvidia.com/cuda/cuda-tile-cpp-api-reference/index.html
[R-TILE-TYPES]: https://docs.nvidia.com/cuda/tile-ir/13.4/sections/types.html
[R-TILE-MEM]: https://docs.nvidia.com/cuda/tile-ir/13.5/sections/memory_model.html
[R-ARCHUNIT]: https://www.archunit.org/userguide/html/000_Index.html
[R-CHESS]: https://www.microsoft.com/en-us/research/publication/finding-and-reproducing-heisenbugs-in-concurrent-programs/
[R-SHUTTLE]: https://github.com/awslabs/shuttle
[R-LOOM]: https://docs.rs/loom/latest/loom/
[R-GENMC]: https://plv.mpi-sws.org/wmc/
[R-CRASH]: https://www.usenix.org/conference/osdi18/presentation/mohan
[R-BOMBADIL]: https://github.com/antithesishq/bombadil
[R-GITHUB]: https://docs.github.com/en/repositories/configuring-branches-and-merges-in-your-repository/managing-rulesets/available-rules-for-rulesets


## Appendix A: Executed TLA+ model and reproduction

### A.1 Scope and tool identity

This native model was executed on 2026-11-30. It is a finite adapter/conformance seed, not a model automatically extracted from Simple or a proof of the production build runner.

Tasks 1 and 2 are independent roots. Task 3 depends on both. Two workers make conflicting ownership reachable when its guard is removed. This corrects the earlier two-task-chain example, whose ordering would not exercise that ownership defect.

The selected release is [TLA+ tools v1.7.4](https://github.com/tlaplus/tlaplus/releases/tag/v1.7.4). The exact asset is [tla2tools.jar](https://github.com/tlaplus/tlaplus/releases/download/v1.7.4/tla2tools.jar). Its banner is TLC2 Version 2.19 of 08 August 2024, revision 5a47802; the jar manifest records 5a47802b5c391f59ecdd44117981f4ff8c0656ba. The observed runtime was OpenJDK 21.0.13.1 on Linux x86_64. One TLC worker and a 512 MiB heap were used. This is not a Simple performance benchmark.

| Input/output | SHA-256 |
|---|---|
| Tool jar | 936a262061c914694dfd669a543be24573c45d5aa0ff20a8b96b23d01e050e88 |
| BuildRunner.tla | cca6ed2444a6bf780912c0dad69f3eab2698ae1a6067911be7b9cf329c006a6d |
| BuildRunner.cfg | 5b0ed036534344af693f748ad64a4c3e2cc3c9a20e54bfb3f4cce431dc79b776 |
| Original safe TLC log | 5eb6bb30ca90b485e756622636caf83dcabc9b63f6cd76e3af2a842dca9eea0d |

The jar's SHA-1 also matched the official release checksum bee4a54f3ee3d4afc347c3240ec2d9e93b075104. Tool fingerprints identify the observed bytes; they do not establish the correctness of the checker.

### A.2 Exact tested BuildRunner.tla

Save the following block as BuildRunner.tla using UTF-8 and LF newlines, including the final newline.

~~~tla
---- MODULE BuildRunner ----
EXTENDS Naturals, FiniteSets
CONSTANTS Tasks, Workers, NoWorker, Deps
VARIABLES state, owner
vars == <<state, owner>>
ExampleDeps == [t \in Tasks |-> IF t = 3 THEN {1, 2} ELSE {}]
Init == /\ state = [t \in Tasks |-> "Pending"]
        /\ owner = [t \in Tasks |-> NoWorker]
Ready(t) == \A d \in Deps[t] : state[d] = "Published"
Free(w) == \A t \in Tasks : owner[t] # w
Start(t, w) == /\ state[t] = "Pending"
               /\ Ready(t)
               /\ Free(w)
               /\ state' = [state EXCEPT ![t] = "Running"]
               /\ owner' = [owner EXCEPT ![t] = w]
Publish(t) == /\ state[t] = "Running"
              /\ Ready(t)
              /\ state' = [state EXCEPT ![t] = "Published"]
              /\ owner' = [owner EXCEPT ![t] = NoWorker]
Fail(t) == /\ state[t] = "Running"
           /\ state' = [state EXCEPT ![t] = "Failed"]
           /\ owner' = [owner EXCEPT ![t] = NoWorker]
Cancel(t) == /\ state[t] = "Pending"
             /\ \E d \in Deps[t] : state[d] \in {"Failed", "Cancelled"}
             /\ state' = [state EXCEPT ![t] = "Cancelled"]
             /\ UNCHANGED owner
Work == \/ \E t \in Tasks, w \in Workers : Start(t,w)
        \/ \E t \in Tasks : Publish(t) \/ Fail(t) \/ Cancel(t)
Terminal == \A t \in Tasks : state[t] \in {"Published", "Failed", "Cancelled"}
Next == Work \/ (Terminal /\ UNCHANGED vars)
TypeOK == /\ state \in [Tasks -> {"Pending", "Running", "Published", "Failed", "Cancelled"}]
          /\ owner \in [Tasks -> (Workers \cup {NoWorker})]
NoInvalidPublication == \A t \in Tasks : state[t] = "Published" => Ready(t)
OwnerMatchesState == \A t \in Tasks : (owner[t] # NoWorker) <=> (state[t] = "Running")
SingleOwner == \A w \in Workers : Cardinality({t \in Tasks : owner[t] = w}) <= 1
NoStuckNonterminal == Terminal \/ ENABLED Work
Spec == Init /\ [][Next]_vars /\ WF_vars(Work)
Completion == <>Terminal
====
~~~

### A.3 Exact tested BuildRunner.cfg

~~~text
SPECIFICATION Spec
CONSTANTS
  Tasks = {1, 2, 3}
  Workers = {1, 2}
  NoWorker = 0
  Deps <- ExampleDeps
INVARIANTS TypeOK NoInvalidPublication OwnerMatchesState SingleOwner NoStuckNonterminal
PROPERTY Completion
CHECK_DEADLOCK TRUE
~~~

The terminal self-loop permits legitimate completion while CHECK_DEADLOCK remains TRUE. NoStuckNonterminal separately asserts that unfinished work has an enabled transition. Weak fairness of Work suffices for this finite monotonic seed; it is not a general scheduler fairness policy.

The NoWorker value is outside Workers in this configuration. ExampleDeps is specifically the documented three-task graph, not a parameterized theorem for arbitrary dependency graphs.

### A.4 Reproduction

Place the exact pinned jar beside the two files, or substitute its absolute path. Run each case in its own working directory with a fresh state directory:

~~~sh
java -cp tla2tools.jar tla2sany.SANY BuildRunner.tla
java -Xmx512m -cp tla2tools.jar tlc2.TLC -tool -workers 1 -metadir states -config BuildRunner.cfg BuildRunner.tla
~~~

The recorded successful run reported five invariants and Completion with no violation, 82 generated states, 36 distinct states, an empty remaining queue, and graph-search depth 7. TLC uses state fingerprints in this profile; preserve its mode and reported collision estimate in an actual receipt. The result is scoped model-checking evidence, not a mathematical proof of an unbounded system.

### A.5 Observed negative controls

Every case passed SANY syntax/semantic processing with exit 0. Each mutation starts independently from the original model, with the same configuration.

| Case | Exact mutation | TLC exit | Observed result |
|---|---|---:|---|
| Safe | None | 0 | Selected checks completed; no reported violation |
| bad_ready | Replace Ready(t) conjuncts in Start and Publish with TRUE | 12 | NoInvalidPublication violated |
| bad_free | Replace Free(w) conjunct in Start with TRUE | 12 | SingleOwner violated |
| bad_cancel | Add FALSE as a conjunct to Cancel | 12 | NoStuckNonterminal violated |
| bad_fairness | Remove the WF_vars(Work) conjunct from Spec | 13 | Completion violated; stuttering counterexample |

These numeric exit codes are observed for this pinned binary, not a universal future CLI specification. The adapter must also validate its versioned message protocol and selected-property/completion inventory.

| Mutant source | SHA-256 |
|---|---|
| bad_ready | 748cc2ffdd92a97a773b79c9c374fd89e37fb401d8ef15442338214c4eb6d908 |
| bad_free | b948f668549fae46a26fab4aa2fb31273daa8f520a9979ce1c77b495de510854 |
| bad_cancel | ade05cadb62112c9bcf62b49f972c3cd68f8356b84ad141b11bf02b1dbbc78e1 |
| bad_fairness | a4a533cde06a3ba8c9fbcb0c434a5abe0d3f63e7f9414e1414575c4a1fbdcff0 |

### A.6 Trace capability probe

A separate invocation with the requested JSON trace export flag returned exit 1 and rejected -dumpTrace as an unrecognized option. No successful JSON export was claimed.

The safe and failing model runs used -tool. Their logs contain numeric message frames and textual states. A production adapter still needs a qualified parser for those values, a source map and an implementation projection. If a job specifically requires JSON, use a separately qualified supporting binary or return Unsupported.

### A.7 What this seed does not establish

The model does not cover real scheduler code, retries, cancellation of running tasks, stale leases, producer epochs, artifact digests, durable publication, crashes, weak memory, distributed clocks or hardware. It has no implementation refinement or Simple artifact binding.

The next implementation milestone is to run native models through the actual Simple provider/coordinator/receipt/admission path, then add those production behaviors and a real trace/replay binding. The native checks above make that milestone concrete and testable; they do not claim it is finished.
