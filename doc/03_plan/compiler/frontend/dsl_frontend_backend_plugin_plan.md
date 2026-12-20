# Simple DSL, Frontend, LSP, and Backend Plugin Architecture

## Consolidated decisions, design, and implementation plan

**Document version:** 1.0 — 2026-12-01  
**Status:** Proposed implementation baseline; repository observations are identified separately.  
**Repository:** [ormastes/simple](https://github.com/ormastes/simple), release/1.0.0  
**Refreshed source snapshot:** commit `47d7bc80d7d2dc6c14f8f3a59b3b41c4cf21bd19`, tree `d69efd7458480bc900c85bc419c5456dea8fa7f3`.  
**Earlier review context:** tree `50736af4f9be2c9a77cbb5e9e77e73865d67cf12` supplied in the discussion. The two trees have not been exhaustively compared.

> Saved verbatim from the owner request of 2026-12-01. Execution state:
> `.spipe/dsl-frontend-backend-plugin/state.md`. Summary:
> `dsl_frontend_backend_plugin_plan_tldr.md`.

This document consolidates the requested DSL, frontend, backend, and LSP design into one implementation plan. It makes inline DSL blocks and external DSL files two containers for the same language service. It moves DSLs that need only ordinary Simple syntax onto the existing Simple parser, while retaining domain validation and specialized lowering in optional providers.

“Keep the frontend to normal Simple and SDN” means that **Simple and passive SDN are the only built-in language grammars**. The compiler must also retain ordinary name resolution, type and ownership checking, required effect checks, structural IR verification, source management, and a small generic extension boundary.

All new manifest fields, service operations, region entry modes, source associations, and code examples below are design specifications. They have not been compiled or established as already implemented. No compiler builds, binary dependency inspections, runtime plugin qualification, or performance measurements were executed for this document.

---

## Contents

1. [Final architectural decisions](#1-final-architectural-decisions)
2. [Verified repository starting point](#2-verified-repository-starting-point)
3. [The four independent choices](#3-the-four-independent-choices)
4. [Architecture and ownership](#4-architecture-and-ownership)
5. [One DSL in a block or an external file](#5-one-dsl-in-a-block-or-an-external-file)
6. [Refactoring compatible DSLs onto the Simple parser](#6-refactoring-compatible-dsls-onto-the-simple-parser)
7. [Discovery, imports, aliases, and framing](#7-discovery-imports-aliases-and-framing)
8. [Tags, formats, callbacks, and SDN rules](#8-tags-formats-callbacks-and-sdn-rules)
9. [Compilation and validation stages](#9-compilation-and-validation-stages)
10. [Frontend and domain service contracts](#10-frontend-and-domain-service-contracts)
11. [Frontend and backend pairing](#11-frontend-and-backend-pairing)
12. [Shared compiler and LSP language services](#12-shared-compiler-and-lsp-language-services)
13. [Performance and the ordinary Simple path](#13-performance-and-the-ordinary-simple-path)
14. [Incremental results and cache correctness](#14-incremental-results-and-cache-correctness)
15. [Manifests, packaging, and bootstrap](#15-manifests-packaging-and-bootstrap)
16. [DSL migration inventory](#16-dsl-migration-inventory)
17. [Implementation plan](#17-implementation-plan)
18. [Acceptance and qualification](#18-acceptance-and-qualification)
19. [Compatibility and migration policy](#19-compatibility-and-migration-policy)
20. [Rebuild boundaries and completion criteria](#20-rebuild-boundaries-and-completion-criteria)
21. [Evidence and references](#21-evidence-and-references)

---

## 1. Final architectural decisions

### 1.1 The central rule

**The core understands Simple, passive SDN, and a generic domain boundary. Domain providers own domain meaning. Backend providers own target-specific lowering and correctness. The compiler and LSP consume the same language services.**

A domain does not need a new parser merely because it needs compile-time checks, an optimizer, a code generator, a schema, or editor support.

### 1.2 Decisions to implement

| ID | Decision |
| --- | --- |
| D01 | Keep one authoritative Simple grammar and shared parser service, and one authoritative passive SDN grammar and service. Share their contracts across compiler, interpreter, and LSP; qualify optimized parser engines against the reference semantics. |
| D02 | For foreign syntax embedded in Simple, require an imported named region: `alias{ payload }`. An external file is the alternative container and needs no outer region. |
| D03 | For Simple-compatible domain code, use normal Simple functions, types, callbacks, attributes, and explicit macros. A named domain region is optional and must reuse the Simple parser for its contents. |
| D04 | A library-only DSL needs no compiler plugin. Add a provider when static domain validation, symbolic capture, domain IR, specialized lowering, or domain tooling justifies it. |
| D05 | Every source profile explicitly declares its grammar, supported entry rules, source containers, semantic contract, and output contract. File extensions and inline aliases refer to that profile. |
| D06 | A foreign DSL provider intended for portable authoring must support both a block and a file form for at least one common entry rule. Module-only features may remain additional entry rules. |
| D07 | SDN can describe bounded tag, argument, effect, and shape rules. More complex checks call an admitted provider. Neither mechanism adds new tokens or productions to the Simple grammar. |
| D08 | Complete the existing generic capture/catalog/loader seams. Do not introduce a competing registry, an unrelated plugin manager, or a core AST variant for each DSL. |
| D09 | Pair frontend/domain providers with backends only when their outputs require it. Pairing uses typed contracts and capabilities; target/backend selection remains build and driver policy. |
| D10 | Preserve `BackendPortV1` and the existing native `simple_backend_plugin_v1` contract. New frontend and domain-IR operations use explicitly versioned interfaces. |
| D11 | LSP shares parsers, semantic rules, symbol identities, source maps, and diagnostics with compilation. LSP owns protocol handling, interactive scheduling, and editor state. |
| D12 | Load optional analysis and backend code on demand. A domain-free compilation loads no optional domain provider; editor analysis does not eagerly load code generators. |
| D13 | Required language, domain, ABI, and target correctness checks remain required in release builds. Expensive optional diagnostics have separate policies and budgets. |
| D14 | Extend source and editor support without changing the frontend executable once the generic interfaces are qualified. A changed core language rule or incompatible ABI remains a core change. |

### 1.3 What a DSL block means

A DSL block is a **domain dispatch boundary**, not an assertion that its payload always has a foreign grammar.

- `sql{ SELECT ... }` needs the SQL grammar provider.
- `ui{ element("button", ...) }` may use the ordinary Simple expression parser plus UI semantics.
- `element("button", ...)` can receive the same UI checks without a DSL block, through an explicitly imported, resolved API.
- A regular library call needs neither a compiler plugin nor a DSL block.
- A string containing SQL remains a string unless an explicit SQL API/profile asks the provider to interpret it.

Foreign contents must not be inserted into an ordinary Simple indentation block through a form such as raw `sql: SELECT ...`. Normal Simple indentation remains available wherever the existing Simple grammar already accepts it.

---

## 2. Verified repository starting point

This section records source observations at the pinned commit. It is not a feature-completeness or runtime certification.

| Area | Observed source | Consequence for this design |
| --- | --- | --- |
| Block registry | `registry.spl` directly imports and registers `m`, `loss`, `nograd`, `sh`, `sql`, `re`, `json`, and `md`. [R01] | Move optional implementation imports out of the core registry composition. |
| Existing block contract | `BlockDefinition` has parse, validation, outline, highlighting, completion, hover, and signature-help hooks, many with default implementations. [R02] | Reuse this ownership model; adapt hooks to shared snapshots and versioned services. Their presence does not prove a stable native frontend ABI. |
| Session catalog | The catalog models explicit aliases, frozen session state, E0–E4 extensions, and rejects extensions that implicitly select a backend provider. [R03] | Extend this catalog instead of creating another one. |
| Current capture helper | Its implementation assumes particular quotes, escapes, comments, and balanced braces. Its raw-escape flag does not implement a universal raw fence. [R03] | Qualify framing per grammar; arbitrary foreign payloads cannot use one simplistic scanner. |
| Registration workflow | The block module warns that runtime registration cannot retroactively make a later literal lexable in the same compilation unit. Its fluent builder workflow is explicitly in development. [R04] | Resolve compile-time source profiles before parsing affected bodies. |
| Frontend domain knowledge | `block_types.spl` contains math-specific modes and flags. The outline lexer contains a larger hardcoded list of region names than the default registry. [R05] [R06] | Move domain policy and name lists to descriptors consumed by both compiler and LSP. |
| File extension handling | The inspected table hardcodes `spl`, `simple`, `sscript`, `ssh`, and `sdn`. [R07] | Replace routing policy with a generated, validated source-profile index and compatibility entries. |
| SDN | An independent parser returns `SdnValue` and treats bare identifiers as data strings. [R08] | SDN is a separate passive data grammar, not Simple under another extension. |
| Parse adapters | The SDN adapter supplies normalized parse observations. Its header says the shell adapter is absent because of a type-name collision. [R09] | Reuse the existing parse infrastructure without claiming complete language-provider integration. |
| SHS | The SimpleOS guide documents POSIX-style shell syntax for `.shs`. The earlier Simple-shell proposal adds syntax beyond ordinary Simple. [R10] [R11] | Preserve shell files and separate a Simple task API from a shell grammar. |
| IRDSL | The existing parser recognizes its own instruction-definition syntax. [R12] | Treat current `.irdsl` as a distinct grammar during migration. |
| Backend interfaces | The internal typed `BackendPortV1` and the native C ABI are separate contracts. The native ABI has session compile/finalize/diagnostic/buffer operations and retained batching. [R13] [R14] | Preserve both, and add explicit frontend/domain extensions only where needed. |
| Dynamic admission | The V1 loader labels its local projection synthetic and its attestation unknown. The native bridge explicitly omits target-list matching. [R15] [R16] | Make actual descriptor transport and admission parity an early implementation gate. |
| Build composition | A full static composition directly imports twelve backend implementations/adapters. CUDA configuration still names an older entry despite a provider entry source being present. [R17] [R18] [R19] | Inspect real link closure and reconcile packaging; source imports alone do not establish actual executable contents. |

The repository's existing deterministic architecture document already calls for a slim frontend, domain services, shared diagnostics, and a generic extension boundary. This document specializes that direction into source-profile, parser-reuse, block/file, and LSP contracts. It does not replace unrelated formal-verification or architecture policies. [R20]

---

## 3. The four independent choices

Avoid using “DSL” to mean grammar, semantics, packaging, and code generation simultaneously.

### 3.1 Grammar, semantics, container, and output

| Choice | Alternatives | Example |
| --- | --- | --- |
| Grammar | `simple`, `sdn`, or an admitted provider grammar | SQL requires a SQL parser; a typed query builder uses Simple. |
| Domain semantics | None, declarative rules, semantic callback, macro/capture, domain IR | UI tag checks do not require an HTML parser when tags are ordinary calls. |
| Source container | Normal module, inline named region, external source file | `sql{...}` and `query.sql` can select the same query entry. |
| Output | Normal Simple IR, typed data/value, artifact, versioned domain IR | A SQL query may need a database adapter; STILE may need a GPU lowering provider. |

### 3.2 Source profile model

A source profile is a versioned record with these logical fields:

| Field | Meaning |
| --- | --- |
| `profile_id` | Stable identity independent of local alias and filename. |
| `grammar_kind` | `simple`, `sdn`, or `provider`. |
| `grammar_id / grammar_version` | Exact grammar identity; a foreign provider supplies its parser. |
| `entry_rules` | Supported roots, such as expression, suite, module, data document, SQL query, or SQL module. |
| `containers` | Inline region, external file, or both. |
| `capture_contract` | How the inline boundary is found without changing payload meaning. |
| `semantic_contract` | Rules, effects, capture policy, validation phases, and exported signatures. |
| `output_contracts` | Typed values, normal IR, artifacts, or versioned domain IR. |
| `backend_requirements` | Optional required roles, target capabilities, operations, and IR compatibility. |
| `tooling_contract` | Shared parse/analysis services and optional formatting, outline, and completion capabilities. |

Extensions and aliases are **associations with a profile**, not the profile's semantic identity.

### 3.3 Relationship to the existing E0–E4 model

Keep E0–E4 as the existing extension mechanism classification. Add the independent grammar and container fields instead of replacing that classification.

- **E0 library:** ordinary Simple library behavior.
- **E1 attribute/intrinsic:** ordinary parsed constructs with an imported semantic contract.
- **E2 domain clause:** a hook in an owning domain grammar. It is Simple-compatible only if the clause already parses as Simple.
- **E3 nested region:** a nested named domain boundary admitted by its parent.
- **E4 foreign source:** a genuinely foreign grammar or source interface.

A file with a custom extension and ordinary Simple grammar is a source profile, not automatically an E4 foreign language. [R03]

### 3.4 Limits of macros

An AST macro can transform syntax that the parser accepts. A token-based macro still depends on what its lexer and token container can represent. A format validator can validate strings and parsed nodes. None of these facts makes arbitrary rejected syntax parseable without a foreign grammar boundary.

Rust's procedural macro interface is an example of token-stream-based extension; MLIR's declarative operation constraints and custom verifiers provide a useful precedent for combining data rules with callbacks. These are design references, not libraries this proposal requires Simple to adopt. [X01] [X02]

---

## 4. Architecture and ownership

### 4.1 Shared language services

~~~mermaid
flowchart TD
    CLI["Compiler and build driver"] --> Session["Shared language session"]
    LSP["LSP adapter"] --> Session
    Session --> Sources["Source profiles and immutable snapshots"]
    Sources --> Simple["Simple parser and core semantics"]
    Sources --> SDN["Passive SDN parser"]
    Sources --> Foreign["Selected foreign parser"]
    Simple --> Domain["Selected domain analysis"]
    SDN --> Domain
    Foreign --> Domain
    Domain --> Results["Typed results and diagnostics"]
    Results --> LSP
    Results --> Build["IR and artifact planning"]
    Build --> Backend["Selected backend providers"]
~~~

This diagram describes ownership and data flow, not a required daemon or a required dynamic library at each box.

### 4.2 Ownership boundaries

| Component | Owns | Boundary |
| --- | --- | --- |
| Core frontend | Simple syntax, names, types, ownership, core effects, generic region nodes, required host IR checks | No SQL, shell, math, CUDA, RTL, or proof-engine policy. |
| Built-in SDN service | Data parsing, spans, canonical data representation, basic bounded schema primitives | No arbitrary execution, imports with side effects, or general evaluator. |
| Shared source/session layer | Snapshots, source views, imports, profiles, aliases, dependency graph, diagnostics | No per-domain hardcoded names or target selection. |
| Domain provider | Foreign grammar when needed; domain validation, capture, domain IR, source mappings, domain tooling | Cannot silently bypass host checks or select a target backend. |
| Backend provider | Target capability probes, mandatory target legality, optimization, lowering, emission, output validation | Does not redefine the host grammar. |
| Loader/admission layer | Artifact identity, ABI compatibility, actual descriptor admission, lifetime, session and buffer rules | Discovery metadata alone is not proof of capability. |
| LSP adapter | Protocol negotiation, document changes, scheduling, cancellation, editor output | Does not implement a parallel grammar or weaker competing semantic checker. |
| Ordinary libraries | Runtime APIs and data structures | Remain library-only unless a compile-time extension is justified. |

### 4.3 Keep core AST and IR generic

Use one generic domain attachment/region representation containing source identity, profile identity, entry rule, source view, and typed result handles. Avoid new core variants such as `SqlNode`, `CudaNode`, or `UiNode` for every provider.

For Simple-compatible DSLs, ordinary call, attribute, declaration, and callback nodes remain ordinary Simple nodes. Attach domain ownership through compact side information only when selected nodes require it.

Domain-specific AST and IR structures belong to their provider. Shared contracts contain identifiers, spans, types at the boundary, dependency summaries, effect summaries, and versioned serialization formats.

---

## 5. One DSL in a block or an external file

### 5.1 SQL as the first vertical slice

The following is a proposed authoring contract. It assumes an explicit import has bound `sql` to the configured SQL profile.

~~~simple
val adults = sql{
    SELECT name, email
    FROM users
    WHERE age >= :min_age
}
~~~

The equivalent external payload is:

~~~sql
SELECT name, email
FROM users
WHERE age >= :min_age
~~~

Store the second payload as `queries/adults.sql` and associate it with the same profile and `query` entry rule. The source loader exposes the same typed query value/export to Simple.

Parameters such as `min_age` are declared by the query interface or an associated schema and bound explicitly at use time. The named-parameter convention is part of this proposed query-source profile; its emitter converts it to the selected database's parameter representation. Their values do not become raw SQL string substitutions. The external source does not inherit hidden local variables from an embedding site.

### 5.2 Exact equivalence guarantee

For the same payload bytes, profile, grammar version, entry rule, explicit bindings, schema, and relevant options, inline and external forms must produce equivalent normalized parse and semantic results.

Their physical source IDs and diagnostic locations differ. Debug information, generated filenames, and source maps may differ. The guarantee is semantic equivalence, not necessarily byte-identical object files.

A SQL file accepting several named queries uses a different module entry from an inline single-query expression. Both belong to the same provider, but they are not interchangeable until a defined extraction/export rule bridges them.

### 5.3 File routing

Resolve a source's profile in this order:

1. Explicit source association in the build/project configuration.
2. Unambiguous project-scoped filename pattern or extension association.
3. Installed default association permitted by the project.
4. A clear unresolved/ambiguous-source diagnostic.

Do not silently try multiple grammars until one parses. Do not silently choose PostgreSQL, SQLite, or another SQL dialect merely because the suffix is `.sql`.

The filename association chooses a frontend source profile. The build target still chooses compatible output providers.

### 5.4 Long prefixes

Keep canonical identities in metadata, such as `simple.domain.sql.postgres`. Bind short aliases such as `sql` or `pg` through explicit imports.

- Aliases are scoped to the compilation/module context.
- Two modules may use different aliases without global mutation.
- A collision in one scope is an error.
- A long canonical package ID does not need to become a repeated source prefix.
- External files remove the repeated block prefix entirely.
- One alias has one declared grammar/profile within its scope; payload text does not choose between competing meanings.

Import spellings must follow the existing Simple import grammar. Any additional import-binding facility is a generic compiler feature to qualify once, not a new spelling for every DSL.

### 5.5 Converting block to file and file to block

Provide a compiler/LSP refactoring using the provider's source contract:

1. Identify the region, entry rule, output contract, and all captured dependencies.
2. Preserve or explicitly materialize imports and parameter bindings.
3. Select an unambiguous external-file association.
4. Move the payload with its lexical content intact.
5. Replace the region with an ordinary module/export reference using the source loader's supported mechanism.
6. Reanalyze the affected graph and compare normalized results.
7. Apply a versioned edit only if the source snapshots still match.

If extraction would leave implicit lexical captures, unsupported source-relative includes, or an expression/module mismatch, report that reason and offer an explicit parameter/module transformation. A refactoring must not claim that removing two braces is universally sufficient.

---

## 6. Refactoring compatible DSLs onto the Simple parser

### 6.1 Eligibility

A DSL can reuse the Simple parser when its source is composed of already supported Simple expressions, statements, declarations, attributes, and macro forms.

Its semantics may still be specialized. A tensor kernel, register schema, UI construction function, or formal transition builder can require substantial domain checks without requiring new parsing rules.

Do not call code “Simple-compatible” merely because its indentation resembles Simple. Bare shell commands, native SQL clauses, HTML tag punctuation, mathematical implicit multiplication, and foreign proof syntax require their own grammar.

### 6.2 Three implementation levels

| Level | Implementation | Typical use |
| --- | --- | --- |
| Library only | Normal types, functions, traits, callbacks, builders | Basic tests, workflows, query construction, UI construction. |
| Library plus semantic rules | Same parser, plus imported SDN rules or provider checks over resolved/typed constructs | UI tag validation, route parameters, register constraints, format checking. |
| Library plus capture/transform | Same parser, explicit macro or typed capture contract, domain validation and IR | SQL expression capture, STILE, autodiff, RTL, formal models. |

Choose the lowest level that provides the required behavior.

### 6.3 Optional named blocks with ordinary Simple contents

Illustrative equivalent surfaces, assuming the same UI API and validation profile are active:

~~~simple
val page = element(
    "button",
    properties: {"text": "Save"},
    children: []
)
~~~

~~~simple
val page = ui{
    element(
        "button",
        properties: {"text": "Save"},
        children: []
    )
}
~~~

The second form declares an expression entry. Its contents go through the **same Simple expression parser**. The UI provider receives resolved/typed results; it does not reparse the payload.

The optional wrapper may establish an explicit domain scope or restrictions. If it changes imports, capture behavior, or allowed effects, those differences must be declared in the profile. Removing the wrapper is equivalent only when the same context is preserved.

This does not introduce braces as an alternative general-purpose Simple statement-block syntax.

### 6.4 Parser source-view contract

Add or qualify one shared parser entry facility with this conceptual shape:

~~~text
parse_source_view(
    snapshot,
    byte_range,
    entry_rule,
    indentation_origin,
    parse_mode
) -> ParseResult
~~~

Requirements:

- Keep the original source snapshot immutable.
- Exclude only the domain envelope from the payload view.
- Preserve source bytes and byte spans.
- Use a lexer/parser indentation origin for an inline suite.
- Preserve ordinary indentation tokens inside the suite.
- Do not let enclosing region braces accidentally enable a continuation mode that suppresses indentation.
- Do not apply a generic text dedent or trim to the whole payload; this can change multiline strings and whitespace-sensitive values.
- Reuse parsed nodes/results where possible rather than reparsing the same source for validation or LSP.
- Make expression, suite, and module roots explicit. A file extension alone must not blur their differences.

If existing parser internals cannot expose a suite or expression view safely, implement and qualify that shared capability first. Do not create a second lookalike parser inside each DSL.

This service may retain separately qualified scalar, SIMD, GPU, or other optimized implementations behind the same grammar/result contract. The requirement is reuse of the authoritative service and parity with the reference behavior, not removal of useful optimized parser engines. A DSL must not fork a new Simple grammar to obtain domain checks.

### 6.5 Callback semantics

An ordinary callback remains ordinary code. Passing a lambda to a domain-flavored function does not automatically quote its body.

For symbolic capture, declare an explicit macro or imported API contract saying that a particular callback is captured. The contract identifies accepted Simple nodes, bindings, effects, evaluation stage, and result type.

Validation-only plugins must not execute callbacks to discover their contents. Captured callbacks must not be replayed during compilation or LSP analysis as though arbitrary user code were harmless metadata.

An illustrative callback form is:

~~~simple
val page = build_ui(\ctx:
    ctx.element("button", properties: {"text": "Save"}, children: [])
)
~~~

The Simple parser parses the callback. The imported contract for the resolved `build_ui` API identifies its callback parameter and chooses validation-only or explicit capture semantics. Rules can constrain the resolved builder operations, property types, and permitted effects inside that callback. This example specifies the intended API shape; its exact library spelling is a future executable fixture.

---

## 7. Discovery, imports, aliases, and framing

### 7.1 Resolve before parsing the payload

For Simple host modules and Simple-based source profiles, the initial supported activation order is:

1. Read project configuration using the built-in passive SDN service.
2. Parse the module's ordinary Simple import/configuration prologue.
3. Resolve explicit syntax/domain imports and source associations.
4. Admit required metadata and freeze the session catalog.
5. Parse bodies and dispatch regions using the frozen catalog.

This is a small prologue pass plus body parsing, not two complete parses of every module.

External SQL, shell, template, and other foreign files obtain their profile from explicit project/source associations and the installed index before any payload parse. They do not need a Simple import prologue, and their contents must not be sent to the Simple parser to discover one. Their own imports are parsed and reported by their owning grammar service.

Runtime registration and later macro execution cannot retroactively alter the grammar used for an earlier region. The initial implementation should require syntax-provider imports in the prologue. More flexible local imports need a separately specified deterministic scope rule.

Macro imports remain explicit. Re-exporting ordinary symbols must not accidentally make a grammar or macro active through wildcard behavior.

### 7.2 Catalog implementation

Extend `SessionBlockCatalog` with immutable, indexed records for source profiles, entry rules, alias bindings, extension associations, semantic attachment points, and declared service capabilities.

Intern aliases and resolved attachment IDs. Look up a possible named region at the relevant lexical boundary, not by scanning every registered string for every token.

Do not keep mutable process-global grammar state as the authoritative compilation context. Different projects, files, and concurrent LSP sessions must be isolated.

### 7.3 Framing is part of the language contract

To parse foreign contents, the host first needs to find the closing boundary. A scanner that assumes Simple quotes and comments cannot correctly frame every other language.

Examples requiring qualification include SQL comments and dollar-quoted strings, math apostrophes used as transpose, shell heredocs, regex character classes, and arbitrary Markdown braces.

Use one of these explicit strategies:

| Profile | Framing strategy |
| --- | --- |
| Simple | Shared Simple lexical rules over the source view. |
| SDN | Shared SDN lexical rules. |
| Foreign grammar with a bounded capture description | A validated, declarative framing table interpreted by the selected shared capture service. |
| More complex foreign grammar | One provider framing operation for the region, using that grammar's lexical rules. |

Framing locates the boundary; it does not certify syntax or semantics. The host verifies returned ranges, progress, limits, and nesting, and the owning parser validates the payload.

Avoid ABI callbacks per character. A foreign framing operation receives a bounded source view and returns the end offset plus reusable lexical observations where useful.

### 7.4 Plain braces and arbitrary raw text

The first implementation keeps the requested public form `alias{...}`. Each provider must define how a literal closing brace is distinguished from the region terminator.

For arbitrary text with no useful escaping convention, an optional **future fenced-brace form**, such as `md#{...}#`, can provide exact-delimiter framing. It is not a prerequisite for the first migration and is not claimed to exist today.

If that form is adopted, the exact closing fence terminates the payload; generic brace balancing and host quote interpretation must not run inside it. Additional fence characters must have a specified collision-avoidance rule.

Until a profile has a qualified inline framing rule, its external-file form is supported and its ambiguous inline cases produce a precise diagnostic. Do not claim universal block/file portability for unqualified lexical cases.

### 7.5 Nested domains

A parent profile explicitly declares nested extension hooks and accepted result contracts. A nested alias must be imported and admitted for that parent.

The host records a region tree and composes source mappings. It does not search arbitrary strings/comments for embedded DSLs. Provider-authored host-expression holes are explicit spans with a defined Simple entry rule.

Bound nesting depth, payload size, and expansion work according to the selected profile. Keep these limits configurable and visible in diagnostics.

---

## 8. Tags, formats, callbacks, and SDN rules

### 8.1 What remains ordinary Simple

These are semantic extension opportunities:

- `element("button", properties: ..., children: ...)`.
- `route("/users/:id", handler: ...)`.
- A formatting call receiving a literal format string and typed arguments.
- An ordinary declaration attribute carrying domain parameters.
- A callback restricted to pure domain operations.
- Register, packet, or schema definitions written as function calls.

The Simple parser recognizes the call, string, attribute, or callback. Domain rules validate its meaning.

A syntax such as `<button>Save</button>` is foreign markup if the Simple parser does not already accept it. Calling it a “tag rule” does not change this classification.

### 8.2 Bind rules to resolved identity

Attach rules to qualified, resolved symbol/attribute identities and explicit callback parameters.

Do not dispatch by the spelling `element`, `route`, `format`, or `kernel`. Imported aliases, overloads, shadowing, and local functions must follow ordinary resolution.

An unrelated local function named `route` must not receive web-routing restrictions. An aliased import of the actual routing API must still receive them.

### 8.3 Bounded declarative rule model

The following SDN is a **proposed schema**, not an existing configuration format:

~~~sdn
schema_version: 1
id: "simple.ui.element.rules.v1"
grammar: "simple"

attachment:
    kind: "resolved_call"
    symbol: "std.ui.element"
    phase: "typed"

arguments:
    tag:
        constant: true
        allowed_values: ["button", "label", "column"]
    properties:
        shape: "named_fields"
    children:
        shape: "sequence"

tags:
    button:
        properties:
            text:
                type: "text"
                required: true
            enabled:
                type: "bool"
                required: false
        max_children: 0
    label:
        properties:
            text:
                type: "text"
                required: true
        max_children: 0
    column:
        allowed_child_tags: ["button", "label", "column"]

callbacks:
    cross_field_validation:
        service: "simple.domain.ui"
        operation: "validate_element_batch"
~~~

This demonstrates identity-based attachment, constant requirements, field rules, child constraints, and an optional complex validator. The exact symbol resolution encoding and schema must be finalized against existing common type/identity contracts.

### 8.4 Supported declarative constraints

Start with bounded primitives:

| Rule | Typical use |
| --- | --- |
| Allowed tags and enum values | UI tags, protocol kinds, operation modes. |
| Required/optional fields | Schemas and attribute parameters. |
| Argument count and placement | Calls and declaration annotations. |
| Constant requirement | Route patterns, format strings, register offsets. |
| Type constraints | Event callback type, tensor element type, field width. |
| Numeric ranges and masks | Register widths, alignment, bounded dimensions. |
| Allowed parent/child relationships | Layout and structured declarations. |
| Allowed effects and resolved operations | Pure captured callbacks, device-code restrictions. |
| Named callback reference | Cross-field, graph, or shape relationships beyond simple rules. |

Compile common rules into compact tables or generated checks when packaging the provider. Do not introduce a general expression interpreter, arbitrary recursion, or a full regular-expression engine into the always-loaded core just to interpret metadata.

Complex text patterns can use an admitted validator or a bounded generated matcher. Their parser and cost stay with the domain.

### 8.5 Callback contract

A semantic callback receives a batch of relevant resolved/typed nodes, their source spans, approved symbol/type facts, schema identity, and validation policy.

It returns structured diagnostics, dependency/effect facts, and optionally a versioned transformation or typed domain result.

Callbacks must declare phase, purity/determinism expectations, dependencies, cancellation behavior, and resource limits. Ordinary validation does not mutate compiler trees or write source files. Code actions return proposed edits separately.

SDN stores the callback's identity. Parsing the SDN file does not execute it.

### 8.6 Static and runtime guarantees

When a constrained value is statically known, perform the specified compile-time checks. This applies to tags, format strings, property dictionaries, child graphs, widths, offsets, and other constrained inputs.

When it is computed at runtime, choose an explicit profile policy:

- Require a constant and reject the dynamic form.
- Admit the dynamic form with a corresponding runtime validator.
- Admit a weaker typed API guarantee and clearly avoid claiming static format validation.

Never mark an unknown value as validated because the checker could not inspect it.

A known `"button"` tag alone does not validate a runtime-computed properties dictionary. Apply the chosen policy to every input needed by the check and record which guarantees were established.

### 8.7 SDN's own boundary

Keep the SDN parser independent and passive. Share source/span infrastructure with Simple, not arbitrary evaluation semantics. [R08]

For provider manifests, use a strict schema:

- Reject duplicate keys for admission-critical fields even if a generic data API permits last-wins behavior.
- Reject unknown required schema versions and incompatible fields.
- Bound file size, depth, and entry counts.
- Avoid evaluating strings as code.
- Bind schema and callback identities into the effective configuration digest.

A Simple builder that produces the same data is useful, but it is executable Simple and must not silently become the manifest bootstrap reader.

---

## 9. Compilation and validation stages

### 9.1 Stage ordering

| Stage | Owner | Result |
| --- | --- | --- |
| 1. Source and import resolution | Shared session/driver | Frozen profile and alias catalog. |
| 2. Framing and parsing | Simple, SDN, or selected grammar service | Parsed source with exact source mapping. |
| 3. Preliminary declaration/signature discovery | Core plus selected domain | Names, provisional interfaces, and dependencies needed for staged expansion/resolution. |
| 4. Explicit macro expansion | Existing macro infrastructure and admitted macro provider | Hygienic normal syntax or declared domain form. |
| 5. Final declarations and core analysis | Core frontend with admitted domain summaries | Final generated/exported interfaces and resolved, typed, effect- and ownership-checked Simple constructs. |
| 6. Domain validation | Rules and selected domain provider | Domain-correct typed result or diagnostics. |
| 7. Capture/transform | Selected domain provider | Verified normal IR or versioned domain IR. |
| 8. Pair admission | Driver and common admission | Compatible selected output provider and receipt. |
| 9. Lower/optimize/emit | Backend or artifact provider | Output plus diagnostics and provenance. |
| 10. Output validation | Common container checks plus provider-specific checks | Accepted artifact or explicit failure. |

Some domain operations need a syntax-phase or resolved-phase check before full typing. Each hook declares that phase; the table does not force every check to wait until stage 6.

### 9.2 Signatures and cycles

A foreign module may export signatures before its bodies can be fully checked. Use a bounded signature-summary operation and the existing module dependency/SCC machinery.

Generated signatures must carry visibility, boundary types, effects, and origin spans. The host validates them before using them to check surrounding code.

Macro expansion can generate declarations. Preliminary collection therefore does not freeze final module signatures. Use the existing staged expansion/resolution and SCC contracts to collect generated declarations and complete interfaces before dependent full analysis. A macro may emit generic region nodes referring to already admitted profiles; it may not retroactively introduce new source grammar into the frozen catalog.

Reject unsupported cycles between generated signatures and unresolved host types. Do not repeatedly load providers or execute callbacks until an unspecified fixed point happens to emerge.

### 9.3 Host-language correctness remains authoritative

Generated Simple AST must pass normal resolution, typing, ownership, and effect checks. Generated HIR/MIR must meet the same structural and safety contracts expected at that stage.

Foreign internals are checked by their domain provider. Host expressions passed into them remain host-checked. A plugin's claim that its payload is valid does not authorize unsafe host operations, hidden dependencies, or fabricated boundary types.

The host does not prove arbitrary native plugin implementation correctness. Artifact admission establishes identity and interface compatibility; domain semantics still require provider qualification.

### 9.4 Domain capture timing

Capture resolved and typed domain constructs before generic lowering destroys useful structure. Maintain an explicit mapping to ordinary host values, dependencies, and effects.

For a validation-only plugin, continue the ordinary Simple pipeline after checks. For a transformation plugin, validate the transformed output at its destination stage.

Separate domain meaning from optimization choices. An optimizer may not silently change units, overflow, effect ordering, query parameter meaning, or formal-model semantics.

### 9.5 Required checks and diagnostic checks

| Check class | Normal build | Diagnostic/explicit analysis |
| --- | --- | --- |
| Simple parsing, types, ownership, required effects | Required | Required |
| Necessary domain correctness | Required when domain is used | Required plus optional detail |
| ABI, actual provider compatibility, required operations | Required | Required |
| Target instruction/representation legality | Required | Extended analysis allowed |
| Required IR and output validity | Required | Extended checking allowed |
| Heuristic performance findings | Only approved low-cost defaults | Configurable |
| Deep solver/model exploration | When a declared build requirement demands it | Otherwise explicit task/profile |
| Completeness qualification and cross-provider differential tests | Development/CI | Development/CI |

Cost does not determine necessity. If a requested artifact requires an expensive correctness check, it must complete, reuse valid evidence, or report that the requirement is unmet.

---

## 10. Frontend and domain service contracts

### 10.1 Reuse existing ownership; add versioned operations

Adapt the existing block contract and session catalog into a provider service surface. Keep a lightweight internal typed interface for statically composed services and a versioned external interface for dynamic providers.

The following names are conceptual, not declarations of an implemented ABI:

| Operation | Responsibility | Availability |
| --- | --- | --- |
| `describe` | Actual identity, interface versions, operations, grammar and IR contracts | Required for a provider. |
| `open_session / close_session` | Configuration, immutable catalog generation, lifetime | Required when session state is used. |
| `frame_regions` | Locate foreign payload boundaries | Foreign profiles needing custom framing. |
| `parse_sources` | Parse foreign source views by entry rule | Foreign grammar only. |
| `collect_signatures` | Export interface and dependency summaries | Declaration/module providers. |
| `validate_nodes` | Validate selected resolved/typed Simple nodes or domain nodes | Semantic providers. |
| `capture_or_lower` | Produce normal IR or versioned domain IR | Transforming providers. |
| `query_language_features` | Completion, hover, definitions, outline, semantic classifications | Optional tooling service. |
| `format_source / propose_edits` | Canonical formatting or explicit refactoring edits | Optional tooling service. |
| `release_result` | Release provider-owned output | Required for owned external results. |

For `grammar_kind = simple`, parsing is a core service. The provider does not implement `parse_simple_again`.

### 10.2 Shared request and result data

Requests identify:

- Source snapshot and byte-range handles.
- Grammar/profile/entry-rule identity.
- Immutable catalog and import graph generation.
- Compilation mode or interactive recovery mode.
- Approved host symbol/type/effect facts.
- Target information only when that operation depends on it.
- Cancellation/deadline and resource policy.
- Exact schema and provider identities.

Results identify:

- Complete, partial, unavailable, cancelled, unsupported, or failed status.
- Typed result/IR format and version.
- Structured diagnostics with stable rule IDs and source spans.
- Exported signatures, references, dependencies, and effect summaries.
- Source mapping and result provenance.
- Any required follow-up checks that have not run.

An empty diagnostic list is not proof of successful checking when status is partial, unavailable, or cancelled.

### 10.3 ABI and lifetime rules

Reuse existing loader, buffer ownership, error, receipt, and lease machinery in a shared layer with correct dependency direction. The frontend must not import backend implementations merely to reach the loader.

For an external interface:

- Include ABI major/minor, structure sizes, and required-operation negotiation.
- Use typed/versioned records or bounded serialized buffers.
- Do not expose mutable compiler object layouts as a stable public ABI.
- Use batch snapshots or immutable handles instead of one cross-library call per AST node.
- Specify borrowing, result ownership, release, cancellation, and unload ordering.
- Pin a provider while calls, jobs, or owned results remain alive.
- Declare reentrancy and thread-safety; serialize or allocate separate sessions when needed.
- Contain recoverable provider failures without treating missing checks as success.

A future export such as `simple_frontend_plugin_v1` is an interface added to the existing loading infrastructure. Its exact layout must be designed and tested before release. It does not change the meaning or memory layout of `simple_backend_plugin_v1`.

### 10.4 Trust and execution

Native library loading can run native code, including initialization. Hashing and descriptor checks do not sandbox it.

Use the same explicit package trust policy as other compiler extensions. A subprocess worker can isolate a provider when needed; it is a deployment choice sharing the same logical contracts, not a second semantic implementation.

In-process cancellation is cooperative. A native crash or an uncooperative callback cannot be guaranteed to leave the containing compiler/LSP process responsive. Providers for which crash containment or enforceable cancellation is a requirement must run in a worker process, with explicit restart, resource, and pending-result handling. Trusted cooperative providers may remain in-process for lower overhead.

This matters especially for LSP: opening or highlighting a document must not execute its application callbacks, shell commands, SQL statements, or build tasks.

---

## 11. Frontend and backend pairing

### 11.1 Pair by output requirements

| Frontend/domain output | Appropriate consumer |
| --- | --- |
| Ordinary verified Simple HIR/MIR | Existing selected code-generation backend. |
| Typed query or schema value | Runtime library, query emitter, or database adapter. |
| Passive configuration/document value | Consumer library or artifact tool. |
| Tile/tensor IR | Compatible CPU/GPU lowering provider or qualified lowering to normal IR. |
| Hardware IR | Compatible simulation, HDL, or formal provider. |
| Formal transition/proof IR | Compatible model checker or proof provider. |

A SQL emitter is not necessarily a CPU code-generation backend. A model checker is not an object emitter. Keep operation roles explicit.

### 11.2 Pairing algorithm

1. The domain produces its required output contract: IR identity/version/digest, semantic requirements, operations, effects, and capability needs.
2. Build configuration supplies the intended target and allowed output providers.
3. The installed index supplies candidate metadata without loading every candidate.
4. The loader loads only selected candidates and obtains their actual descriptors.
5. Common admission validates artifact identity, ABI, actual descriptor, compatible target/IR contracts, and operations. Admission remains provisional for requirements that need environment evidence.
6. The provisionally admitted provider performs any necessary environment/toolchain capability probe under the selected execution policy.
7. Final admission compares the request with actual descriptor capabilities and probe evidence. Only after all required conditions succeed does the driver produce a pair receipt binding frontend/domain identity, backend identity, configuration, IR schema, and effective target capabilities.
8. Unsupported or ambiguous combinations fail before emission.

Sources can express a required semantic capability or explicitly import a frontend dialect such as a PostgreSQL query profile. That explicit syntax choice must not silently choose a database connection, concrete output-provider implementation, CUDA/LLVM target, or proof engine behind the build configuration.

Vendor-specific source imports remain explicit and can narrow compatibility. The build either satisfies those requirements or reports a mismatch; it must not silently change target.

### 11.3 Preserve backend V1

The existing native header contains compilation/session operations; it does not contain a general foreign parser or arbitrary domain-IR operation, and its inspected vtable has no execute slot. [R14]

Therefore:

- Lower to the existing ordinary MIR contract when that preserves semantics.
- For retained domain IR, define a negotiated versioned extension with its own format and digest.
- Do not put arbitrary domain bytes into a buffer labeled as existing portable MIR.
- Do not reinterpret existing role or capability bits without a versioned contract.
- Require old backend V1 providers to continue working for their existing requests.

### 11.4 Complete actual admission

The V1 dynamic loader's local synthetic descriptor is explicitly not authoritative provider attestation. The runtime bridge currently checks a narrower set of properties than the common admission model, including an explicit target-list gap. [R15] [R16] [R21]

Before promoting new frontend/backend pairs:

- Define a canonical actual-descriptor transport.
- Compare actual provider identity and supported target data with the request.
- Bind descriptors to the exact loaded artifact.
- Preserve unknown attestation as unknown.
- Reject missing required capabilities and operations.
- Use the same admission semantics for static and dynamic composition.
- Keep loader identity receipts distinct from successful semantic admission.

### 11.5 Keep domain work together

A provider family should own its coherent domain pipeline: validation, capture, domain optimization, lowering, diagnostics, and tooling.

One package can expose several roles. Most small providers can use one library. A large provider may ship a lightweight analysis library plus a heavy backend library so LSP does not load toolchain dependencies.

Do not split each validator, optimizer, formatter, and checker into a separate dynamic library. Logical modularity does not require binary fragmentation.

---

## 12. Shared compiler and LSP language services

### 12.1 One semantic implementation

The compiler and LSP must call the same authoritative services for:

- Simple and SDN parsing.
- Foreign grammar parsing and framing.
- Name and type resolution.
- Domain rules and callback validation.
- Symbol/reference identity.
- Source maps and diagnostics.
- Dependency tracking and compatible cache entries.

LSP's purpose is to expose those results interactively, not maintain a parallel permissive language implementation.

Keep JSON-RPC/LSP wire types in the LSP adapter. The shared service uses compiler-owned source, symbol, diagnostic, and query contracts; it must not depend on an editor protocol or turn the entire compiler AST into a public wire schema.

The current `BlockDefinition` tooling hooks and existing architecture's shared-diagnostic direction are useful foundations. They must be connected to shared results instead of independently reparsing each request. [R02] [R20]

### 12.2 Shared code does not require a mandatory daemon

Default deployment:

- The CLI links or loads the shared language service code in its process.
- The LSP maintains a long-lived instance of the same services.
- Each owns its process-local snapshots, sessions, and memory.
- Compatible immutable results may be reused through a content-addressed cache.

An optional compiler service/daemon can share live state later if measured benefit justifies it. Correctness and basic compilation must not depend on starting an editor or a background server.

Rust-analyzer's documented separation of syntax/semantic services, immutable analysis snapshots, and the LSP adapter is a useful service-boundary precedent. This proposal does not assume that rust-analyzer shares rustc's parser; the compiler/LSP parser sharing requirement is Simple's own design decision. [X08]

### 12.3 Service modes and result completeness

| Mode | Work | Guarantee |
| --- | --- | --- |
| Outline | Framing, cheap structure, available declarations | Navigation hints only; no full semantic claim. |
| Interactive parse | Recovery parsing of incomplete source | Explicit incomplete/error nodes and precise spans. |
| Interactive analysis | Selected local type/domain checks | Diagnostics for completed checks, with pending dependencies visible. |
| Full compile analysis | Required checks for the requested artifact and target | Successful result only after all required checks complete. |
| Explicit deep analysis | Expensive validators, proof/model jobs, target probes | Separately reported job scope and outcome. |

Recovery uses the same grammar rules with explicit recovery machinery. It must not accept a different finished language. For complete source under the same configuration, full LSP analysis and CLI analysis must agree on authoritative diagnostics.

An outline parser or heuristic highlighter is allowed to be approximate, but must not become the source of truth for compilation, refactoring safety, or a “validated” status.

### 12.4 Immutable editor snapshots

Each operation uses an immutable context containing:

- Document URI/source identity and document version.
- Source content digest and byte-line index.
- Catalog/import/schema/provider generation.
- Effective project configuration and relevant target.
- Dependency snapshot identities.
- Requested analysis mode and cancellation token.

Apply changes to produce a new snapshot. Existing work can finish against the old one without mutating it.

The source store combines disk state with unsaved editor overlays. An open document's current overlay is authoritative for LSP analysis, including imported external SQL/SDN/domain files. Changes to those overlays invalidate referencing host results. A normal CLI build reads its own disk snapshot unless an explicit shared-service invocation passes an overlay snapshot; the editor must not make unsaved content silently alter unrelated command-line builds.

For background diagnostics, publish only results appropriate to the current document/configuration generation. Clear or supersede obsolete diagnostics explicitly.

For protocol requests, respect the protocol's request/result rules. Do not blindly cancel every request on a later edit; some results are meaningful for their requested snapshot. Honor client cancellation and respond according to the protocol. Use the applicable content-modified/stale-result behavior when project or provider changes invalidate the requested work. [X03]

### 12.5 Incremental invalidation

Track changes at the smallest sound boundary:

| Change | Minimum invalidation |
| --- | --- |
| Edit inside a region without changing its framing | Region parse/analysis and all results whose declared inputs change, including captured/inlined bodies, constants, effects, exports, and generated artifacts. |
| Edit to opener, closer, quoting, or nesting | Recompute enclosing framing until a validated boundary is reached; widen to the containing source if necessary. |
| Change to an imported alias or profile | Affected catalog bindings, parsing, and semantic dependents. |
| Change to a schema/tag rule | Attached domain checks and dependent generated results. |
| Change to a host type/effect used by a callback | Affected domain analysis and lowerings. |
| Backend selection change | Pairing, target-sensitive validation, and emitted artifacts; retain target-independent parsing. |
| Provider update | New generation; invalidate results by relevant parser/semantic/build identities. |

Do not assume the old region boundary remains valid after an edit to a string, comment, or delimiter. This is a common source of stale embedded-language diagnostics.

Use source identity and syntax lineage to retain region identities where sound. A raw byte offset is a location in one snapshot, not a stable cross-edit region identity.

### 12.6 Routing embedded features

Use the shared region tree and source map to route each editor operation to the innermost owning language service.

| LSP feature | Shared information | Provider responsibility |
| --- | --- | --- |
| Highlighting/semantic tokens | Source view, parse classifications, resolved symbols | Domain tokens and meanings without host string guessing. |
| Completion | Position, expected type, local scope, schema/profile | Valid tags, properties, domain operations, query fields. |
| Hover/signature help | Resolved symbol/type, domain summaries | Domain meaning, units, shape, parameters, constraints. |
| Definition/references | Stable symbol IDs and cross-boundary reference edges | Explicit links into host code and external DSL modules. |
| Rename | Symbol identity and complete reference set | Supported semantic edits; no text-only cross-language replacement. |
| Formatting | Grammar entry, original source mapping, version | Payload edits that preserve envelope and surrounding indentation. |
| Code actions | Structured diagnostics and validated edits | Mechanical fixes with scope and preconditions. |
| Extract/inline DSL | Entry, captures, dependencies, semantic equivalence | The refactoring specified in section 5.5. |

A Simple-compatible DSL keeps all normal Simple features. The domain provider adds tag/property completions and domain explanations on top.

The host formatter leaves foreign payload bytes unchanged unless formatting is delegated to their grammar owner. Missing or unsupported payload-formatting services must not cause the host formatter to reinterpret foreign contents as Simple.

### 12.7 Source positions and virtual documents

Use byte offsets internally and one canonical line/encoding index. Convert at the LSP boundary to the negotiated position encoding; support UTF-16 as required by the LSP contract and use the negotiated/default encoding correctly. Never equate byte offsets with editor character positions. [X06]

Embedded source views retain origin mappings through nested regions, macro expansions, and generated code. An external `.sql` file retains its own URI and source identity.

Virtual documents may be used for provider tooling, but diagnostics and edits must map back to real sources. Define behavior for noncontiguous mappings; do not manufacture an edit when there is no unique source location.

Formatting, rename, and code-action edits carry document-version preconditions where available and contain non-overlapping edits. Resolve action/completion tokens against their original snapshot or reject stale results; never apply old offsets directly to new content. [X07]

Test Unicode, CRLF, multiline strings, tabs, nested regions, and offsets at delimiter boundaries.

### 12.8 Scheduling and backend cooperation

- Opening a document loads only required lightweight analysis services.
- Metadata-based completion does not trigger code generation.
- Missing analysis providers produce an unavailable diagnostic and an opaque outline when safe.
- Missing providers cause compilation requiring them to fail.
- Toolchain-dependent checks show “pending/unavailable” until an explicitly requested or configured analysis job obtains actual capabilities.
- GPU probes, compiler tool execution, deep solver runs, and application execution do not run on each keystroke.
- Use cancellable queues and debounce background work without delaying cheap local feedback.
- Keep heavy backend sessions outside the interactive critical path.
- If a backend has a lightweight target-rule service, expose it separately from emission while sharing the same rule implementation and identity.

Host completion must remain responsive when one optional provider is unavailable or a cooperative heavy analysis job is cancelled. The stronger guarantee that a native crash or uncooperative call cannot block unrelated features requires the worker isolation specified in section 10.4. A provider crash is not an empty successful diagnostic set.

### 12.9 Cooperation with existing external language servers

A domain may integrate an existing SQL, Lean, or other language service through an adapter if needed. Source mapping, versioning, configuration, and semantic ownership remain explicit.

Do not run both an independent embedded parser and an external server as competing authorities. Identify which result is authoritative, and qualify any differences. Standard Simple-compatible domains should use the shared Simple services directly.

LSP itself standardizes editor/server communication; sharing the compiler implementation is an architectural choice made here. [X04]

---

## 13. Performance and the ordinary Simple path

### 13.1 Structural requirements

These are acceptance targets, not measured claims about the current implementation:

| Property | Required target |
| --- | --- |
| Optional domain provider loads for domain-free compilation | Zero. |
| Optional domain callbacks when no domain is active | Zero. |
| Per-domain side-table allocation when no domain is active | Zero. |
| Provider-directory enumeration on each compilation | Zero; use validated index/configuration. |
| Additional full Simple parse just for domain checks | Zero. |
| Per-character or per-instruction cross-library calls | Zero. |
| Per-node foreign callbacks for ordinary AST traversal | Zero; batch selected nodes/snapshots. |
| Backend code generation during ordinary editor completion | Zero. |
| Global mutable registration leakage across sessions | Zero. |
| Target-specific implementation dependencies in the slim frontend | Absent except explicitly selected static baseline composition. |

There remains a small generic extension boundary and configuration cost. “Zero optional loads” does not mean mathematically zero instruction or memory overhead.

### 13.2 Dispatch strategy

Use a single cheap “has active domains” condition where it can eliminate optional work.

During normal name resolution, collect only symbols/attributes/callback parameters associated with active domain rules. Providers receive batches of those nodes. Do not perform a separate whole-program scan for each provider.

Where an immutable typed subtree needs traversal, make it available in bulk or through a provider-local representation. Do not replace parser work with thousands of tiny ABI calls.

### 13.3 Parsing and framing costs

Simple-compatible region contents use the ordinary parser once. A foreign grammar may need both framing and parsing; reuse lexical observations where useful, but do not obscure correctness merely to claim a single pass.

Use bounded linear scans for framing and prevent unbounded backtracking in core-owned metadata matchers.

Defer full foreign parsing for an outline-only editor request when the profile supports safe opaque handling. Full compilation still performs required parsing and validation.

### 13.4 Sessions and data

Reuse admitted provider sessions across module/region batches when configuration and concurrency contracts permit it. Existing backend batching is a useful foundation. [R14] [R22]

Prefer immutable source views and interned identities over copying entire payloads for each stage. Use clear buffer ownership first; qualify zero-copy sharing only where ABI, allocator, process, and lifetime rules permit it.

Keep generated metadata compact. Large formatter tables, schemas, tool databases, and target models belong to selected packages or lazily mapped data.

### 13.5 Measurements

Record a pinned build baseline before refactoring and repeat with identical toolchain, flags, host, and composition.

| Workload | Measure |
| --- | --- |
| Empty ordinary Simple input | Startup, frontend time, RSS, loaded modules, metadata IO. |
| Hello world and representative ordinary modules | Cold/warm compile time, allocations, parser work, binary closure. |
| Simple semantic DSL, such as UI tags | Incremental check cost and rule dispatch count. |
| Small and large inline/external SQL | Framing, parsing, session load cost, parity. |
| Mixed source project | Incremental invalidation breadth and cache reuse. |
| LSP typing/completion/rename | Median and tail latency, cancellation responsiveness, retained memory. |
| Paired domain/backend build | Serialization, provider calls, probe time, lowering, emission. |

Publish sample counts, variance, cache state, configuration, and provider load traces. Establish numeric regression budgets from that baseline before promoting the new default. Do not claim a percentage improvement from source rearrangement alone.

---

## 14. Incremental results and cache correctness

### 14.1 Separate cache layers

| Cache | Key material |
| --- | --- |
| Discovery/index | Installation epoch, project/lock configuration, manifest schema and digests. |
| Parse | Source bytes, grammar/profile identity, grammar implementation identity, entry rule, lexical/indentation rules, relevant catalog bindings. |
| Host semantics | Parsed result, imported interfaces, core semantic version, type/effect/ownership inputs. |
| Domain analysis | Typed input, provider implementation, rule/schema identity, declared dependencies, relevant options. |
| Pair admission | Actual artifact identities, ABI/IR contracts, request, target and capability evidence. |
| Emission | Domain/normal IR, admitted backend, effective target/toolchain/options, output contract. |
| Editor feature result | Semantic snapshot, position/selection, requested feature, provider/catalog generation. |

A domain version and payload hash alone are insufficient. The current region-key helper is a starting point, not a complete dependency key for these results. [R03]

### 14.2 Share only compatible work

Keep target-independent parse results reusable when switching target backends. Include target/effective capabilities in checks that depend on them.

Distinguish analysis products from proof of check completion. A cached parse tree does not establish that required domain checks ran. A cached diagnostic run with a weaker policy cannot satisfy a stronger build requirement.

Unknown external dependencies, undeclared environment reads, or nondeterministic callbacks make the affected result non-reusable until their dependency contract is defined.

### 14.3 Capability probes and fresh admission

Persistent capability probes can avoid repeated tool startup, but their keys must cover tool versions/paths, relevant environment, device/driver state, host identity, and installation changes.

Reusing analysis or artifacts does not remove the need for required actual-provider admission when execution/loading occurs. A cached path string is not proof that the same provider bytes are still installed.

### 14.4 LSP generation changes

Hold old provider instances and results until in-flight jobs release them. New documents or changed configuration use a new generation.

Do not replace a function table underneath a running callback. Provider hot reload is generation replacement, not mutation of live semantic state.

---

## 15. Manifests, packaging, and bootstrap

### 15.1 One package, explicit roles

A domain package may contain:

- Public Simple API and types.
- Passive SDN descriptors and rules.
- A foreign parser when needed.
- Semantic checks and capture/lowering.
- Shared editor services.
- Optional backend/artifact providers.
- Fixtures and compatibility declarations.

These are package roles. They do not each require a separate dynamic library.

### 15.2 Proposed source-profile manifest

The following SDN illustrates the intended information model:

~~~sdn
schema_version: 1
id: "simple.domain.sql"
version: "1.0.0"

grammar:
    kind: "provider"
    id: "sql.postgres"
    version: "1"

entries:
    query:
        result_contract: "simple.sql.Query.v1"
    module:
        result_contract: "simple.sql.QueryModule.v1"

source_forms:
    block:
        exported_alias: "sql"
        default_entry: "query"
        capture_contract: "sql.postgres.capture.v1"
    file:
        extensions: [".sql"]
        default_entry: "query"

analysis:
    interface: "simple.frontend.v1"
    provider: "sql_analysis"
    supports_incomplete_input: true
    required_checks: ["query_syntax", "parameter_contract"]
    schema_checks: "from_explicit_profile_requirements"

outputs:
    query_value:
        contract: "simple.sql.Query.v1"
        backend_required: false

tooling:
    services: ["outline", "completion", "hover", "format", "extract_inline"]

deployment:
    loading: "lazy"
    analysis_artifact: "sql_analysis"
    backend_artifacts: []
~~~

This is a grammar/profile description. Project configuration separately chooses its SQL dialect association, schema inputs, and runtime connection. A file suffix does not supply a database connection or authorize query execution.

A Simple-compatible profile changes `grammar.kind` to `simple` and declares semantic attachment rules. It does not provide a replacement Simple parser.

Artifact metadata also identifies host triples, content/build identities, entry interfaces, and dependencies. Loadable compatibility includes process ABI, pointer width, calling convention, and relevant runtime/CRT compatibility, not only a matching host-triple string. In particular, Windows runtime/toolchain boundaries must follow the qualified ABI and ownership contract. The provider's loadable host architecture and generated target architecture are separate fields.

### 15.3 Logical deployment layout

Exact repository/install names should follow existing conventions; the proposed responsibilities are:

| Location | Contents |
| --- | --- |
| `bin/simple` | Slim driver/core composition. |
| `lib/simple/core/` | Shared Simple/SDN language and common runtime contracts. |
| `lib/simple/domains/<package>/provider.lib.sdn` | Domain/source/tooling description. |
| `lib/simple/domains/<package>/<host-triple>/` | Optional host-native analysis artifacts. |
| `lib/simple/backends/<package>/<host-triple>/` | Optional heavy backend artifacts. |
| `share/simple/provider-index.sdn` | Generated discovery and alias/source association metadata. |
| Project configuration and lock data | Explicit provider versions, profiles, source associations, target choices. |

Use the platform's normal module format. Do not hardcode `.so` as a cross-platform contract.

If the existing package manifest/index can express these fields, extend it instead of introducing a parallel manifest hierarchy.

### 15.4 Discovery and attestation

Build/install tooling validates manifests and produces the index. Compilation reads only relevant records.

The index supports discovery; it is not authoritative capability proof. After loading, compare actual operations and compatible versions with the selected record and request.

Avoid a bootstrap cycle: reading project/provider metadata uses built-in passive SDN and cannot require the provider being discovered.

### 15.5 Phase 3, Phase 4, and bare metal

| Component | Phase 3 host baseline | Phase 4 deployment |
| --- | --- | --- |
| Simple parser and core correctness | Static/always available | Always available |
| Minimal passive SDN service | Always available | Always available |
| Generic source/catalog/provider contracts | Available | Available |
| Host baseline code generator | Static as required for bootstrap | Static or dynamic by composition |
| Optional DSL analysis | Only required selected providers | Lazy dynamic packages |
| Cross-CPU/GPU/HDL/proof backends | Excluded by default | Selected dynamic packages |
| LSP language services | Same contracts; tool composition | Shared analysis services |
| Expensive analysis | Separate explicit jobs | Separate explicit jobs |

For a compiler host without dynamic loading, generate static provider tables from the same manifests and use the same admission and service contracts. Adding a provider may relink that distribution, but must not require a domain-specific parser edit.

A compiler running on a normal host can still emit bare-metal code using dynamic host plugins; lack of dynamic loading on the output target is a separate concern.

---

## 16. DSL migration inventory

This is a target classification and work inventory. Only the source findings cited in section 2 are asserted as observed. A complete migration requires enumerating all current usages, parser lanes, fixtures, and generated artifacts.

### 16.1 The eight default registered blocks

| Existing name | Target treatment | Important compatibility rule |
| --- | --- | --- |
| `m` | Foreign math provider for power/transpose/implicit multiplication and other math syntax | Do not reinterpret existing operators as ordinary Simple without an explicit conversion. |
| `loss` | Retain math-grammar profile for existing syntax; offer a Simple semantic/capture API for ordinary Simple expressions | Automatic differentiation scope is semantics; mathematical notation is grammar. |
| `nograd` | Same split: semantic scope over Simple where possible, existing math profile where needed | Gradient policy and syntax selection remain separate. |
| `sh` | Shell grammar provider with block/file entry parity | Shell commands are not ordinary Simple calls. |
| `sql` | SQL grammar provider plus external `.sql` source profile | A separate Simple query-builder API can share query semantics/IR. |
| `re` | Regex grammar provider for native regex notation | Ordinary string/regex library APIs remain available without special host syntax. |
| `json` | JSON parser/data provider | JSON is not automatically interchangeable with SDN or a Simple dictionary literal. |
| `md` | Markdown/text provider with qualified framing | Arbitrary text needs an explicit boundary convention; rich processing is optional. |

The registry establishes registration, not the completeness of each implementation. Do not infer production behavior solely from a handler name. [R01] [R04]

### 16.2 Domains that can use Simple syntax

| Domain family | Preferred surface | Optional plugin work | Backend need |
| --- | --- | --- | --- |
| SSpec/BDD tests | Existing Simple calls/callbacks/macros | Test discovery, static metadata, specialized diagnostics | Usually none beyond host execution. |
| Build tasks/workflows | Typed functions and dependency builders | Cycle detection, declared effects, graph export | Usually host runtime/tool orchestration. |
| UI/layout/HTML construction | Simple calls and callbacks | Tag/property/child checks, UI IR, editor completion | UI emitter/runtime when needed. |
| SQL schema/query construction | Typed fluent/builders or explicit captured callbacks | Schema checks, symbolic query IR, SQL emission | Query adapter, not necessarily CPU backend. |
| REST routes/API schemas | Calls, types, attributes | Path/handler compatibility and generated interfaces | Optional artifact generator. |
| Packet/protocol definitions | Types and builder APIs | Width, layout, endianness, compatibility checks | Optional generated serializers. |
| Registers/MMIO | Types, constants, attributes, calls | Alignment, masks, overlap, access semantics | Optional target binding generation. |
| State machines | Typed state/action definitions | Reachability/transition rules, graph IR | Optional code, simulation, formal output. |
| Neural networks/autodiff | Normal operations and explicit capture | Shape/effect checks, differentiation, domain IR | Selected CPU/GPU lowering when needed. |
| Simple Tile / STILE | Normal Simple structured code within a declared domain subset | Tile legality, memory/effect rules, typed IR | Compatible selected CPU/GPU provider. |
| SIMD APIs | Types and intrinsics | Vector width/operation checks | Selected target backend. |
| RTL construction | Typed construction API | Widths, clock/reset, driver and cycle checks | HDL/simulation/formal provider. |
| Formal model construction | Simple data/builders or explicitly captured pure code | Model semantics, transition IR, obligations | Optional selected checker/prover. |
| Instruction/parser descriptions | Simple builders or SDN data | Definition validation and generated artifacts | Development tooling. |
| Configuration and schemas | Passive SDN when data is sufficient | Bounded schema rules; callbacks only when needed | Usually none. |

A repository SQL schema builder provides a concrete example of a typed library route. Legacy DSL/BDD libraries provide additional precedents, but their location in the Rust-era standard-library tree does not prove every current parser/runtime lane supports all shorthand syntax. [R23] [R24]

### 16.3 Domains that retain foreign grammars

Native SQL, regex notation, actual shell syntax, Markdown, JSON, HTML/template markup, CSS, DOT/Mermaid-like graph languages, native Lean/TLA+ syntax, and mathematical notation retain their own grammars when their native notation is desired.

They may share a domain IR or validator with an ordinary Simple builder. Sharing meaning does not require pretending that their syntax is identical.

Current `.sui` templates should retain their markup provider while Simple UI builders migrate independently. Existing instruction-definition DSL files remain on their parser until a qualified conversion to SDN or Simple builders is complete. [R12] [R25]

### 16.4 SDN and SHS decisions

**SDN:** retain the independent passive parser. Use it for manifests, schemas, tag rules, source associations, and other data. Share support infrastructure with Simple.

**SHS:** preserve existing shell source semantics. Route compatible `.shs` sources through the shell provider. Resolve the inconsistent `.ssh`/`.shs` extension configuration through documented compatibility entries and source inventory.

**Simple task DSL:** use normal Simple process/task APIs and typed callbacks. Do not reinterpret existing shell scripts as Simple merely to remove a parser from the core. The shell parser can move to an optional provider instead. [R07] [R10] [R11]

### 16.5 Migration rule for each DSL

For each candidate, record:

1. Actual syntax and owning parser.
2. Supported entry rules and result semantics.
3. Existing source files and public compatibility commitments.
4. Whether it needs a library, semantic rules, explicit capture, or foreign grammar.
5. Shared IR/checker opportunities.
6. LSP feature ownership and source mapping.
7. Required backend/artifact roles.
8. Qualification fixtures and performance baseline.

Do not change parsing and semantics in one unmeasured bulk rewrite.

---

## 17. Implementation plan

Milestones below describe work to perform. Their tests are planned acceptance gates, not completed evidence.

### Initial repository refactoring map

| Existing owner | Planned change |
| --- | --- |
| `15.blocks/blocks/registry.spl` and `session_catalog.spl` | Separate metadata/session contracts from concrete default composition; index imported profiles and semantic attachments. |
| `15.blocks/blocks/definition.spl` | Adapt parse/validation/tooling hooks to shared source snapshots, explicit stages, result status, and batching. |
| `10.frontend/block_types.spl` | Keep generic source/region types; move math-specific syntax and behavior to the math provider. |
| `10.frontend/treesitter/outline_lexer.spl` | Replace hardcoded domain names with the same catalog used by the compiler; preserve lightweight outline mode. |
| `99.loader/module_resolver/types.spl` | Replace hardcoded extension policy with validated source associations and legacy compatibility entries. |
| `80.driver/parse_dialect_adapters_v1.spl` and shared parse services | Reuse Simple/SDN result contracts and qualify mapped entry views without duplicating grammar implementations. |
| `00.common/backend_plugin` and common plugin/identity infrastructure | Extend shared admission/receipt machinery for new roles with correct layer direction. |
| `70.backend/backend_plugin` and native runtime bridge | Close actual-descriptor admission gaps; retain sessions and V1 compatibility. |
| `80.driver/driver_backend_plugin_selection.spl` | Generate backend classification and aliases from validated metadata; keep target choice in driver configuration. |
| Backend/domain composition and build groups | Reconcile entry points, generate static compositions, and keep optional implementations outside slim-core closure. |
| Existing LSP integration owners, enumerated in M0 | Route through the shared service facade; remove duplicate domain parsing/checking and preserve protocol adaptation. |

Paths in this table are relative to their existing compiler/repository owners. New contract files should extend the current layering; directory names alone are not a reason to create a new framework.

### M0 — Establish the baseline and close packaging uncertainties

**Priority:** P0  
**Owners:** driver/build, backend loader, frontend composition.

Deliverables:

- Pin compiler/build inputs and record Phase 3/4 composition.
- Enumerate concrete DSL parsers, blocks, aliases, file associations, tooling whitelists, and call sites.
- Record link maps, symbols, loaded libraries, startup, memory, and ordinary compilation time.
- Reconcile CUDA entry configuration with its provider callback and required bridge/wrapper.
- Inspect the produced dynamic export, not only the source filename.
- Specify canonical actual-descriptor transport and the identity/target admission gap.
- Identify existing shared source/diagnostic/type contracts to extend.

**Exit:** reproducible baseline and explicit inventory; packaging/admission gaps have owned fixes and failing qualification fixtures.

### M1 — Define shared profiles, snapshots, and service contracts

**Priority:** P1  
**Owners:** common contracts, source loader, blocks/session catalog, LSP.

Deliverables:

- Versioned grammar/profile/entry/container records.
- Immutable catalog with indexed aliases and attachment IDs.
- Shared source views, region mapping, result completeness, diagnostics, cancellation, and dependency summaries.
- Rule-schema version and provider callback identities.
- Internal typed service interface; externally versioned ABI design where required.
- LSP/CLI consumers use the same contract definitions.

**Exit:** two isolated sessions can bind independent aliases; invalid/ambiguous metadata is rejected; no concrete optional DSL imports are required by common contracts.

### M2 — Qualify ordinary Simple and SDN entry reuse

**Priority:** P1  
**Owners:** core parser, SDN, macro/type layers.

Deliverables:

- Shared Simple expression/suite/module source-view entry points.
- Safe indentation-origin handling.
- Passive SDN profile with strict admission schema checks.
- Existing parser results adapted without a second Simple parser.
- Explicit signature, macro, resolved, typed, and transform phases.

**Exit:** ordinary Simple source and Simple-domain source views agree; multiline string bytes and spans survive wrapping/extraction; required core checks cannot be bypassed.

### M3 — Deliver one complete foreign block/file provider

**Priority:** P1  
**Owners:** SQL domain, source loader, generic framing.

Deliverables:

- SQL query profile with inline and external `.sql` entry parity.
- Explicit dialect/schema/parameter binding.
- Qualified SQL framing including comments and supported quoted forms.
- Lazy provider loading, shared query result, canonical dependency recording.
- Missing-provider, ambiguity, malformed-boundary, and unsupported-entry diagnostics.
- Initial LSP routing and extraction preview.

**Exit:** positive and negative block/file fixtures produce equivalent normalized results; ordinary programs load no SQL provider.

### M4 — Deliver one Simple-compatible semantic provider

**Priority:** P1  
**Owners:** UI/schema domain, common rule evaluator, core semantics.

Deliverables:

- Ordinary Simple UI API and optional `ui{...}` expression profile.
- SDN tag/property/child rules.
- Typed callback for constraints beyond metadata.
- Resolved-identity attachment surviving aliases and shadowing.
- Validation-only path separated from explicit symbolic capture.
- Completion/hover data derived from the same schema and semantic results.

**Exit:** one parser path serves both surfaces; no plugin parse duplication; required domain errors appear in compiler and full LSP analysis.

### M5 — Complete shared LSP workflows

**Priority:** P1; starts with M1, integrates M2–M4.  
**Owners:** LSP, shared language services, provider tooling.

Deliverables:

- Immutable document/configuration/provider generations.
- Interactive recovery and full-analysis result distinctions.
- Incremental region invalidation and stale-diagnostic handling.
- Unicode/encoding/source-map conversion.
- Semantic completion, hover, definitions, references, formatting, and safe rename.
- Block/file extraction and inlining using source contracts.
- Cancellation, failure isolation, bounded caches, and lazy analysis loading.

**Exit:** compiler/LSP differential fixtures agree for complete source; broken/incomplete source does not receive false successful status; editor operations do not execute application code or eagerly load backends.

### M6 — Qualify frontend/backend pairing

**Priority:** P1/P2  
**Owners:** common admission, driver, one representative domain and backend.

Deliverables:

- Actual-descriptor admission shared by static/dynamic paths.
- Pair receipt and explicit output role/IR capability matching.
- Normal-MIR route preserving backend V1 compatibility.
- One versioned retained-domain-IR route where needed.
- Batch sessions, lifetime, cancellation, and result-buffer tests.
- Lightweight target analysis separated from heavy emission dependencies.

**Exit:** an incompatible IR, missing capability, wrong identity, or unsupported target fails before emission; existing V1 backend fixtures continue unchanged.

### M7 — Migrate remaining DSL families and remove core policy

**Priority:** P2  
**Owners:** domain owners, frontend, tooling.

Deliverables:

- Convert eligible DSLs to library/semantic/capture services using the Simple parser.
- Keep true foreign grammars in optional providers.
- Move math-specific frontend flags and concrete outline/block name lists out of core.
- Generate source/alias metadata and editor registrations from provider descriptors.
- Reconcile SHS/SSH and legacy source profiles.
- Keep existing foreign syntax behind explicit compatibility profiles.
- Update examples and documentation with executable qualification fixtures.

**Exit:** every inventoried DSL has a declared owner/profile; core and LSP do not contain unowned per-domain parsing tables.

### M8 — Promote the slim composition

**Priority:** P2; release gate  
**Owners:** build/release, performance, domain and LSP maintainers.

Deliverables:

- Host-only and dynamic provider build compositions.
- Static composition generated from the same descriptors.
- Full closure and load-trace evidence.
- Cold/warm and incremental performance comparisons against M0.
- Frozen numeric regression budgets.
- New-provider installation test with unchanged frontend executable.
- Final migration and fallback documentation.

**Exit:** all required qualification gates pass on the actual produced artifacts. Report measured differences; remove compatibility paths only after their usage and migration are accounted for.

---

## 18. Acceptance and qualification

### 18.1 Functional and semantic gates

| ID | Required evidence |
| --- | --- |
| SRC-01 | Inline/external parity for identical profile and entry, including errors and dependencies. |
| SRC-02 | Module/expression mismatches are explicit; extraction materializes required bindings. |
| SRC-03 | Simple-compatible DSL invokes the shared parser and preserves normalized ordinary AST structure. |
| SRC-04 | Multiline strings, whitespace, Unicode, CRLF, and indentation origins retain exact meaning. |
| CAP-01 | Foreign quote/comment/heredoc/brace fixtures frame correctly for declared supported syntax. |
| CAP-02 | Malformed framing and unknown aliases fail deterministically without guessing another grammar. |
| CAT-01 | Alias collisions, concurrent sessions, project changes, and missing providers are handled without global leakage. |
| RULE-01 | Rules follow resolved identities through aliases and do not affect unrelated shadowed names. |
| RULE-02 | Dynamic tags/formats receive the declared runtime/constant policy; unknown is not validated. |
| SEM-01 | Generated host constructs receive required core type/effect/ownership/IR checks. |
| SEM-02 | Explicit capture does not execute arbitrary callbacks during compilation or editor analysis. |
| PAIR-01 | Wrong identity, target, ABI, operation, capability, or domain-IR version is rejected before emission. |
| ABI-01 | Existing backend V1 providers still pass their unchanged compatibility fixtures. |
| LIFE-01 | Buffers release exactly once; cancellation and unloading preserve valid lifetimes. |
| CACHE-01 | Changes to schema, dependencies, provider, policy, or target invalidate every affected result. |
| CHECK-01 | Disabling diagnostic mode does not disable required correctness. |

### 18.2 LSP gates

| ID | Required evidence |
| --- | --- |
| LSP-01 | Complete-source CLI and full LSP analysis agree for the same snapshot/configuration/target. |
| LSP-02 | Recovery results remain explicitly incomplete; errors and unavailable providers cannot appear as successful validation. |
| LSP-03 | Edits to delimiters/quotes/imports invalidate the correct region graph. |
| LSP-04 | Positions and edits map correctly across Unicode encodings, line endings, nested regions, and macro/source mappings. |
| LSP-05 | Stale background diagnostics are superseded; cancellation obeys protocol behavior. |
| LSP-06 | Completion and hover use the same schema/type/domain facts as compilation. |
| LSP-07 | Rename and extraction require semantic reference/capture information and matching document versions. |
| LSP-08 | Opening/completing a file runs no application callbacks, commands, queries, or code-generation jobs. |
| LSP-09 | Cooperative provider failures/cancellation preserve host responsiveness; worker-isolated native crash/hang fixtures verify stronger containment where promised. |
| LSP-10 | Unsaved external-file changes invalidate referencing host results without changing an unrelated CLI disk snapshot. |

### 18.3 Closure and performance gates

Inspect actual build artifacts with the platform's link-map, symbol/import, and loaded-module tooling.

Verify that:

- The ordinary frontend composition excludes optional concrete domain/backends.
- The no-domain workload meets the structural zero-optional-work targets.
- Simple-compatible domains do not trigger a second full parser.
- The editor loads only required analysis artifacts.
- Batching and session reuse occur in real traces.
- Cold/warm latency and memory stay within the budgets fixed after baseline measurement.
- Installing a compatible dynamic domain changes provider/index files while the frontend executable checksum remains unchanged.

Do not infer these properties from source imports or configuration comments alone.

### 18.4 Test quality

Use real production entry points, adversarial delimiter fixtures, deliberate invalid pairs, and differential checks. Local doubles can test an interface but cannot qualify the whole loader/parser pipeline.

For migrations, compare against independent hand-authored expected semantics, not only two implementations that may share the same bug. Include negative controls that prove the checker rejects relevant mistakes.

Every capability in a released provider descriptor should have an owning fixture and an explicit supported subset. Test presence alone is not evidence of a passing run.

---

## 19. Compatibility and migration policy

### 19.1 Preserve meaning while changing ownership

Moving a parser or checker to a provider must preserve its documented supported semantics.

A deliberate syntax/semantic change requires a versioned profile and a migration. Do not use metadata routing to silently change the interpretation of old files.

Specifically:

- Existing math `loss`/`nograd` blocks retain their grammar until converted explicitly.
- Existing SHS shell files retain shell semantics.
- Existing SDN remains passive data.
- Existing JSON remains JSON when its profile is selected.
- Existing `.irdsl` and `.sui` remain on their parsers until qualified conversions are provided.
- Ordinary Simple code without domain imports remains ordinary Simple.

### 19.2 Defaults and compatibility profiles

During migration, compatibility manifests may expose old default block aliases. Keep them explicit at the composition/profile level and avoid linking every provider into the slim core.

Report deprecations with an exact replacement and source location. Do not use a silent “try the legacy parser” fallback.

### 19.3 Documentation and generated metadata

Maintain one source of truth for profile IDs, entry rules, aliases, extensions, capabilities, and supported syntax.

Generate or validate:

- Provider index records.
- Compiler source associations.
- LSP language/profile registration.
- Documentation capability tables.
- Build-group entries.
- Qualification fixture inventory.

Generated names do not establish semantic support; the provider's declared supported subset and tests remain authoritative.

### 19.4 Main risks and responses

| Risk | Design response |
| --- | --- |
| A “Simple-compatible” DSL needs hidden new syntax | Require shared-parser fixtures before migration; use foreign profile otherwise. |
| Block/file forms differ in scope or entry | Explicit bindings, entry contracts, and extraction qualification. |
| Universal capture scanner misframes foreign text | Qualified grammar framing and optional later fence support. |
| SDN grows into a second programming language | Bounded rules and named provider callbacks. |
| LSP and compiler drift | Shared services and differential complete-source tests. |
| Analysis package pulls in heavy backend dependencies | Separate analysis/backend artifacts within the same package where necessary. |
| Metadata overstates capabilities | Admit actual loaded descriptors and retain unknown states. |
| Incremental checks reuse stale facts | Complete dependency keys, generations, and explicit result status. |
| Refactoring preserves source layout but changes semantics | Independent expected results and negative controls. |
| “Slim frontend” is claimed without evidence | Actual closure, load traces, and performance gates. |

---

## 20. Rebuild boundaries and completion criteria

### 20.1 What changes when a provider changes

| Change | Expected affected components |
| --- | --- |
| New library DSL using existing Simple API forms | Library/package and its consumers. |
| New tag rule or schema within supported rule primitives | Provider metadata and affected semantic results. |
| New semantic callback using the qualified interface | Provider analysis artifact and affected results. |
| New foreign grammar within the qualified region/source contract | Provider parser/tooling artifacts and affected sources. |
| New compatible backend | Backend artifact/index and affected output builds. |
| New domain-IR schema | Explicitly compatible frontend/backend providers and affected results. |
| New core token, operator precedence, type rule, or ownership rule | Core frontend change. |
| Incompatible host/provider ABI | Versioned host/provider update. |
| New provider in a static-only composition | Composition relink; no per-domain frontend parser edit. |

### 20.2 Completion definition

The refactor is complete when all of the following are demonstrated:

1. Ordinary compilation uses only the built-in Simple/SDN language services and selected baseline code generation.
2. Foreign DSLs use imported named blocks inline and the same provider through external source profiles.
3. Eligible domain DSLs use the actual Simple parser, with optional regions and explicit semantic/capture contracts.
4. Tags and format restrictions are enforced by bounded rules or typed callbacks without adding per-domain host grammar.
5. Compiler and LSP share authoritative language services, source mappings, semantic identities, and diagnostics.
6. Required frontend/backend pair compatibility is checked against actual providers.
7. Existing backend V1 compatibility is retained.
8. Optional domain and backend loading is absent from unused paths.
9. Binary closure, runtime loading, semantic parity, editor behavior, and performance have measured qualification evidence.

The resulting extension unit is a **domain package with optional grammar, semantics, tooling, and backend roles**. A new domain that fits the qualified contracts should require its package and metadata to change, while the frontend and LSP reuse their existing implementations.

---

## 21. Evidence and references

### 21.1 Scope and status

Repository links below are pinned to the refreshed commit. The earlier user-supplied tree is historical context; this document does not assert a full diff against it.

The evidence supports the starting-point observations and implementation recommendations. It does not certify production loading, parser parity, every DSL family, toolchain availability, or performance.

Source-only review completed for this document:

- Existing block definitions, registry, session catalog, and frontend block/outline policy.
- SDN parsing and the parse-dialect adapter.
- Extension routing and relevant shell/IRDSL design/implementation sources.
- Internal/native backend interfaces, loader/admission behavior, runtime bridge, and selected packaging.
- Existing architectural direction and primary external language-service references.

Implementation, build execution, executable examples, ABI compatibility runs, and benchmarks are future work in the plan.

### 21.2 Repository evidence

| Ref | Source | Used for |
| --- | --- | --- |
| R01 | [Block registry][R01] | Eight default registrations and concrete imports. |
| R02 | [Block definition interface][R02] | Parse/validation/tooling ownership and current defaults. |
| R03 | [Immutable session catalog][R03] | Aliases, E0–E4, backend-selection restriction, framing and cache starting points. |
| R04 | [Block module][R04] | Registration timing and builder-development caveats. |
| R05 | [Frontend block types][R05] | Domain-specific modes/flags still in frontend types. |
| R06 | [Outline lexer][R06] | Hardcoded domain-name knowledge. |
| R07 | [Module resolver types][R07] | Current extension/source-mode table. |
| R08 | [SDN parser][R08] | Independent passive data grammar, spans, issue handling. |
| R09 | [Parse dialect adapters][R09] | SDN seam and documented shell-adapter limitation. |
| R10 | [SimpleOS shell guide][R10] | Current documented SHS shell syntax. |
| R11 | [Earlier Simple shell proposal][R11] | Proposed extra shell syntax and historical extension choice. |
| R12 | [IRDSL parser][R12] | Existing separate instruction-description grammar. |
| R13 | [BackendPortV1][R13] | Internal typed composition interface. |
| R14 | [Native backend ABI header][R14] | Current external operations, ownership, batching. |
| R15 | [Backend loader][R15] | Synthetic V1 descriptor and attestation distinctions. |
| R16 | [Native backend runtime bridge][R16] | Actual descriptor checks and target-matching gap. |
| R17 | [Full static backend composition][R17] | Broad optional backend imports. |
| R18 | [CUDA build group][R18] | Stale entry/comment to reconcile. |
| R19 | [CUDA provider entry][R19] | Existing provider callback; not proof of final exported ABI. |
| R20 | [Deterministic architecture][R20] | Prior slim-core, domain, diagnostic, and LSP direction. |
| R21 | [Common backend model and admission][R21] | Request/descriptor/attestation contracts. |
| R22 | [Backend sessions][R22] | Retained session/batch integration. |
| R23 | [SQL schema builder][R23] | Ordinary typed library approach. |
| R24 | [Legacy BDD DSL library][R24] | Callback-based library precedent, with legacy-tree qualification. |
| R25 | [UI guide][R25] | Existing template-language family. |
| R26 | [Checked dynamic loader][R26] | Artifact identity, exact symbol, lease/lifetime boundary. |
| R27 | [Driver backend selection][R27] | Current hardcoded backend policy to migrate. |
| R28 | [Versioned backend architecture][R28] | Existing backend architecture and qualification context. |

### 21.3 Primary external references

| Ref | Source | Design lesson used |
| --- | --- | --- |
| X01 | [Rust procedural macros][X01] | Syntax-extension inputs have a defined lexical/token boundary. |
| X02 | [MLIR operation definitions][X02] | Declarative constraints and custom verifiers can cooperate. |
| X03 | [LSP 3.17 specification source][X03] | Versioning, cancellation, and protocol contracts; negotiate supported capabilities rather than assuming every editor supports everything. |
| X04 | [Language Server Protocol overview][X04] | Shared editor protocol and reusable language-service ownership. |
| X05 | [MLIR dialect conversion][X05] | Explicit output legality and conversion contracts; referenced as an architectural analogy, not a required dependency. |
| X06 | [LSP position definition][X06] | Position encodings and UTF-16 compatibility. |
| X07 | [LSP versioned document edits][X07] | Document-version preconditions and non-overlapping edits. |
| X08 | [rust-analyzer architecture][X08] | Independent syntax/semantic services, immutable analysis snapshots, and protocol adaptation. |

The design uses these precedents selectively. It does not require adopting Rust macros, MLIR, or a new language framework.


[R01]: https://github.com/ormastes/simple/blob/47d7bc80d7d2dc6c14f8f3a59b3b41c4cf21bd19/src/compiler/15.blocks/blocks/registry.spl
[R02]: https://github.com/ormastes/simple/blob/47d7bc80d7d2dc6c14f8f3a59b3b41c4cf21bd19/src/compiler/15.blocks/blocks/definition.spl
[R03]: https://github.com/ormastes/simple/blob/47d7bc80d7d2dc6c14f8f3a59b3b41c4cf21bd19/src/compiler/15.blocks/blocks/session_catalog.spl
[R04]: https://github.com/ormastes/simple/blob/47d7bc80d7d2dc6c14f8f3a59b3b41c4cf21bd19/src/compiler/15.blocks/blocks/mod.spl
[R05]: https://github.com/ormastes/simple/blob/47d7bc80d7d2dc6c14f8f3a59b3b41c4cf21bd19/src/compiler/10.frontend/block_types.spl
[R06]: https://github.com/ormastes/simple/blob/47d7bc80d7d2dc6c14f8f3a59b3b41c4cf21bd19/src/compiler/10.frontend/treesitter/outline_lexer.spl
[R07]: https://github.com/ormastes/simple/blob/47d7bc80d7d2dc6c14f8f3a59b3b41c4cf21bd19/src/compiler/99.loader/module_resolver/types.spl
[R08]: https://github.com/ormastes/simple/blob/47d7bc80d7d2dc6c14f8f3a59b3b41c4cf21bd19/src/lib/common/sdn/parser.spl
[R09]: https://github.com/ormastes/simple/blob/47d7bc80d7d2dc6c14f8f3a59b3b41c4cf21bd19/src/compiler/80.driver/parse_dialect_adapters_v1.spl
[R10]: https://github.com/ormastes/simple/blob/47d7bc80d7d2dc6c14f8f3a59b3b41c4cf21bd19/doc/07_guide/app/simpleos/simpleos_shell_scripting.md
[R11]: https://github.com/ormastes/simple/blob/47d7bc80d7d2dc6c14f8f3a59b3b41c4cf21bd19/doc/05_design/app/tools/simple_shell_design.md
[R12]: https://github.com/ormastes/simple/blob/47d7bc80d7d2dc6c14f8f3a59b3b41c4cf21bd19/src/compiler/70.backend/irdsl/parser.spl
[R13]: https://github.com/ormastes/simple/blob/47d7bc80d7d2dc6c14f8f3a59b3b41c4cf21bd19/src/compiler/70.backend/backend_port.spl
[R14]: https://github.com/ormastes/simple/blob/47d7bc80d7d2dc6c14f8f3a59b3b41c4cf21bd19/src/compiler/70.backend/backend_plugin/abi/simple_backend_plugin_v1.h
[R15]: https://github.com/ormastes/simple/blob/47d7bc80d7d2dc6c14f8f3a59b3b41c4cf21bd19/src/compiler/70.backend/backend_plugin/loader.spl
[R16]: https://github.com/ormastes/simple/blob/47d7bc80d7d2dc6c14f8f3a59b3b41c4cf21bd19/src/runtime/runtime_backend_plugin.c
[R17]: https://github.com/ormastes/simple/blob/47d7bc80d7d2dc6c14f8f3a59b3b41c4cf21bd19/src/plugins/backend_registry/full_static_backend_ports.spl
[R18]: https://github.com/ormastes/simple/blob/47d7bc80d7d2dc6c14f8f3a59b3b41c4cf21bd19/config/build/backends_cuda.sdn
[R19]: https://github.com/ormastes/simple/blob/47d7bc80d7d2dc6c14f8f3a59b3b41c4cf21bd19/src/plugins/backend_cuda/provider_entry.spl
[R20]: https://github.com/ormastes/simple/blob/47d7bc80d7d2dc6c14f8f3a59b3b41c4cf21bd19/doc/04_architecture/infra/deterministic_architecture_for_ai_development.md
[R21]: https://github.com/ormastes/simple/blob/47d7bc80d7d2dc6c14f8f3a59b3b41c4cf21bd19/src/compiler/00.common/backend_plugin/model.spl
[R22]: https://github.com/ormastes/simple/blob/47d7bc80d7d2dc6c14f8f3a59b3b41c4cf21bd19/src/compiler/70.backend/backend_plugin/session.spl
[R23]: https://github.com/ormastes/simple/blob/47d7bc80d7d2dc6c14f8f3a59b3b41c4cf21bd19/src/lib/nogc_sync_mut/database/sql/schema.spl
[R24]: https://github.com/ormastes/simple/blob/47d7bc80d7d2dc6c14f8f3a59b3b41c4cf21bd19/src/compiler_rust/lib/std/src/spec/dsl.spl
[R25]: https://github.com/ormastes/simple/blob/47d7bc80d7d2dc6c14f8f3a59b3b41c4cf21bd19/doc/07_guide/lib/misc/ui.md
[R26]: https://github.com/ormastes/simple/blob/47d7bc80d7d2dc6c14f8f3a59b3b41c4cf21bd19/src/compiler/70.backend/backend_plugin/dynamic_loader.spl
[R27]: https://github.com/ormastes/simple/blob/47d7bc80d7d2dc6c14f8f3a59b3b41c4cf21bd19/src/compiler/80.driver/driver_backend_plugin_selection.spl
[R28]: https://github.com/ormastes/simple/blob/47d7bc80d7d2dc6c14f8f3a59b3b41c4cf21bd19/doc/04_architecture/versioned_codegen_backend_plugin.md
[X01]: https://doc.rust-lang.org/reference/procedural-macros.html
[X02]: https://mlir.llvm.org/docs/DefiningDialects/Operations/
[X03]: https://github.com/microsoft/language-server-protocol/blob/gh-pages/_specifications/lsp/3.17/specification.md
[X04]: https://microsoft.github.io/language-server-protocol/
[X05]: https://mlir.llvm.org/docs/DialectConversion/
[X06]: https://github.com/microsoft/language-server-protocol/blob/gh-pages/_specifications/lsp/3.17/types/position.md
[X07]: https://github.com/microsoft/language-server-protocol/blob/gh-pages/_specifications/lsp/3.17/types/textDocumentEdit.md
[X08]: https://rust-analyzer.github.io/book/contributing/architecture.html
