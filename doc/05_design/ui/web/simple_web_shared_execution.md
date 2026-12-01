# Simple Web — Shared Execution, UTF-8 Text, and Secure GUI Integration

**Consolidated architecture, detailed design, and implementation plan**  
**Date:** 2026-12-01 (Asia/Seoul)  
**Target branch:** `ormastes/simple`, `release/1.0.0`  
**Source audit snapshot:** `fd79578052b26ef9d72b3543f60a651b91cf37b6`  
**Status:** implementation proposal with a source-verified inventory; no new benchmark, conformance, or platform qualification result is claimed.

> Ingest note: part 1 as received from the owner on 2026-12-01. The text ends inside §6.5; §6.5 (rest) through §22 arrive in later parts.

## Contents

1. [Purpose and decisions](#1-purpose-and-decisions)
2. [Verified baseline and corrections](#2-verified-baseline-and-corrections)
3. [Performance objective and diagnosis](#3-performance-objective-and-diagnosis)
4. [Architecture and ownership](#4-architecture-and-ownership)
5. [Interpreter, AOT, and JIT execution](#5-interpreter-aot-and-jit-execution)
6. [Shared hotspot optimization, loader, and linker](#6-shared-hotspot-optimization-loader-and-linker)
7. [Language-specific execution designs](#7-language-specific-execution-designs)
8. [UTF-8 text and encoding boundaries](#8-utf-8-text-and-encoding-boundaries)
9. [DOM storage, indexing, and mutation](#9-dom-storage-indexing-and-mutation)
10. [Parser and frontend reuse](#10-parser-and-frontend-reuse)
11. [GUI script-to-application communication](#11-gui-script-to-application-communication)
12. [Authority, isolation, and bridge security](#12-authority-isolation-and-bridge-security)
13. [Memory ownership and leak prevention](#13-memory-ownership-and-leak-prevention)
14. [Events, asynchronous work, and teardown](#14-events-asynchronous-work-and-teardown)
15. [Platform capabilities and deployment profiles](#15-platform-capabilities-and-deployment-profiles)
16. [Benchmark design and acceptance gates](#16-benchmark-design-and-acceptance-gates)
17. [Correctness and adversarial verification](#17-correctness-and-adversarial-verification)
18. [Implementation work packages](#18-implementation-work-packages)
19. [Configuration, diagnostics, and operational evidence](#19-configuration-diagnostics-and-operational-evidence)
20. [Risks, rollout, and completion criteria](#20-risks-rollout-and-completion-criteria)
21. [Glossary](#21-glossary)
22. [Sources and evidence boundaries](#22-sources-and-evidence-boundaries)

## 1. Purpose and decisions

Build Simple Web as a consumer of Simple's language, compiler, runtime, storage, profiling, and backend infrastructure. Optimize JavaScript (JS), SimpleScript (SS), and WebAssembly (WASM) without creating three independent optimization stacks. Include safe, efficient communication between scripts and native Simple GUI application code, with explicit ownership and cleanup.

The primary product objective is **less than twice Chrome's elapsed execution time on a declared, versioned suite of equivalent workloads**, under the acceptance rules in section 16. This is a target to establish through implementation and measurement. A shared architecture does not itself establish that result, and it does not imply the same performance on every program or platform.

### 1.1 Decisions

| ID | Decision | Required consequence |
|---|---|---|
| D01 | Share execution infrastructure | Reuse typed IR, optimization services, native backends, code publication, profiling, and cache contracts across Simple, SS, JS, and WASM. |
| D02 | Preserve language semantics | Keep JS parsing/object/coercion behavior and WASM validation/memory/trap behavior explicit. Do not translate either language through ad hoc Simple source text. |
| D03 | Support interpreter, AOT, and JIT | The execution mode changes code production and scheduling, not authority or observable language behavior. Unsupported combinations are reported explicitly. |
| D04 | Reuse ordinary Simple for SS | Use the normal frontend and execution machinery through a restricted web entry point. Retire the separate source-oriented SS evaluator after parity and isolation gates. |
| D05 | Make UTF-8 the internal text default | Use validated UTF-8 for Simple/SS text, decoded source, and ordinary web text; preserve JS/DOM code-unit strings in a distinct lossless compatibility type. |
| D06 | Convert at specified boundaries | Decode or encode according to the resource/API contract. Do not transcode binary bodies, WASM modules, or arbitrary network buffers. |
| D07 | Extend existing DOM storage | Consolidate existing embedded fields, bounded arrays, dictionary overflow, identity indexes, and shared node-storage policy. Preserve one authoritative DOM owner. |
| D08 | Share the host interface | Generate language bindings to typed DOM and application operations; use stable handles and incremental mutation records. |
| D09 | Keep direct native callbacks | Trusted Simple GUI callbacks use typed compiled calls. Page scripts access only explicitly exported application endpoints. |
| D10 | Bind authority to execution context | Capabilities belong to authenticated sessions, realms, resources, and document lifetimes. AOT/JIT compilation never expands permissions. |
| D11 | Make lifetimes explicit | Trace managed cross-runtime edges and deterministically close external resources. Navigation, cancellation, traps, and failed construction must release ownership. |
| D12 | Share mechanisms with loader/linker | Reuse IR optimization, profiling, code-version and cache services with the Simple loader and pure Simple linker, while keeping their policies separate. |
| D13 | Keep the default frontend small | Web grammars, engines, encodings, and heavy optimizers are selectable providers; ordinary Simple/SDN compilation must not initialize them. |
| D14 | Require executable evidence | A plan, enum, example recognizer, or emitted object file is not proof of executed native code, compatibility, isolation, or speed. |

All new API names, records, configuration keys, and directory placements proposed below are design vocabulary unless linked to existing source. They are not claims that those interfaces are already implemented. Existing accepted architecture decisions remain authoritative; changes to them must be explicit.

### 1.2 Scope

This program covers execution, host integration, text, DOM data access, events, lifecycle, profiling, caching, and the performance of their boundaries. Layout and rendering participate through mutation effects and measured end-to-end workloads. It does not make a shared optimizer responsible for CSS layout algorithms, font shaping, graphics-driver correctness, or every Web API.

Production code should use native-compiled pure Simple where its execution path is qualified. A bootstrap interpreter or another provider may be useful for diagnostics, but results must identify it and must not silently substitute it for the intended production composition.

## 2. Verified baseline and corrections

The snapshot is the commit cited in the preceding investigation, not an assertion about the current branch tip. Selected source was re-read for this document. No compiler, browser, native backend, or benchmark was executed during this audit.

### 2.1 What exists and what remains

| Area | Source-verified state at the snapshot | Consequence for this plan |
|---|---|---|
| Simple tiered manager | Lazy JIT initialization, function profiles, call counts, and a source-to-native Tier-1 bridge exist. Its source explicitly keeps `Fast` at Tier 1 because no Tier-2 compiler runs in that manager. [R01] | Reuse the manager's foundations; implement and verify optimizing compilation/publication before describing a working second tier. |
| Hotspot policy | Concrete plan/provider/budget structures exist. Some candidate facts are derived from source scanning; specialization also carries declared semantic facts. [R02] | Reuse scheduling and reporting. Require checked IR, valid guards, and executable recovery for safety-critical transformations. |
| Native boundary | Current manager calls `rt_jit_compile_source` and narrow native call interfaces. [R01] | Add an IR-based service and typed call descriptors; do not make web execution regenerate Simple source. |
| JS general path | An AST cache and `JsInterpreter.execute(program)` are present. `eval` checks `_eval_browser_host_fast_path` first. [R03] | Build a general execution path with numeric slots and compact instructions. Audit existing shortcut behavior. |
| JS example shortcuts | Exact source comparisons return fixed results for particular TextEncoder, TextDecoder, and WASM-validation expressions. [R03] | Passing those strings is insufficient evidence of general API support. Add runtime-input and source-variation tests. |
| Browser WASM path | The inspected exported-function evaluator consumes `payloadHex`, revisits body/local metadata, constructs execution arrays, and interprets opcodes. Memory helpers use sparse searches and JS object properties. [R04] | Decode raw bytes once and use real indexed linear memory before prioritizing advanced JIT work. This finding is specific to the inspected browser path. |
| SS VM | Separate values, source-based function bodies, local/closure lookup, and expression/statement caches exist. [R05] | Preserve behavior while replacing duplicated execution machinery. |
| SS event setup | The session calls `install_document(current_dom, false)` before SS dispatch. That method traverses for a maximum node ID and clears DOM lookup caches even without document replacement. [R05][R06] | Remove document-wide setup from unchanged event turns and preserve valid indexes. |
| DOM attributes | `BeDomNode` already has embedded masks/hot attributes, bounded attribute arrays, and dictionary overflow. [R08] | Extend and consolidate the current hybrid representation. |
| DOM ID access | A native identity index exists. The JS shim also has a by-ID cache, an interpreted connectivity check, and recursive fallback. [R07][R09] | Route wrappers to the existing authoritative native index and maintain it incrementally. |
| JS events | Target/event listener buckets, dispatch snapshots, mutation handling, tombstones, and `once` behavior exist. SS still has separate scans. [R06] | Generalize the existing event owner instead of replacing correct behavior with another dispatcher. |
| Structural mutation heuristic | Source-text checks for words such as `drag`, `set_html`, and `append_html` occur in the agent-script publication path. [R06] | Replace this path with actual mutation effects; do not characterize every event path as using the heuristic. |
| Node storage | `AttributeStoreV1` implements embedded-owner delegation, optional columns, sparse hash, and compact array-index storage. Pointer placements are explicitly rejected. [R10] | Share the existing policy and storage mechanisms; qualify generated native access and stable-reference requirements separately. |
| Existing benchmark | Different workloads, runtime/setup costs, three measured samples, wall-clock timing, weak JS output checking, and no isolated WASM case. [R11] | Replace its use as a comparative performance oracle. Retain useful smoke scenarios. |
| Legacy SS execution | The compatibility runner denies ambient compiler execution and external script-file reads. [R12] | Keep that denial; a shared frontend must not reopen host filesystem/process access. |

### 2.2 Detailed implementation cautions

**Tier policy is not a deoptimizer.** A `safe_deopt` flag does not reconstruct optimized frames, roots, or inlined call state. Similarly, a selected backend or a planned optimization pass is not proof that the pass ran or that generated code was entered. [R01][R02]

**Existing storage abstraction is not automatically a direct native field.** `AttributeStoreV1` resolves placement at construction, but its operations still dispatch on placement and generic optional values. Generated specialization, layout widths, boxing, owner-call overhead, and cache behavior require native measurement. Its explicit pointer-placement refusal must remain until growth, rehash, pinning, and reclamation are safe. [R10]

**Source and design prose can diverge.** The older hotspot design describes a linear pseudo-phi fallback; the inspected MIR interpreter has predecessor-aware phi handling. Use source-matched branch/loop tests to qualify behavior instead of repeating stale prose. [R13][R14]

**The async plan at the baseline is also relevant.** It distinguishes host asynchronous work from language-owned promise/timer queues and identifies GC/no-GC payload rooting as an integration gate. Reuse that ownership boundary and tier-explicit modules; do not create another scheduler to implement the GUI bridge. [R16]

## 3. Performance objective and diagnosis

### 3.1 Why the current browser path can be much slower

The source supports several concrete overhead candidates: source-oriented evaluation, repeated WASM body decoding, simulated memory access, SS cache invalidation during event setup, projected DOM wrappers, and interpreted DOM helpers. It also shows optimizations already in place. Their relative contribution to the user-reported roughly 100× gap is unmeasured. [R03][R04][R05][R06][R07]

A further hypothesis is that some measurements execute the browser implementation through the Simple seed/interpreter. That would add host interpretation around guest interpretation. The benchmark must identify the actual producer binary and path before treating this as the explanation.

Split elapsed time into separately measured domains:

`startup + source decoding/parsing + validation/lowering + compilation + guest execution + host conversion/dispatch + DOM work + layout/paint + collection/scheduling`

Record exclusive timings or a trace with explicit nesting; do not sum overlapping inclusive timers.

Two compilation steps have different purposes:

- **Compile the browser/runtime itself:** remove interpretation overhead from engine loops, allocation, DOM, encoding, and the bridge.
- **Compile guest programs:** remove guest opcode/evaluator dispatch and specialize hot script operations.

The first can improve an interpreter-only product. It does not prove that guest JS or WASM is JIT-compiled.

### 3.2 What less than 2× Chrome means

For elapsed-time cases, define `ratio = Simple elapsed / Chrome elapsed`. A ratio below 2.0 means Simple takes less than twice as long. For throughput scores, use the inverse comparison only when both runs use the same benchmark's scoring rules.

The goal applies to a named platform, build composition, execution mode, benchmark version, feature set, and input. Compare the same JS source and the same WASM bytes. Compare SS to ordinary Simple first; a separate equivalent-application comparison with Chrome JS must disclose type and numeric-semantic differences.

If a comparable 100× baseline is confirmed, reaching 2× needs roughly a 50-fold improvement. Do not assign invented intermediate multipliers to architecture changes. Each change earns its measured result. UTF-8 reduces some conversions and allocations, but cannot by itself remove evaluator dispatch or whole-document rescans.

V8's published architecture demonstrates the usefulness of separate inexpensive and optimizing tiers and of reusing compiler infrastructure across JS and WASM. Its implementation and results are reference material, not Simple performance evidence. [W01][W02]

## 4. Architecture and ownership

### 4.1 Execution architecture

```mermaid
flowchart TD
    S["Simple and restricted SS frontend"] --> SI["Typed Simple IR"]
    J["JS frontend"] --> JI["JS semantic IR and runtime operations"]
    W["WASM decoder and validator"] --> WI["Validated WASM IR"]
    SI --> L["Shared low-level IR and effect model"]
    JI --> L
    WI --> L
    L --> I["Interpreter service"]
    L --> C["Shared compiler and optimizer service"]
    C --> A["AOT artifact"]
    C --> N["JIT code version"]
    P["Shared profiles and hotspot policy"] --> C
    I --> P
    N --> P
```

The diagram describes shared services and contracts. It does not require every language to have identical high-level instructions, bytecode encoding, value representation, heap, or baseline compiler. A fast WASM baseline compiler may lower directly from validated instructions while sharing code emission, register-allocation utilities, ABI, and code management. JS can retain dedicated semantic operations until it has enough information to lower safely.

### 4.2 Responsibilities

| Owner | Responsibility | Boundary |
|---|---|---|
| Common runtime contracts | Function/module/site IDs, ABI descriptors, effect vocabulary, capability identities, versioned profile records | No browser implementation, interpreter-private value, or compiler AST dependency |
| Compiler common/IR owners | Typed IR, verified semantic facts, optimization plan input, source origin | No DOM or application-service import |
| MIR optimizer | Shared legal transformations and backend/cost filtering | Language-specific legality is checked before selecting a transformation |
| Backend providers | Machine code, relocations, stack maps, unwind/trap metadata, target features | Static or dynamic selection; unavailable capability is explicit |
| Execution service | Interpreter frames, JIT registration, code-version publication, safepoints, fallback | Execution contexts carry their own authority and memory ownership |
| Language providers | SS admission, JS semantics, WASM validation and instance state | Do not duplicate common profiling, code caches, or DOM stores |
| Shared text/encoding library | Validated UTF-8, byte scanning, compatibility strings, conversion primitives | Host/API adapters choose the conversion policy |
| Structural/storage owners | Schema/placement contracts, containers, identity, safe projections | AST and DOM remain separate semantic owners |
| DOM owner | Node identity, tree membership, indexes, mutation effects, event targets | Runtimes retain handles/wrappers, not independently mutable DOM copies |
| Browser session | Realms, page lifecycle, event-loop integration, host-work completion | Uses existing scheduler/async facades |
| GUI bridge/broker | Typed exports, authority checks, channels, cancellation, resource scopes | Application code exposes only declared operations |
| Application | State, business rules, typed endpoints, trusted GUI callbacks | Does not manipulate interpreter internals |
| Loader and pure Simple linker | Artifact binding, relocation, code versions, hot-swap publication | Call shared optimization services when suitable IR is available |

Keep the normal compiler's dependency direction away from the web engine. Existing files under `compiler/95.interp` can retain compatibility facades while reusable pure policy/contracts move to their established common owner. Do not move private backend implementations upward merely to satisfy an import.

`AttributeStoreV1` currently resides in compiler common. Runtime adoption should expose the appropriate compiler-independent storage surface through existing structural/runtime owners, with an adapter for the compiler. It must not make a lightweight browser import the complete compiler, and it must not create a competing schema resolver. [R10][R15]

### 4.3 Common function and host-operation contracts

Proposed `FunctionUnit` metadata includes:

- Module identity, language/semantic version, numeric function/site identity, validated IR handle, and source map.
- Parameter/result ABI, closure/environment layout, exception/trap behavior, and GC/safepoint description.
- Required execution features and host imports; capabilities are supplied by the calling context, not embedded as unrestricted authority.
- Optimization eligibility, verified dependencies, target feature constraints, and code-size/compile-cost budget.

Proposed `HostOperation` metadata includes exact argument/result types, effects, authority requirement, thread affinity, ownership, sync/async behavior, cancellation, and resource limits. Resolve names and schemas before hot calls. An IR host-call instruction contains a bound operation ID and context, not a string to evaluate.

A language adapter can carry its own `JsValue`, typed SS value, or WASM primitive at the edge. The common ABI should not force every temporary integer to contain string, float, boolean, and collection fields.

## 5. Interpreter, AOT, and JIT execution

### 5.1 Mode matrix

| Language | Interpreter | AOT | JIT |
|---|---|---|---|
| SS | Normal Simple execution under restricted imports/effects, with web bindings | Compile validated application/page modules for a declared target and runtime profile | Reuse Simple baseline/optimizing services with the same restrictions |
| JS | Compact executable representation with JS runtime semantics | Precompile known modules to general JS-aware native code; retain dynamic operations and allowed dynamic-code fallback | Baseline code first, then guarded specialization with recovery |
| WASM | Decode/validate once, then execute typed instructions over instance memory | Compile validated modules and preserve import/memory/trap contracts | Fast native compilation, then budgeted optimization |

AOT JS does not make arbitrary JS statically typed. A program may still depend on dynamic objects, getters, prototypes, runtime module resolution, or permitted `eval`. Under a no-JIT policy, allowed dynamic code can run in the interpreter. Under a closed application policy, unsupported dynamic features are rejected explicitly. AOT cannot silently change program semantics to meet a benchmark.

Use precise composition names: an **AOT-with-interpreter** composition has no runtime native compiler and interprets permitted dynamic code. A **closed native-only AOT** composition admits its declared precompiled feature set and rejects unsupported dynamic execution explicitly. Interpreter-only, no-JIT, and native-only are not synonyms.

A cached JIT artifact is precompiled code at load time, but is not automatically an approved deployable AOT package. Trust, provenance, ABI, target, feature, and capability-policy checks still apply.

### 5.2 Build and runtime selection

Select providers through the existing build/loader configuration system rather than language source syntax. A normal app can request an interpreter-only, AOT-only, tiered, or closed-profile composition. The selected composition records which providers are linked, loaded, and actually used.

Initialization should be lazy and closure-driven. A native GUI app with no web import should not load JS, WASM, HTML, legacy encodings, or a JIT. A static page should not create a guest JIT just because the browser supports one. A JIT-disabled composition must have no reachable executable-code-generation path, including regex or helper-code generators unless separately permitted.

### 5.3 IR and execution parity

Share optimizations only after the IR exposes the relevant semantics:

| Concern | Required representation |
|---|---|
| Numeric operation | Width, signedness, overflow/trap behavior, floating-point rules, and conversions |
| Memory access | Address space, bounds, alias information, alignment, atomic/order rules, and possible trap |
| Property access | Possible getter/proxy/prototype effects; shape and dependency guards where applicable |
| Host call | May allocate, throw/trap, reenter script, suspend, mutate DOM, or invalidate assumptions |
| Control flow | Real predecessor/phi semantics, exceptions, returns, and suspension points |
| Managed reference | Rooting, write barriers, relocation/pinning, and lifetime scope |

Dead-code elimination must not remove an observable trap or call. Loop motion must respect reentrancy and memory changes. Vectorization must preserve the required numerical and exception behavior. A language-specific intrinsic may remain a call until safe lowering is implemented.

### 5.4 Native code management

The common code owner manages writable-to-executable publication according to the platform, instruction-cache synchronization, relocations, unwind/trap tables, GC maps, version dependencies, and reclamation. These services are shared with the loader.

Publish fully constructed code versions through a stable function-entry cell. Existing calls retain their selected version until a valid transition point. Do not reclaim code while active frames, callbacks, continuations, profiler readers, or deoptimization records can still reference it. Failure leaves the current executable/interpreter path intact and releases the failed compilation's resources.

Invalidation also applies to active optimized frames. Dependency guards, safepoint recovery, or equivalent mechanisms must prevent subsequent use of an invalid assumption, including after reentrant calls. Keeping an old code object alive does not authorize continued execution under invalidated assumptions.

## 6. Shared hotspot optimization, loader, and linker

### 6.1 Reuse and extension

Reuse the current hotspot planner's thresholds, budgets, backend eligibility, selected/skipped-pass reporting, and fallback decisions. Replace the browser-facing source recompilation boundary with validated IR and typed entry descriptors. Source scans may suggest candidates; they must not authorize speculative transformations. [R01][R02][R13]

The shared service needs these operations, with final names selected by the existing owners:

| Operation | Meaning |
|---|---|
| Register function | Bind immutable validated code plus semantic/ABI metadata |
| Record sample/counter | Associate execution evidence with a versioned site |
| Plan compilation | Select legal passes within time/code/memory budgets |
| Compile | Produce an unpublished code object with all required metadata |
| Publish | Atomically admit a complete version for eligible future entries |
| Invalidate | Stop future use of assumptions that no longer hold |
| Recover/retire | Resume through a valid fallback and reclaim when references drain |

### 6.2 Profiling domains and overhead

Keep guest hotness distinct from the time spent in the engine implementing the guest. A WASM decode helper becoming hot should prompt an engine optimization; it must not be mistaken for a particular guest function's hotness.

Use shared SPY/XRay/profile contracts where their provider is qualified. Sample native stacks for expensive functions; use inexpensive function/backedge counters and targeted JS feedback for promotion and specialization. Diagnostic field tracing is opt-in. A disabled observer must not allocate records or construct text labels on each call.

Profile keys must distinguish source/module identity, function/site, language semantics, target/runtime version, host ABI, instrumentation, and relevant policy. Counts from a prior document must not grant authority or prove an assumption in a new document. Profiles are hints, never semantic or security proof.

### 6.3 Tier strategy

| Stage | Purpose | Initial implementation rule |
|---|---|---|
| Interpreted or AOT entry | Immediate usable execution | Parse/decode once; direct frame slots; no source replay for callbacks |
| Baseline native | Remove interpreter dispatch cheaply | Narrow optimization budget; accurate safepoint and trap metadata |
| Optimizing native | Specialize genuinely hot work | Guards, dependencies, recovery, and actual entered-code evidence required |
| Optional OSR | Upgrade a currently running loop | Separate gate for frame/local/stack reconstruction |

Do not require every language to use every stage. WASM can start with native baseline compilation when supported. An AOT application can operate without any runtime compiler. A short-lived page may never benefit from promotion.

Use a benefit estimate such as:

`expected remaining calls × expected time saved per call > compilation time + additional guard/profile time`

Code memory, transient compilation memory, UI responsiveness, and background-thread budgets are additional independent constraints. Do not add bytes directly to a time equation. Suppress repeated recompilation after unstable assumptions or failures; retain bounded failure metadata keyed to the actual compilation inputs.

### 6.4 JS specialization and recovery

JS feedback may include type classes, object shapes, call targets, array element kinds, and string representations. Each optimized assumption has a guard or an invalidation dependency. Before enabling speculative code, implement frame-state maps, reconstructed values and objects, exception continuation, GC roots, and exact continuation points. Do not replay a host mutation during deoptimization.

Start with nonspeculative optimizations and guarded helper fast paths that can take a local slow path. Add frame-level deoptimization only after it is executable and tested. OSR is a further capability; a call-count planner alone cannot accelerate an already-running long loop.

### 6.5 Loader, linker, AOT, and caches

The loader and pure Simple linker should reuse the same IR optimizer, code-object metadata, target admission, profile identities, and version retirement. Their scheduling differs from browser JIT scheduling. Link-time optimization is available only when suitable IR is retained; arbitrary native machine code is not equivalent optimization input.

A persistent executable-cache key includes source/module content identity, language semantics, compiler/provider version, IR/bytecode version, target ABI/CPU features/endianness, host ABI, GC strategy, layout assumptions, instr

<!-- PART 1 ENDS HERE (truncated mid-sentence in §6.5). Continue with part 2. -->

---

# Appendix R. Reconciliation 2026-12-01 (architect addendum, NOT owner text)

Everything above the rule is the owner's document as received. Later parts
(the rest of section 6.5 through section 22) are spliced in ABOVE this
appendix, replacing the part-1 end marker. This appendix is the chief
architect's reconciliation of the owner text with what exists today. Where the
two disagree, the owner text wins and this appendix is the thing to fix.

Evidence boundary, in the document's own D14 sense: the statements below come
from reading source at `origin/release/1.0.0` @ `5cdbf19f94d` and the PR
bodies, diff file lists and documents of the cited pull requests. The reading
was done by two read-only search passes; the architect re-read directly only
the `install_document` call sites and body, the `force_structural` lines, the
`_eval_browser_host_fast_path` comparison counts, the Tier-2 comment in
`tiered_jit_manager.spl`, the `rt_jit_compile_source` declaration sites, the
JS `.length` implementation, ADR-002, ADR-005 and section 1 of the page-script
design. Other line numbers are as reported by the search passes and should be
re-checked by the lane that acts on them. Nothing was compiled, run or
measured for this appendix. Numbers quoted from a PR are that
PR's own claim. Three status words are used and never mixed:

- **release**: present on `release/1.0.0` @ `5cdbf19f94d`.
- **open PR**: only in an open pull request (number and head sha given once in R.1).
- **local-only**: a branch that exists in a local worktree and is not on origin.

Sections 7 to 22 of the owner text (language designs, UTF-8, DOM storage,
parser reuse, GUI bridge, security, memory, events, platforms, benchmark gates,
work packages) have not been received. The lane map in R.6 is therefore keyed
to decisions D01 to D14 and the rows of section 2.1, and is provisional until
section 18 arrives. It deliberately mints no work-package ids.

Naming: the async plan has its own decisions D1 to D6 and renames R1 to R6.
They are written `async-D1` and `async-R1` here so they cannot be confused
with D01 to D14.

## R.1 Lanes and where their work is

| Lane | Carrier | Status |
|---|---|---|
| Simple page scripts (SS on the shared compiler), design | #13335 `33f7ce08251`, `doc/05_design/ui/web/simple_page_script_shared_execution.md` | open PR, docs only |
| Simple page scripts, step 1 code | #13344 `c593c83adde` (`common/script_host/{execution_budget,script_trust}.spl`, `nogc_sync_mut/jit/sandboxed_jit.spl`, VM fail-closed changes) | open PR |
| Seed JIT sandbox (TODO 581, 582, 583, 588, 589) | branch `work/seed-jit-sandbox-20261201` | local-only, 0 commits ahead of release, clean tree when read: nothing is implemented yet |
| Seed JIT, GUI callers | #13332 `13845f4c59b` | open PR |
| JIT fact copying and loader relocation lookup | #13351 `d088e37c55e` | open PR |
| JS perf steps 2, 3, 5 and the roadmap `doc/05_design/lib/js_engine/js_engine_execution_perf_roadmap.md` | #13313 `ed8896b044c`, #13346 `340b289acd7`, #13347 `f042ca3daf7` (step 1, #13312, is merged) | open PRs |
| WASM decode-once engine and the roadmap `doc/05_design/lib/web/wasm_engine_performance_roadmap.md` | #13319 `cb10adbbc93`, #13325 `71967f0b5b7` | open PRs |
| JS async | #13322 `0c4ed5c0d8c`, #13336 `a567cef4159` | open PRs |
| Async unification, plan `doc/03_plan/language/concurrency/gc_nogc_async_api_unification.md` | plan on release; step 0 #13330 `0ff65102ac9`, step 1 #13338 `ab2e16cb523`, step 2 #13341 `a652549dfd5`, step 4 #13349 `bc0cec5cae1` | plan release; steps open PRs |
| JS libraries | #13317 `52c4a91f110`, #13327 `741644fec72` | open PRs |
| Web engine hot path | branch `work/web-engine-hotpath-20261201` | local-only, 0 commits |

Consequence for this document's cross-references: the page-script design and
the two roadmaps are not on the release branch, so this PR cannot edit them
without colliding with the PRs that add them. They are reconciled here, and
each must gain a "superseded by / read first" pointer to this document in its
own PR or immediately after it lands (R.6, lane L0).

## R.2 Section 2.1 rows re-verified at `5cdbf19f94d`

The owner's snapshot was `fd79578052b`; this is the same check at the current
release tip. "Owner" is the lane in R.6.

| 2.1 row | Verified at release tip | Covered by | Owner |
|---|---|---|---|
| Simple tiered manager | TRUE. `src/compiler/95.interp/execution/tiered_jit_manager.spl`: lazy init :80-85, profiles and counts :67-69, ":194 no Tier-2 compiler runs in TieredJitManager, so JitTier.Fast remains Fast". | Nobody implements a second tier. | L10 |
| Hotspot policy | TRUE. `95.interp/execution/tiered_jit.spl`: `JitHotspotPlan` :58, budget :336, `_jit_hotspot_source_scan` :408 feeding facts, `safe_deopt` is a field :47 gated at :149. | #13351 touches fact copying only. | L10 |
| Native boundary | TRUE. `extern fn rt_jit_compile_source(handle: i64, source: text) -> text` (manager :14, called :34); defined in the seed at `src/compiler_rust/compiler/src/interpreter_extern/jit_native.rs:128`. Also declared in `src/lib/nogc_sync_mut/jit/{tiered_jit,jit_x86_mixed,jit_arm_mixed,jit_riscv_mixed}.spl`. No IR entry exists. | IR entry is TODO 584 in #13335; no lane has started it. | L10 (R.4 a) |
| JS general path | TRUE. `src/lib/nogc_sync_mut/js/engine/runtime.spl`: `eval` :156 calls `_eval_browser_host_fast_path` :159 first, then a 64-entry AST cache :163-193, then `interpreter.execute(program)` :194. The engine is an AST interpreter; there is no bytecode in `src/lib/nogc_sync_mut/js/`. | JS perf roadmap steps 6 (slot resolution) and 7 (register bytecode), not started. | L4 |
| JS example shortcuts | TRUE and larger than the row suggests. `runtime.spl:332-571` holds 109 `if script ==` lines (152 exact comparisons). 15 lines (:540-568) are TextEncoder, TextDecoder and `WebAssembly.validate`; most of the rest return fixed answers for Node `process` / `os` / `fs` / `events` expressions. | Nobody. | L2 |
| Browser WASM path | TRUE on release (`js/engine/interpreter_native.spl`: `payloadHex` :6517, per-call re-parse :6745, linear memory search :6804, bytes stored as JS properties `runtimeMemoryByte{address}` :5190). | #13319 replaces it with a decode-once engine in `src/lib/nogc_sync_mut/js/wasm/`; the hex walker remains only for modules the engine declines (more than one function import, or any table / memory / global import); #13325 narrows that to table and memory imports. #13319 claims about 580 to 10-28 ns per op and states the 2x target is not met. | L5 |
| SS VM | TRUE. `src/lib/gc_async_mut/gpu/browser_engine/script/simple_script_vm.spl`: `SimpleScriptVal` :50, `SimpleScriptFn.body_lines: [text]` :125, expression and statement plan caches :176, :196. | #13335 steps 1-10, TODO 586 and 587. | L6 |
| SS event setup | TRUE. `vm.install_document(self.current_dom, false)` at `src/lib/gc_async_mut/web/browser_session_runtime.spl:2649` (before `dispatch_event`) and `browser_session_loading.spl:627`. The body (`simple_script_vm.spl:1323`) always walks the tree (`_ss_max_node_id`) and always resets `id_to_node_id`, `nid_to_node`, `node_cache_valid`. | Nobody. #13335 does not mention `install_document`. | L3 |
| DOM attributes | TRUE. `browser_engine/dom.spl:407` `BeDomNode`: masks and hot slots, bounded `attr_keys` / `attr_vals`, `attributes: Dict<text,text>` overflow. | Nobody (no change needed until section 9 arrives). | L3 |
| DOM ID access | TRUE. Native `browser_engine/dom_identity_index.spl:71` `DomIdentityIndex`. The JS shim `src/lib/gc_async_mut/gpu/browser_js_host.spl` keeps `document.__simple_by_id` :59, `__simple_is_connected` :54 and `__simple_find_id_walk` :53. | Nobody. | L3 |
| JS events | TRUE. Buckets `dom_listener_indices_by_target_event` (`browser_session.spl:819`), tombstones :1697-1730, `dispatch_active` and `once` (`browser_session_runtime.spl:1011-1019`). SS scans its own `self.listeners` per path node (`simple_script_vm.spl:3169-3171`). | #13335 names the duplication (VM lines 3113-3189 vs `event_api.spl`) but assigns no step. | L3 |
| Structural mutation heuristic | TRUE. `browser_session_runtime.spl:1658` (in `eval_agent_script`) and `browser_session_loading.spl:663` (in `_execute_agent_script`): `script.contains("drag") or script.contains("set_html") or script.contains("append_html")`. | Nobody. | L3 |
| Node storage | TRUE. `src/compiler/00.common/data/attribute_schema_v1.spl:64` `AttributeStoreV1<T>`; pointer placements fail fast (:10-12). It is compiler data and has no DOM consumer. | Nobody. | L3, after section 9 |
| Existing benchmark | NOT LOCATED. Reference [R11] is in section 22, not yet received. No file at the release tip matches "three samples, wall clock, weak JS output check, no WASM case" exactly. Candidates: `scripts/check/check-simple-web-engine2d-js-bitmap-evidence.shs` (`TRIALS=3`, node runtime), `test/05_perf/web/web_script_engines_perf_spec.spl` (wall-clock bounds, no Chrome), `test/05_perf/web_render_chrome/chrome_vs_simple_spec.spl` (30 samples, render). | Nobody. The row's consequence holds for all three: none is a JS / WASM comparative oracle. | L2 |
| Legacy SS execution | TRUE. `browser_engine/script/script_runner.spl`: `run_script` :470 returns `SIMPLE_SCRIPT_HOST_DENIED`, `run_script_file` :480 denies without reading host paths. | #13344 keeps and extends fail-closed behaviour. | L6 |

## R.3 Decisions D01 to D14

| ID | State today | Covered by | Conflict or gap |
|---|---|---|---|
| D01 | Not shared. Three independent stacks: SS text-level VM, JS AST interpreter, WASM interpreter. The only shared piece on release is the Simple tiered manager, which no web path calls. | #13335 (shared components S1-S6), JS roadmap "shared: budget policy, pump, compiling backend". | No lane owns the shared IR entry, code publication or profile contracts (L10). |
| D02 | JS and WASM keep their own semantics on release. An unused line-level `js_transpiler.spl` (JS text to Simple text) exists with no production caller (reported by #13335). | JS roadmap, WASM roadmap; #13335 section 1 at `33f7ce08251` already states JS reaches the native tier "never by generating Simple source text (consolidated design D02)". | No conflict at the current PR heads (R.4 a). `js_transpiler.spl` must not become a web path. |
| D03 | Interpreter only for all three guest languages. No guest AOT, no guest JIT. | WASM roadmap phase 4 and JS roadmap step 8 plan native tiers, both blocked on an in-process JIT entry for library code. | The mode matrix, composition names and "unsupported is reported" (5.1, 5.2) have no owner. Held for sections 15 and 19. |
| D04 | SS runs in `SimpleScriptDomVm`, a separate text-level evaluator. | #13335, #13344, seed sandbox lane; retirement is TODO 587. | Consistent. The seed sandbox lane, which gates everything, has no commits. |
| D05 | Simple `text` is UTF-8. JS strings are `JsValue.String(v: text)`; `.length` is `str_val.len()` (`js/engine/interpreter_eval_member.spl:408`) and `charCodeAt` is `str_val[idx].char_code_at(0)`. ADR-005 defines `len()` and `s[i]` as code points; the search pass reports that the C runtime's `rt_string_len` returns the byte length and `rt_string_char_at` one byte (`src/runtime/runtime_native.c`), so which unit a JS string reports depends on the provider and is unverified. In neither case is it UTF-16 code units, and there is no type that can hold a lone surrogate. | Nobody. #13335 does not mention UTF-8. | R.4 b; the provider disagreement is an L9 item. |
| D06 | TextEncoder / TextDecoder answers on release come partly from exact-source shortcuts. | Nobody. | L2 then L9. Held for section 8. |
| D07 | Hybrid `BeDomNode` storage and `DomIdentityIndex` exist; `AttributeStoreV1` is compiler-only. | Nobody. | L3. Held for section 9 beyond the three 2.1 fixes. |
| D08 | Three DOM binding surfaces with no shared code (counted in #13335). | #13335 S2 `dom_capability`, TODO 586. | Generated bindings and incremental mutation records have no owner. |
| D09 | Not established. An open PR touches the seed JIT for GUI callers (package-sibling import resolution, fail-closed vtable field loads); whether trusted callbacks are typed compiled calls end to end was not checked. | #13332 (open PR). | Page-visible exported endpoints have no owner. Held for section 11. |
| D10 | Release: no capability model for compiled page code. Open PR: `script_trust` and `execution_budget`. Planned only: the JIT import allow-list. | #13344 (open PR), TODO 582. | Today the seed resolves JIT imports through `dlsym(RTLD_DEFAULT)` (#13335 2.2): compiled page code would hold ambient authority. Owner decision 3 in R.5 already forbids that path until 581-583 are deployed. Held for section 12 beyond this. |
| D11 | Release: no explicit cross-runtime lifetime contract. Open PR: JS call frames released when no closure kept them. | #13347, #13341 (open PRs). | #13341 reports payload cycles never reclaimed and `gc_collect` a stub; #13347 reports unexplained RSS growth (TODO 571). Held for section 13. |
| D12 | Loader and JIT share no optimization service. | #13351 is local tuning only. | L10. |
| D13 | Not verified by anyone. | Nobody. | Needs an executable check that an ordinary Simple / SDN compile and a GUI app with no web import initialize no web provider (L10 acceptance). |
| D14 | Violated on release by the 109 exact-source lines and by the absence of a comparative oracle. | Nobody. | L2 goes first: every later number depends on it. |

## R.4 Conflicts and proposed resolutions (owner to confirm)

**(a) IR service vs the source entry `rt_jit_compile_source`.**
The owner text binds this in three places: D02 (JS and WASM are not translated
through ad hoc Simple source text), section 2.1 "Native boundary" and 6.1
(replace the browser-facing source recompilation boundary with validated IR and
typed entry descriptors), and 6.3 (no source replay for callbacks). D04 says SS
uses the normal frontend.

Proposed resolution:

1. SS may use the source entry as its first compiled step. SS is Simple, the
   text handed to the JIT is the page author's own module, not text regenerated
   from another representation, and the normal frontend is exactly what D04
   asks for. Conditions: the sandbox rows 581, 582, 583 (owner decision 3) and,
   proposed here, 588 and 589 (R.7 item 8) are in the
   deployed seed (owner decision 3, R.5); a module is compiled once and its
   functions and callbacks are entered through typed entry ids, never by
   compiling or evaluating source per event (6.3); the entry is not described
   as the shared service.
2. JS and WASM never emit Simple source. #13335 at `33f7ce08251` already says
   so in its section 1 ("an IR-based compile service with typed call
   descriptors and guard exits (TODO 584), never by generating Simple source
   text"), so the page-script design and the owner text agree. JS roadmap
   step 8 and WASM roadmap phase 4 target the IR entry (TODO 584) only. Both
   are therefore blocked on L10, not on the seed sandbox. The unused
   `js_transpiler.spl` is not a route.
3. TODO 584 is widened from "IR-level JIT entry with guard exits for the JS
   tier" to the 6.1 service (register, plan, compile, publish, invalidate,
   retire) with typed call descriptors, and SS moves onto it once it exists so
   that the source entry stops being a web boundary at all.
4. The existing "specialized source replacement" of the hotspot provider
   (`JitHotspotSpecializationProvider`, REQ-OPJH-011/012) stays for ordinary
   Simple but is not a web mechanism, and its source-scan facts may suggest
   candidates only (6.1).

**(b) D05 UTF-8 plus a code-unit compatibility type vs "text slice units are bytes".**
These do not contradict. The standing owner decision (2026-11-13, ADR-005
"Staging", recorded in `doc/00_llm_process/feature_expert/text_i18n/skill.md`)
is: `substring(a, b)`, `slice(a, b)`, `index_of` / `find` / `rfind` take BYTE
offsets; `len()`, `s[i]` and `s[a:b]` are code points. That is a rule about
Simple `text`, which D05 keeps as validated UTF-8, and SS inherits it unchanged
because page Simple is exactly Simple.

The real seam is the JS / DOM boundary, where indices are UTF-16 code units and
strings may hold lone surrogates. Proposed resolution:

1. Simple and SS: no change. Bytes for the offset APIs, code points for
   `len()` and indexing.
2. JS: a distinct `JsString` compatibility type (final name to the JS owner)
   that answers `length`, `charCodeAt`, `slice`, `substring` and `indexOf` in
   code units and can hold a lone surrogate. Storage is UTF-8 `text` plus an
   "all ASCII" fact when the content allows it (code units, code points and
   bytes then coincide, so no index table is needed), and a code-unit array
   only for strings that are not well-formed UTF-16 or that are being indexed
   beyond ASCII. Conversion to `text` happens only at a host boundary and is
   lossy for lone surrogates in the way the specific Web API specifies.
3. DOM strings exposed to SS are `text`; exposed to JS they are `JsString`
   views. The DOM owner stores `text`.
4. A byte offset that falls inside a code point is a Simple-side question that
   D05 ("validated UTF-8") makes sharper. It needs an owner decision (R.7).

**(c) JS keeps its own bytecode tier vs section 4.1 "JS semantic IR to shared low-level IR".**
Not a conflict. The paragraph under the 4.1 diagram says languages need not
share bytecode, value representation or baseline compiler and that JS can
retain dedicated semantic operations. JS roadmap steps 6 and 7 are the "numeric
slots and compact instructions" that the 2.1 "JS general path" row asks for.
Two constraints follow from 4.2 and 4.3 and are added to the JS lane:

1. The bytecode is the JS semantic IR of the diagram: every function and
   feedback site gets a stable numeric id, and effects that the shared IR must
   see (may allocate, may throw, may re-enter, may mutate DOM) are explicit on
   the instruction, so lowering to the shared IR is a translation and not a
   re-analysis of source.
2. The roadmap line "Execution tier (steps 6 and 7) not shared" stands for the
   dispatch loop only. Hotness counters, the compile budget and the code cache
   are the shared service's (4.2: language providers do not duplicate common
   profiling or code caches).

The JS roadmap's step 8 (JS bytecode to Simple MIR to Cranelift with number
and shape guards) and #13335 section 1 (IR entry, TODO 584) describe the same
route; the roadmap should name TODO 584 and lane L10 as its dependency.

**(d) Section 2.1 items nobody owns.**
SS `install_document` per turn, DOM ID wrappers bypassing the native identity
index, the `drag` / `set_html` / `append_html` source-text heuristic, the JS
exact-source shortcuts and the missing benchmark oracle have no lane today.
They are assigned in R.6 to L3 (first three) and L2 (last two).

**(e) Found while reconciling.**

- The seed JIT sandbox lane has no commits. Owner decision 3 makes it the gate
  for every compiled page tier, so it is the critical path for D04.
- "Step 6 pump approved" (R.5) and the plan's own owner decision async-D1
  ("step 2's GC-payload survival check still gates steps 3, 5, 6 and 7") point
  in different directions while #13341 reports the gate NOT passed. Step 6
  (`pump_script_turn`) imports no `async_host` and carries no GC payload across
  a worker hop, so the gate's reason does not reach it. Proposed reading: the
  approval lifts the gate for step 6 only; steps 3, 5 and 7 stay held. Needs
  confirmation (R.7).
- TODO ids collide: the open PRs of the JS perf, WASM, JS async and JS
  libraries lanes each number new rows from 527, and `todo_db.sdn` on release
  ends at 526. The reserved ranges in R.5 are the fix; each PR renumbers
  before it lands.
- #13335 says "PR #13312 is open"; it has merged.
- ADR-002 (`doc/04_architecture/adr/ADR-002-canonical-browser-engine.md`)
  records "No JS dependency. V3 explicitly does not run JavaScript" for the
  canonical engine. Today `BrowserSession` owns a `JsRuntime`, and this program
  optimizes JS execution. The owner text says accepted architecture decisions
  stay authoritative unless changed explicitly (1.1), and does not mention
  ADR-002. Whether that line is scoped to the V3 renderer milestone or needs an
  explicit amendment is an owner decision (R.7 item 9).
- ADR-005 (`s[i]` yields a code point; `len()` counts code points;
  `byte_len()` counts bytes) is consistent with R.4 b. The reported C runtime
  behaviour of `rt_string_len` (bytes) is not, and is an L9 item to verify.

## R.5 Owner decisions already taken (2026-12-01 unless dated)

From #13335 section 8:

1. Seed changes and a seed redeploy are approved.
2. Page Simple is exactly Simple: the JS spellings (`null`, `undefined`, `===`,
   `&&`, `!`, JS truthiness, mixed-type `==`) are dropped, no compatibility mode.
3. No compiled page tier before the seed sandbox (TODO 581-583 in the deployed
   seed), trusted bundles included.
4. Hosted first; baremetal keeps the interpreter fallback (TODO 585).
5. The 0.9 s runaway bound of the transitional SS VM is accepted for now.

From the async unification plan:

6. async-D1: GC mirror shims that re-export no-GC modules are the sanctioned
   reuse form. async-D2: tier-explicit imports. async-D3: GC `message_transfer`
   returns `out_of_memory`. async-D4: renames async-R1 to async-R6 approved.
   async-D5, async-D6: plan defaults.
Recorded in repository documents elsewhere:

7. Text slice units are bytes (2026-11-13, ADR-005 "Staging"; exact rule in
   R.4 b).

Relayed by the program coordinator on 2026-12-01 and not yet recorded in any
other repository document (this list is their first record; correct it here if
it is wrong):

8. Step 6 of the async plan, the single `pump_script_turn` browser pump, is
   approved (see R.4 e for the tension with the plan's own gate).
9. Script-originated event dispatch is an interpreter-side walk over the single
   host listener table (no second listener store per language).
10. Reserved TODO id ranges per lane: JS perf 527-530 and 571-572; SS on web
    581-589; WASM 590-594; JS libraries 600-607; JS async 610-614; web hot path
    620 and up; UTF-8 and text 640 and up; hotspot / IR service 660 and up.
    Evidence integrity (L2) has no range yet (R.7 item 6).

## R.6 Lane map (provisional until section 18 arrives)

Order is dependency order. L1 to L3 start now and in parallel; L2 is first in
priority because it defines what counts as evidence for everything after it.
"Evidence" is the D14 bar for calling the lane's item done: it must be an
executed result that names the producer binary (`readlink -f bin/simple`, size,
mtime) and the execution path.

| Lane | Existing or new | Takes | Depends on | Acceptance evidence (D14) |
|---|---|---|---|---|
| L0 Source of truth | this PR, then each doc's own PR | This document; pointers from the page-script design, the JS and WASM roadmaps (in #13335, #13313 / #13347, #13319, or right after they land) and from the `js_async` and `wasm_engine` wiki skills (#13322 / #13336, #13319); TODO renumbering to the reserved ranges; append owner parts 2+. | none | Each of the three documents names this one as read-first and marks the superseded lines (#13335 JS-emits-Simple-source; JS roadmap step 8 and WASM phase 4 wording). `todo_db.sdn` has no duplicate id. |
| L1 Seed JIT sandbox | existing, local-only, no commits | TODO 582 import allow-list, 583 fuel / deadline / memory, 588 traps, 589 type check on the JIT entry, 581 text / handle / callback marshalling; seed redeploy. | none | Specs run on the deployed seed, each with a hostile input that fails before the fix: a source naming a non-allow-listed `rt_` symbol is rejected at compile; an infinite loop returns a budget error within the stated bound and the host continues; divide by zero and stack overflow return a trap and the host process survives; ill-typed source is rejected; a text and a callback round-trip with runtime-computed values. Plus proof that native code was entered (not the interpreter fallback). |
| L2 Evidence integrity | NEW (no id range reserved; proposed 680 and up, R.7 item 6) | (i) Remove or fence the exact-source shortcuts in `runtime.spl:332-571`, starting with the 15 TextEncoder / TextDecoder / `WebAssembly.validate` lines; each removed line is replaced by the general path or by a failing-then-passing spec. (ii) A comparative harness skeleton: same JS source and same WASM bytes on both sides, producer identity, execution path, per-domain timing (3.1). Suite contents wait for section 16. | none | (i) For every API whose shortcut is removed: a spec with runtime-computed input and at least two source spellings that no literal comparison matches, red before and green after; a count of `script ==` lines before and after. (ii) The harness refuses to report a ratio when the two sides' outputs differ or the producer is not identified; a deliberately wrong-output fixture proves the refusal. |
| L3 Web hot path | existing, local-only, no commits (ids 620+) | `install_document` out of unchanged event turns; JS `getElementById` wrappers routed to `DomIdentityIndex` with incremental maintenance; `force_structural` source-text check replaced by real mutation effects; SS listener scans folded into the host listener table (owner decision 8). | L2 (ii) for timing claims only | Counters, not timings, as the primary evidence: tree-walk count and cache-reset count per event turn on an unchanged document is 0; by-ID lookups reach the native index (hit counter) and the interpreted walk count is 0; a script that contains the word `drag` and mutates nothing publishes no structural change, and a script that mutates structure without those words does; existing event specs (capture, `once`, removal during dispatch) unchanged. |
| L4 JS execution | existing (#13313, #13346, #13347; ids 527-530, 571-572) | Land steps 2, 3, 5; then step 4, step 6 (slot resolution), step 7 (bytecode) under the R.4 c constraints. Step 8 moves to L10. | L2 for any Chrome ratio | Same-source comparison through the L2 harness; a spec that proves the bytecode loop executed the function (executed-instruction counter), not the AST walker; the conformance suites of L7 and L8 unchanged. |
| L5 WASM | existing (#13319, #13325; ids 590-594) | Land the decode-once engine; table and memory imports so the hex walker has no remaining caller, then delete it; roadmap phases 2, 3, 5. Phase 4 moves to L10. | L2 for any Chrome ratio | Same-bytes comparison; a counter proving decode ran once per module; a spec per trap kind; zero calls into the legacy evaluator across the wasm specs before it is deleted. |
| L6 SS on web | existing (#13335, #13344; ids 581-589) | Steps 1-10 of the page-script design under R.4 a item 1; TODO 586 (shared `dom_capability`), 587 (delete `SimpleScriptDomVm`), 585 (baremetal fallback). | L1 for any compiled path; L3 for events | Parity suite green on the interpreter path first; compiled path shows entered-code proof and the L1 hostile-input specs through the page entry; SS compared with ordinary Simple on the same source (3.2). |
| L7 JS async and pump | existing (#13322, #13336; ids 610-614; async plan steps) | Land the Promise queue and async/await; async plan step 6 `pump_script_turn` (one pump, one clock) if R.7 item 5 is confirmed. | R.7 item 5 | Ordering specs across JS and SS callbacks in one turn; no second scheduler (2.2). |
| L8 JS libraries | existing (#13317, #13327; ids 600-607) | Land; keep the library suite as the regression oracle for L4. | none | Library suite results reported with the producer binary. |
| L9 Text and encoding | NEW (ids 640+) | `JsString` compatibility type (R.4 b); real TextEncoder / TextDecoder on it (with L2 i); encoding only at boundaries (D06). Detailed scope waits for section 8. | L2 (i); R.7 items 2, 3 | Specs with astral characters and lone surrogates for `length`, `charCodeAt`, `slice`, round-trip through the DOM; byte-exact encoder output for runtime-built inputs; no transcoding of a WASM module or a binary body (byte-identity check). |
| L10 Shared execution service | NEW (ids 660+; absorbs TODO 584) | The 6.1 operations behind an IR entry with typed call descriptors; code publication and retirement (5.4); profile contract (6.2); then JS step 8 and WASM phase 4 as its first two guest clients; honest tier naming in `TieredJitManager`; the D13 "no web initialization" check. | Self-hosted binary able to host the JIT for library code (TODO 585, and the blocker both roadmaps cite); R.7 item 1 | A guest function compiled from IR, published, entered (entry counter in generated code), invalidated and retired, with the interpreter path still valid after a forced compile failure; no "Tier 2" wording until an optimizing compile is entered. |
| L11 Bridge, authority, lifetime, platforms | NOT dispatched | Sections 11 to 15. | Owner parts 2+ | To be written when the sections arrive. |

## R.7 Owner decisions needed

1. Confirm R.4 a: SS may use the sandboxed source entry as its first compiled
   step; JS and WASM may not emit Simple source and wait for the IR entry; TODO
   584 becomes the shared 6.1 service.
2. Confirm R.4 b: `JsString` as the D05 compatibility type with UTF-8-plus-ASCII
   fast path; DOM stores `text`.
3. What a Simple byte-offset `slice` / `substring` yields when an offset falls
   inside a code point, now that `text` is "validated UTF-8": error, trap, or
   round to a boundary.
4. Confirm R.4 c: JS keeps its bytecode as its semantic IR, but counters, budget
   and code cache are the shared service's.
5. Does "step 6 pump approved" lift the async plan's step 2 gate for step 6
   only (proposed), while steps 3, 5 and 7 stay held?
6. L2 (i): may the Node `process` / `os` / `fs` / `events` exact-source
   shortcuts be deleted outright from the browser `eval` path, or must some
   embedder keep them behind an explicit non-browser host flag? Also: a TODO id
   range for L2 (proposed 680 and up).
7. Who owns L10, and is it allowed to start before the self-hosted binary can
   host a JIT (design and interpreter-side contracts first), or is it held?
8. Is the seed JIT sandbox lane (no commits yet) staffed? Every compiled page
   path waits on it. Owner decision 3 names TODO 581-583 as the gate; this
   appendix proposes adding 588 (traps kill the host) and 589 (the JIT entry
   skips the type checker) to that gate. Confirm or reject.
9. ADR-002 "V3 explicitly does not run JavaScript": scoped to the V3 renderer
   milestone, or to be amended explicitly by this program (R.4 e)?
