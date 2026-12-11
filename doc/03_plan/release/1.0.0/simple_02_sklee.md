# 2. SKLEE — bounded symbolic execution for Simple MIR

**Final implementation design and acceptance plan · 10 December 2026.** Intended owners are the MIR/interpreter, verification, sspec, and Spy maintainers. All SKLEE commands, artifact fields, and tests below are proposals. This report records a source review. It proposes implementation work and acceptance criteria. The worked scalar oracle was evaluated separately as documented below.

## Decision and first deliverable

Build SKLEE as a lazily loaded Spy analysis provider that consumes an immutable, typed MIR function graph produced by the normal Simple frontend. A solver explores feasible inputs, and the ordinary interpreter replays a concrete witness. An LLVM-free native backend replays the same witness once it supports the fixture. Every SKLEE invocation uses the Spy session, capability, selection, progress, cancellation, finding and replay contracts in Report 0. A local batch invocation may use an in-process Spy coordinator without a running debugger daemon. The optional standalone command is a thin forwarding alias. The solver runs outside the production application and ordinary compilation.

The first milestone is a pure integer function whose valid input domain contains one failing boundary case. The first cross-project milestone allocates a pool slot, releases it, reuses the slot, and attempts a read through the old handle. SKLEE should produce the action sequence and scalar input, the checked interpreter should reproduce the generation failure, and Spy should link both results to the offending source operation. A subsequent native checked replay qualifies the backend for that fixture. Native codegen and GPU support are independent of the first SKLEE milestone.

## Baseline and reuse

Source baseline is `ormastes/simple` release/1.0.0 at `f1b186e19b00`. The inspected interfaces establish the following starting points.

| Existing owner | What to reuse |
|---|---|
| [MIR public surface](https://github.com/ormastes/simple/blob/f1b186e19b00926296f5219d96c304495b2c8d06/src/compiler/50.mir/__init__.spl) | Canonical types, functions, blocks, instructions, terminators, places, projections, contract types and serialization. Add a versioned analysis view of the accepted subset. Test the chosen serializer’s coverage before allowing serialized modules as inputs. |
| [MIR interpreter](https://github.com/ormastes/simple/blob/f1b186e19b00926296f5219d96c304495b2c8d06/src/compiler/95.interp/mir_interpreter.spl) and [runtime bridge](https://github.com/ormastes/simple/blob/f1b186e19b00926296f5219d96c304495b2c8d06/src/compiler/95.interp/mir_interp_runtime.spl) | Concrete execution, strict-interpreter mode, source/runtime/foreign call origins and existing SIMD integration. The runtime bridge can perform external operations. Keep symbolic execution behind a separate, explicit model registry. |
| [Spy CLI](https://github.com/ormastes/simple/blob/f1b186e19b00926296f5219d96c304495b2c8d06/src/app/spy/main.spl) | Profile decoder, event-loss reporting and profile/memory correlation. Deliver SKLEE records through the Report 0 versioned extension; retain existing 96-byte trace decoding. |
| [SimpleOS formal prerequisites](https://github.com/ormastes/simple/blob/f1b186e19b00926296f5219d96c304495b2c8d06/scripts/setup/setup-simpleos-formal-env.shs) | The project already names Z3 and Boolector for a hardware verification flow. This is evidence of solver tooling familiarity. A MIR path executor, a typed SMT encoder, and an sspec replay adapter still require qualification. |

No end-to-end Simple MIR symbolic runner was established by this inspection. In milestone 2A, inventory existing solvers, diagnostic IDs, replay codecs, test discovery and MIR visitors at the implementation revision before assigning new owners. Reuse any qualified component found there.

**Why a separate native design?** KLEE executes LLVM bitcode. KLEE 3.3 (15 October 2026) recommends LLVM 18 and added full support for LLVM 17–19. It needed changes for the LLVM pass manager, new intrinsics and the UBSan function-type handler ABI. SKLEE instead binds to the versioned Simple MIR semantics. An optional pinned KLEE 3.3/Clang 18/LLVM 18 job can cross-check hand-matched, defined-behavior scalar kernels. KLEE’s concrete test input output is a useful precedent for the witness format. The Simple feature’s build and release gates run with LLVM absent. [KLEE 3.3 release notes](https://github.com/klee/klee/releases/tag/v3.3) · [KLEE test-case tools](https://klee-se.org/docs/tools/)

## Components and dependency direction

| Owner | Input → output | Boundary |
|---|---|---|
| MIR and sspec adapters | Entry symbol, compile snapshot, existing sspec fixture and a test-only symbolic input schema → target layout, canonical control-flow graph, assumptions, typed operations and site map | Reuse Simple declaration attributes, contracts, assert and assume statements, and SSpec. Reject missing type/width, invalid contracts and incompatible MIR versions at admission. Collect symbolic parameters, bounded buffers and action alphabets in the test harness. |
| SKLEE executor | Analysis graph + initial state → feasible transitions, terminal paths, witnesses and incomplete-path records | Share pure opcode semantics and the property/site catalog with Report 1. Keep symbolic state and scheduling out of the concrete interpreter's fast path. |
| SMT adapter | Typed Boolean, fixed-width bit-vector and byte-array expressions → satisfiability, model or diagnostic | Use Z3 via a versioned SMT-LIB 2 subprocess first. Advertise supported theories. Start with per-worker contexts and deterministic query IDs. A second adapter can be qualified independently. |
| Replay and sspec | Witness + pinned inputs → concrete outcome, coverage and an optional durable regression case | Use the ordinary sspec runner and target profile. Store fixtures as test artifacts. Promotion into source control is a separate developer action. |
| Spy bridge | SKLEE run updates and replay observations → the Report 0 typed result and site navigation | Write to the separate versioned findings/witness stream. Carry typed MIR origin and actual build/module/site identity, provider capability and scope, runtime activation epoch when applicable, run ID, typed result and optional witness reference. Offline analysis carries its own analysis ID and an absent runtime epoch. Store expressions and complete witnesses outside the 96-byte V1 trace stream. |

## Simple-native source and script interface

**Use Spy as the SKLEE front door from the first milestone.** SKLEE is a provider of bounded semantic analysis with a typed input/result contract. Spy owns the analysis session, scope and control. The MIR worker owns symbolic state and solver queries. Existing debug broker sessions are reused for concrete replays and supported checkpoint capture. Do not synthesize a symbolic state from function-entry events; an analysis-only session can exist without a running target process, and uses an analysis ID rather than a fabricated runtime epoch.

### Existing grammar and infrastructure

| Existing evidence at the pinned revision | Reuse for SKLEE |
|---|---|
| [Seed parser assert/assume/admit](https://github.com/ormastes/simple/blob/f1b186e19b00926296f5219d96c304495b2c8d06/src/compiler_rust/parser/src/stmt_parsing/assert.rs) accepts statements with optional messages. | Reuse existing assert and assume AST nodes. Verify self-host parser, HIR and MIR lowering preserve their distinct meaning before qualifying the syntax. |
| [Ghost verification example](https://github.com/ormastes/simple/blob/f1b186e19b00926296f5219d96c304495b2c8d06/examples/02_language_features/lean_verification/ghost_spec.spl) uses @ghost, @verify, in: and out(ret):. [MIR contract owner](https://github.com/ormastes/simple/blob/f1b186e19b00926296f5219d96c304495b2c8d06/src/compiler/50.mir/mir_contract.spl) carries contract context. | Entry preconditions constrain the declared harness domain. Callee preconditions remain obligations; postconditions and invariants are checked. Preserve existing Lean verification semantics. |
| [Tag system research](https://github.com/ormastes/simple/blob/f1b186e19b00926296f5219d96c304495b2c8d06/doc/01_research/language/design_patterns/tag_system_refactoring_research.md) describes existing @ decorators and test attributes. [Attribute example](https://github.com/ormastes/simple/blob/f1b186e19b00926296f5219d96c304495b2c8d06/examples/02_language_features/syntax/attribute_syntax.spl) demonstrates @tag and @timeout and notes parser work. | Start with an external profile and existing test discovery. Add a single optional @sklee declaration attribute through the canonical tag registry once both frontends support it. No separate lexer keywords or new KLEE-style scripting language. |
| [AspectParamsV1](https://github.com/ormastes/simple/blob/f1b186e19b00926296f5219d96c304495b2c8d06/src/lib/common/plugin/aspect_params.spl) and [observer configuration](https://github.com/ormastes/simple/blob/f1b186e19b00926296f5219d96c304495b2c8d06/src/lib/common/trace/observer_aspect_config_v1.spl) support versioned extensions with typed SDN validation. | Reuse this extension pattern for a proposed simple.spy/sklee-v1 analysis request with a bounded schema. Keep analysis options separate from code-emission policy. |
| [Property runner](https://github.com/ormastes/simple/blob/f1b186e19b00926296f5219d96c304495b2c8d06/src/compiler_rust/lib/std/src/spec/property/runner.spl) has seeded generation and shrinking. | Reuse compatible SSpec fixture, seed and replay infrastructure after qualifying it. Random testing and complete bounded symbolic analysis retain distinct statuses. |

### KLEE operation mapping

| KLEE concept | Simple proposal |
|---|---|
| klee_make_symbolic | Spy profile selects typed entry parameters and optional bounded fixture inputs. No pointer/size intrinsic necessary for ordinary Simple functions. |
| klee_assume | Existing assume condition in an analysis harness, or existing in: contract on the selected entry. Check side effects and retain the source site. |
| klee_assert | Existing assert condition and out(ret): contracts. SSpec expect is a concrete replay oracle and can have an explicitly modeled pure assertion subset. |
| klee_range | Typed finite input domain declared in the external profile, intersected with harness assumptions. Scalar widths and signedness come from the actual signature. |
| klee_prefer_cex | Optional witness presentation preference in the profile, with no change to feasibility. Defer to after scalar qualification. |
| klee_get_value / klee_is_symbolic | Keep optional diagnostic queries in the analysis provider API. Do not introduce production-language dependence on solver state. |
| klee_open_merge / klee_close_merge | Defer until the engine supports and qualifies merging. An optional profile-level strategy can then select eligible regions. |

Reference: [KLEE intrinsics](https://klee-se.org/docs/intrinsics/).

### First fixture, from source to reproduced failure

The scalar milestone ships one end-to-end fixture named `bucket_boundary`. Its entry precondition admits ten inputs. Its arithmetic fits into an unsigned byte for every admitted input. The postcondition fails exactly once. The optional tag selects the same external profile that an unmodified function can use through Spy.

```simple
@sklee("bucket-small")
fn bucket_boundary(x: u8) -> u8:
    in: x <= 9
    out(ret): ret <= 10
    if x >= 8:
        return x + 2
    return x
```

**Scoped analysis profile.** Register a distinct extension `simple.spy/sklee-v1`, major 1. The following is the proposed V1 document for `bucket-small.sdn`. Use the same strict SDN intake and schema-hash check already used by the observer. Give SKLEE its own descriptor, schema hash and root key. Adding SKLEE fields to the existing `trace:` schema would break existing readers. Pin the actual MIR identity, data layout and source-site map during admission. [Observer strict SDN fixtures](https://github.com/ormastes/simple/blob/f1b186e19b00926296f5219d96c304495b2c8d06/test/01_unit/lib/common/trace/observer_config_v1_spec.spl)

```text
sklee:
    schema: 1
    name: bucket-small
    entry: fixture.bucket_boundary
    symbolic:
        x: ["0", "9"]
    properties: [postcondition]
    max_steps_per_path: 100
    max_live_states: 4
    max_call_frames: 1
    max_query_ms: 1000
    max_run_ms: 5000
    replay_required: [mir]
    replay_optional: [native]
```

V1 requires exactly the fields shown. The root contains one object. Reject unknown keys, duplicates, nonpositive limits and type coercions. The entry is a qualified symbol (maximum 512 UTF-8 bytes), and the name is a nonempty ASCII profile ID (maximum 128 bytes). Limit the source to 16 KiB, nesting to eight levels and total symbolic bindings to 64. The scalar pilot accepts signed and unsigned integer parameters whose widths the executor advertises. For each symbolic name require exactly two canonical base-10 strings denoting inclusive bounds (`0` or optional minus plus nonzero leading digit and remaining digits, no negative zero). Parse to arbitrary precision first, check against the actual declared type, and reject reversed bounds. Other parameters must have concrete values in the sealed sspec fixture. Reject duplicate, missing or unknown bindings. Bounds in text allow exact full-range unsigned 64-bit values. The pure pilot models no host effects.

`properties` is a nonempty set selected from `assertion`, `postcondition`, and `callee_precondition`; retain mandatory evaluation failures from the existing language profile regardless of selection. Both replay arrays contain distinct members of `mir` or `native`, and must be disjoint. Scalar qualification requires MIR replay. All five explicit limits are positive SDN integers up to 2^63−1, with per-query time no greater than total run time; the provider checks its advertised operational ceilings before admission. Fixed provider limits such as worker RSS and pending-state bytes belong to the effective request receipt. A proposal adding buffer/action domains must version or extend this schema with tested compatibility. Store the canonical resolved request digest and all effective limits for replay and comparison.

Resolve external profile → typed request first. The optional declaration tag supplies a profile name when selection omits one. An explicitly named profile overrides a tag default and the effective selection records both origins. Conflicting profiles at the same priority or a source/profile type mismatch return a configuration diagnostic. CLI, SHS and SSpec may narrow the fixture scope under the declared profile. Any change in the effective input domain or properties produces a new digest visible in the result.

**MIR execution.** At the branch, visit `x ∈ [0,7]` and `x ∈ [8,9]`. The first branch returns `x`, satisfying the postcondition for all eight inputs. The second computes `x+2`; input 8 returns 10, and input 9 returns 11. Count two branch arms and three feasible terminal outcome classes. Preserve the source postcondition origin for both return paths, including distinct concrete site IDs if the lowering duplicates the check.

**Executable solver query.** The encoder can submit the following SMT-LIB 2 fixture to an engine with QF_BV support. It queries the failing side of both branch arms and excludes the SAT witness to check uniqueness. The add uses modular SMT arithmetic; the declared domain makes overflow impossible in this fixture. The general encoder must establish any required overflow obligation separately.

```smt2
(set-logic QF_BV)
(set-option :produce-models true)
(declare-fun x () (_ BitVec 8))
(assert (bvule x #x09))
(define-fun high () Bool (bvuge x #x08))
(define-fun result () (_ BitVec 8) (ite high (bvadd x #x02) x))
(push 1)
(assert (not high))
(assert (bvugt result #x0a))
(check-sat)
(pop 1)
(push 1)
(assert high)
(assert (bvugt result #x0a))
(check-sat)
(get-value (x result))
(assert (distinct x #x09))
(check-sat)
(pop 1)
```

Expected answers in order are `unsat`, `sat` with `x=#x09` and `result=#x0b`, and `unsat`. The engine also checks feasibility of the satisfying sides before closing the frontier. Changing the postcondition to `ret <= 11` yields an empty violation set for this domain.

**Reference check performed.** Evaluated the exact query above with Z3 4.13.3.0 using its SMT-LIB evaluator. Independently enumerated all 256 byte values, applied the 0–9 entry condition and evaluated the concrete arithmetic. Both returned the unique failing input 9 and result 11. The reference enumeration also verified zero violations with the relaxed bound 11. These checks validate the example; the proposed SKLEE, sspec and native paths still require implementation.

**Witness and replay.** A persisted witness binds the actual build and source-site identities and stores one byte `09` for `x`. The analysis record contains obligation `post.ret_le_10`, branch `high`, model return `0b`, status `candidate`, and `analysis_id`. In checked replay the byte decodes as unsigned 9, the implementation takes the high arm and the existing postcondition observes 11. Mark the result interpreter-reproduced only after the concrete failure matches the expected property, logical origin and observed values. The same byte plus its identity envelope is enough to replay after restarting the tool, without solver access. A qualified native replay contributes its own build/site record.

**Parameterized functions first.** A later optional test-only helper such as symbolic_value<T>("name") can support symbolic local values where refactoring into an explicit entry parameter is impractical. Resolve it by canonical imported symbol and lower to a typed analysis operation. Concrete replay supplies the recorded input for that named occurrence. Missing replay value is a typed fixture error. Reject duplicate or incompatible bindings, side effects in assumptions, unsupported symbolic shapes and out-of-domain ranges. Any helper intended solely for analysis is restricted to analysis/test fixtures and cannot leak a solver dependency into ordinary application artifacts. Avoid a new symbolic primitive type or a new statement syntax.

**Assumption discipline.** On a concrete test harness a false assumption marks the input outside the domain, before checking the property. Inside a selected function or its callees, qualify the existing language semantics before lowering; preserve contract violations, and distinguish declared assumptions from established facts. Existing admit/trusted proof mechanisms cannot silently remove obligations from a SKLEE result. Ordinary build behavior, verification semantics and mandatory checks remain governed by the existing compiler.

### Script and integration workflow

A `.shs` batch job runs the same Spy verbs as an interactive session. Here the proposed output options fix the artifact names for an sspec qualification fixture. Use the repository’s existing process runner and structured exit status in production. In normal CI, a reproduced defect is a failing analysis gate. In this deliberately failing qualification fixture, the outer SSpec expects that exact outcome and treats an unexpected success as a test failure.

```sh
simple spy sklee run fixtures/bucket_boundary.sspec --entry fixture.bucket_boundary --profile profiles/bucket-small.sdn --out results/bucket
simple spy sklee replay results/bucket/witnesses/0001 --engine mir --out results/bucket/replay
```

An SSpec adapter can express the same workflow. This is proposed adapter pseudocode; bind the calls through the existing runner. The adapter promotes an ordinary regression for the corrected implementation by asserting its required behavior on input 9. Keep the deliberately defective qualification fixture and its expected failure separate.

```text
given the sealed bucket-small request and its fixture
when Spy submits the request and the worker finishes
then the summary names both reached branch arms and no pending states
and exactly one witness binds x to 09 at post.ret_le_10
when Spy replays that witness with the ordinary checked MIR interpreter
then the replay reports the same obligation with the observed return value 11
when the postcondition is explicitly updated to allow 11 and the fixture is analyzed afresh
then the new profile and source snapshot complete with zero findings
```

Use the Spy session API for polling, cancellation, resuming observation and selecting replay targets. Store results by artifact identity rather than relying on sequential filenames outside the single-witness example. SKLEE workers can be unit-tested without a coordinator. Every user-facing run goes through Spy.

## Execution semantics

1. **Admission.** Start with booleans, sized integers, constants, locals, comparisons, defined arithmetic, branches, switches, direct calls to admitted bodies, assertions, and returns. Validate data layout and operation policy from the exact compiler profile. Explicit wrapping operations have modular semantics. Checked arithmetic forks on the language-defined overflow condition. Preconditions declared on the entry harness constrain inputs; assertions and obligations of nested calls can generate findings. Report contradictory entry assumptions as an empty domain.
2. **State.** A state holds function/block/instruction, predecessor edge, locals and call frames, path-condition node, object table, model state and budget counters. Use immutable expression nodes and copy-on-write memory pages. Handle SSA edge selection and invoke/return explicitly wherever present. Avoid merging states in V1. Intern expressions by operator, operands, sort and width. Resolve hash collisions structurally.
3. **Fork and check.** At condition `b` under path condition `P`, evaluate feasibility of `P ∧ b` and `P ∧ ¬b`. At property `q`, query `P ∧ ¬q` for a witness and explore `P ∧ q` for continuation. An unsatisfiable side is pruned. Solver UNKNOWN, cancellation, timeout or backend failure becomes an explicit outcome for its side. Continue independent work within budget. Solver operations for division, shifts and narrowing must be guarded by Simple’s language rules before translating to total SMT functions. [SMT-LIB bit-vector theory](https://smt-lib.org/theories-FixedSizeBitVectors.shtml)
4. **Memory and handles.** For the first memory milestone, model bounded local arrays and pools with a finite number of object slots. Store kind, extent, alignment, liveness, generation, bytes and per-byte initialization. A handle carries pool identity, slot and generation. A place adds a target-width offset. Verify owner, generation, liveness, alignment where required, and extent before accessing data. Check width ≤ extent before using offset ≤ extent − width. Use wider arithmetic to guard offset formation. Respect target endianness and masks; fork finite alias candidates or record the alias bound. Match the actual generation-wrap policy and record it in the profile. Treat missing provenance as unsupported until modeled.
5. **Environment.** Direct calls execute admitted MIR. Each modeled foreign/runtime operation has a typed signature, effect summary, pre/postcondition, state update, version and concrete replay adapter. Begin with deterministic pool and buffer operations. Unknown FFI, inline assembly, unconstrained device launches, clocks, and unmodeled scheduling terminate that path as unsupported. Never substitute zero or call the live host for a symbolic result. Later allow captured external responses for seed-guided exploration with the dependence recorded.
6. **Search.** Start deterministic breadth-first with stable successor ordering for the small suite. Add coverage-guided priority with periodic oldest-state selection after correctness gates. Bound instruction steps, loop backedges, call depth, object sizes, live states, solver time, memory and total wall time. Record each dropped/pending state and its cause. Cache only definitive answers to exact queries with identical sort, layout, semantics, and model assumptions. Revalidate a reused SAT model against the current query. Parallel workers own independent solver contexts. Compare sets of observable results across worker counts.

### Solver ownership and sound caching

A worker owns an expression arena, an incremental solver context, and a bounded queue. Use persistent path-condition nodes and a common-prefix calculation to pop to the last shared solver frame before pushing a sibling’s statements. A solver crash destroys that worker’s mutable context. Reconstruct it from the immutable constraint spine for a bounded retry. Pin worker and query IDs so a late response after cancellation cannot be applied to a recycled state.

| Cache | Identity and validation | Admission and eviction |
|---|---|---|
| Expression nodes | Opcode, ordered operand identities, operand/result sorts, exact width and operation flags. Only canonicalize commutative operands for operators whose qualified semantics allow it. | Use structural equality on digest collision. Reference-count or arena-free dead runs. |
| Feasibility / property query | Canonical full path constraints, query role and predicate, all declarations and input domains, target layout, MIR semantics, property and external-model versions plus solver adapter/options. | Cache definitive SAT/UNSAT only. On SAT, validate returned bindings satisfy the exact formula using the independent evaluator for supported sorts. Evict by bounded bytes. Retry UNKNOWN under a fresh or larger budget. |
| Replay artifact | Original input bytes, environment/model transcript and semantic identities, expected logical failure, replay build, checker mode and adapter. | Store a distinct receipt per backend and build. A successful replay does not establish other paths are safe. |
| Whole states | Initial implementation keeps forked states distinct, including path history. Two states at the same program counter can have distinct heap versions, generation tables or schedule prefixes. | Defer subsumption/merging until a separate equivalence argument and differential suite cover the full state representation. Count any dropped state as incomplete. |

A solver query and the MIR evaluator must agree on integer promotions, unsigned comparators, signed division overflow, byte extraction, and inactive lanes before the corresponding operation is advertised. Evaluate both the witness input domain and guard predicates. If a model violates a predicate, quarantine the cached answer and publish a solver/model disagreement. If replay disagrees despite a consistent model, retain both event sequences and stop qualification of that operation/profile combination. Keep floating-point, physical addressing and device memory behavior outside the first capability digest.

### Result and replay contract

Use two independent result fields. **Finding status** distinguishes candidate, interpreter-reproduced, native-reproduced, and replay mismatch, with backend-specific evidence. **Exploration status** distinguishes complete within declared domain, incomplete with quantified reasons, empty domain, and infrastructure failure. A confirmed finding can coexist with unfinished branches. An exhausted loop bound is incomplete for the original program. An explicitly bounded input domain may be reported complete only when every feasible path in that domain was discharged and no execution bound cut exploration short.

Write one versioned witness with entry signature, build/MIR/semantics identities, layout and endianness, symbolic inputs and sizes, serialized bytes or pool actions, chosen environment/schedule, assertion kind and site, path fingerprint, budgets, model and solver versions. Use logical allocation IDs rather than raw virtual addresses. Emit a checksum and publish by atomic rename after validation. Decode with bounded lengths. Retain the original witness when minimizing. Accept a smaller candidate only if concrete replay preserves the property and source site. The interpreter is the first independent replay target. Add existing LLVM-free native replay when available and Report 3 targets as qualified; use a checked variant or explicit test contract for memory violations so an arbitrary native fault cannot satisfy the oracle.

**CI disposition and replay failure semantics.** Treat the following outcomes independently of whether the worker process exited normally. A policy expecting a particular reproduced failure is restricted to qualification fixtures.

| Worker/replay result | What CI and Spy report |
|---|---|
| SAT model, replay queued | A candidate with site and witness. No claim of a reproduced failure yet. |
| Expected concrete violation at the expected logical property | Confirm on the target that ran. A native replay missing an optional backend stays pending or unavailable on that backend. |
| Other failure at the same source line, failure at a different logical property, clean return, wrong result or signal without a qualified property | Replay mismatch. Retain expected and observed traces, profile and bytes. An earlier error is evidence to investigate independently. |
| Build, MIR, layout, provider ABI or externally recorded input incompatible | Replay incompatible before running the target. Reanalysis under a newer snapshot creates a new result lineage. |
| Complete feasible domain with no findings | Pass for the explicit domain/property/model tuple. Distinguish an empty input domain and expose assumptions for review. |
| Worker timeout, solver unavailable, canceled state, skipped device/FFI, failed receipt write | Incomplete or infrastructure error with stage and reason, plus any durable earlier findings. An interrupted witness publication never produces a replayable receipt. |

**Proposed operator flow**

```text
simple spy sklee run <sspec-fixture> --entry <symbol> --profile <profile.sdn>
simple spy sklee status <analysis-id>
simple spy sklee cancel <analysis-id>
simple spy sklee replay <witness> --engine mir
simple spy sklee replay <witness> --engine native
```

Spy owns the analysis session and run ID, schedules the SKLEE worker via the existing runner, and opens a witness at its logical site. Live attachment begins a fresh observation epoch, and the UI states which history was captured. Starting symbolic work from a running application requires an admitted entry checkpoint with materialized inputs, build identity and environment model. If only a function-event trace exists, offer replay as a fresh harness run. One concrete trace establishes a seed for its recorded execution. Coverage percentages use admitted reachable branches as their explicit denominator; report foreign boundaries and unclassified branches separately.

## Delivery order and merge gates

| Milestone | Implementation and dependencies | Exit evidence |
|---|---|---|
| **2A · semantics and admission** | Inventory the branch, map opcodes and model ownership, specify the typed result. Freeze a tiny arithmetic/branch corpus and bounded input schemas. Can start alongside Report 0. | Coverage manifest for every opcode in the corpus, an executable concrete oracle and rejected negative fixtures. |
| **2B · scalar engine** | Build state, forks, solver adapter, budgets and honest partial results behind the Spy analysis session. Add the harness and CLI in the same milestone. Use typed MIR before optimizations that erase obligations. | Exhaustively compare small input domains to concrete evaluation. Produce and replay the first integer witness on a host without LLVM. |
| **2C · pools and replay** | Add bounded arrays, handles, generation and ownership metadata, aliases, byte initialization, model registry and reproducible witness publication. Share property definitions with Report 1. | Stale-handle milestone, valid control, boundary inputs and replay mismatch diagnostics. |
| **2D · Spy and CI** | Extend the existing Spy-managed scalar route with live checkpoint seeding, Report 0 evidence correlation and Report 1 checked replay. Add optional KLEE differential CI. Report 3 contributes a native replay target through the common adapter. | Same-site findings in CLI/Spy/sspec, deterministic fixtures, missing dependency handling, isolated solver and CI costs. |
| **2E · selected extensions** | Model masked vectors with active lanes and exact integer reduction order, then bounded deterministic task schedules. Consider floating point, GPU execution and larger heaps one feature at a time. | Separate evidence for each advertised operation and target. A scalar device reference qualifies functional lane semantics only; device barriers, atomics and races require separate models and device tests. |

## Acceptance tests

IDs are report-local labels. Allocate repository requirement and sspec IDs through the existing traceability process. Record commit, target, MIR profile, solver version, test seed, budgets, findings, completeness and replay evidence in CI.

| ID | Executable scenario | Required result |
|---|---|---|
| SK-01 | Build and run the scalar suite with LLVM tools and libraries absent; repeat with the SMT solver absent. | First run passes end to end with the qualified solver. Second reports a missing solver explicitly; ordinary builds, interpreter, Spy profile and saved-witness concrete replay still work. |
| SK-02 | Enumerate all 256 u8 inputs through a branching function and compare feasible branch outcomes and failing-input membership to the concrete oracle. Add two-symbol fixtures with small finite ranges. | Sets agree, mutually contradictory branches produce zero witnesses, all reachable edges accounted for. |
| SK-03 | For each supported integer width exercise min/max, wrapping and checked operations, signed vs unsigned comparisons, invalid shift and divide cases. | MIR outcome and modeled outcome agree for the declared language policy, including error location. |
| SK-04 | Feed contradictory preconditions; inject solver UNSAT, UNKNOWN, timeout, worker failure and cancellation on otherwise known paths. | Empty-domain and per-cause incomplete/infrastructure results remain distinct. Pending counts reconcile. A confirmed failure survives interruption of another path. |
| SK-05 | Force loop, recursion, memory and live-state limits independently. | Each run records its triggering limit, frontier count and incomplete scope. A generous budget exhausts the bounded test’s frontier. |
| SK-06 | Release and reuse the same pool slot; choose the stale or the new handle symbolically. | Stale generation produces an interpreter-reproduced witness at the access site. The new handle succeeds. Repeat with allocator addresses changed. |
| SK-07 | Test final valid byte, a two-byte crossing, offset wrap, alignment and aliasing; read a partially initialized multi-byte value. | All feasible property failures match the concrete checked reference and the target byte order. Distinct objects cannot alias because their offsets coincide. |
| SK-08 | Fork, mutate one branch’s memory, then revisit its sibling; vary call depth and direct return paths. | Sibling memory and locals remain independent. Exhaustive small-domain results match concrete evaluation. |
| SK-09 | Model one deterministic external read; replace it with unknown FFI and then a wrong model version. | Recorded response replays; unknown calls yield a site-specific unsupported path; a mismatched replay profile is rejected before execution. |
| SK-10 | Fully qualify a scalar native backend, then replay a witness on interpreter and native. Inject an erroneous native lowering in a controlled test. | Normal runs reproduce the same logical site and property. Injected mismatch is classified as a backend or model disagreement and preserves diagnostics/artifacts. |
| SK-11 | Run the same seeded, step-bounded fixture twice, change worker count, and force an expression-hash collision. | Sequential path ordering is reproducible. Completed runs match on sites and feasible outcomes despite solver model variation. Collision does not merge inequivalent queries. |
| SK-12 | Kill a writer during witness publication, then retry. Corrupt input length, checksum, site map or MIR/profile identity. | No partial file is accepted; retry creates a valid artifact. Reader emits a typed reason and avoids executing a mismatched witness. |
| SK-13 | Inspect an active run from Spy, attach late, overflow the event stream, then open the persisted witness. | Run, epoch, scope, finding and logical site correlate. Trace loss marks observer coverage incomplete. The independent engine summary and intact replay remain usable. |
| SK-14 | Force a finding and timeout in different branches in one run; publish CLI, CI and Caret/Spy views. | All clients show the finding and incomplete scope simultaneously. A green complete result requires every admitted path in scope to finish or be solver-pruned. |
| SK-15 | Run a common defined scalar subset through the optional KLEE lane and SKLEE, compare small-domain concrete results, then disable the KLEE job. | Equivalent feasible outcomes on the matched subset. Platform-specific models are excluded and documented. Ordinary LLVM-free SKLEE gates remain runnable. |
| SK-16 | Run a four-lane masked gather with an invalid masked-off index, then enable that lane; run an unmodeled GPU launch. | Qualified vector model follows active lanes, produces a replayable failure only when the invalid lane participates, and reports the unmodeled device launch as unsupported. |
| SK-17 | Measure a fixed branch-heavy and pool-heavy corpus in three warmed runs on a pinned worker, plus an ordinary edit/build without SKLEE. | Publish input size, wall time, peak RSS, solver queries, cache hits, completed and dropped states. Ordinary build loads no solver or analysis worker. Ratify numeric CI budgets from this baseline before enforcing them. |
| SK-18 | Select the same pure function with Spy profile alone and with the proposed @sklee tag; change the profile without editing the function. | Both routes resolve identical typed inputs and obligations; ordinary compile has the same semantics and no solver dependency. |
| SK-19 | Parse assert/assume with optional messages and in:/out(ret): through seed and self-host frontends, including nested calls and false entry assumptions. | Preserve distinct operation kinds and provenance; entry domain, check failure and incomplete analysis are distinguishable; a callee precondition is not silently assumed. |
| SK-20 | Invoke Spy via CLI, SSpec and .shs with the same profile; cancel and reopen a completed analysis; optionally use the alias. | Same typed request and session lifecycle, witness and result schema; invalid profile, unknown symbol, incompatible type and missing witness binding give diagnostics. |
| SK-21 | Add an admit/trusted or unsupported assumption expression to an isolated analysis fixture and try the test-only helper in an ordinary application build. | No complete claim based on hidden obligations; reject unsupported or out-of-scope helper use with source diagnostics. |
| SK-22 | Run the exact `bucket-small` profile, solver script and concrete enumeration; change the postcondition from 10 to 11. | First result contains the unique one-byte witness 09; replay observes 11. Second result exhausts ten inputs without a finding. Both use the recorded source/profile digests. |
| SK-23 | Alternate sibling solver frames, change input bounds and signedness while reusing source text, inject a worker restart and a delayed canceled query result. | Fresh and cached runs agree on all feasible outcomes; stale model and late worker response cannot affect the active run. |
| SK-24 | Supply a zero-return replay, an unrelated crash on the same line and a successful MIR replay followed by an unavailable native replay. | First two produce replay mismatch. Last reports MIR confirmed and native unavailable, with independent receipts. |

**Merge checklist.** 2A signs off SK-18, SK-19 and SK-21 for each advertised frontend. 2B requires SK-01 through SK-05, SK-08, SK-11, SK-14, SK-20, SK-22 and SK-23 at scalar scope. 2C adds SK-06, SK-07, SK-09 and SK-12 plus checked MIR replay. 2D adds SK-10, SK-13, SK-17 and SK-24 as the relevant native and observer routes qualify. SK-15 is an optional independent reference lane. SK-16 belongs to the separately advertised vector/device scope in 2E. Re-run inherited gates when changing the shared site taxonomy, opcode semantics, worker ABI, trace format or target layout.

**Release rule.** Publish a capability table keyed by MIR operation, property, model version and replay backend. Claim bounded completeness only for admitted domains that reached a complete result. Ship 2B independently once the scalar gate passes; add memory or native-replay claims only when their own fixtures pass.

**Companion reports** · [0. Shared Spy contract](simple_00_spy_contract.md) · [1. Sanitizers](simple_01_spy_sanitizers.md) · [3. Native codegen](simple_03_native_codegen.md)
