# 0 · Spy sessions for sanitizers, SKLEE and checked native code

**Implementation plan and acceptance specification · 10 December 2026**  
**Source baseline** · Simple `release/1.0.0`, revision `f1b186e19b00926296f5219d96c304495b2c8d06`. Proposed interfaces and acceptance targets below are design decisions. This report contains source inspection and test specifications.

> **Carbon Synchronized Companion Suite (`release/1.0.0` at `b3e6a1b885d4`, 2026-12-11):**
> - **Companion Report 1 (Sanitizers):** [simple_01_spy_sanitizers.md](simple_01_spy_sanitizers.md) *(Reports 2 `simple_02_sklee.md` & 3 `simple_03_native_codegen.md` reserved in same directory)*
> - **Local Research (Live Source Audit):** [spy_sessions_and_sanitizers_carbon.md](../../../01_research/local/spy_sessions_and_sanitizers_carbon.md)
> - **Domain Research:** [spy_sessions_and_sanitizers_carbon.md](../../../01_research/domain/spy_sessions_and_sanitizers_carbon.md)
> - **Feature & NFR Requirements:** [Feature Requirements](../../../02_requirements/feature/spy_sessions_and_sanitizers_carbon.md) · [NFR Requirements](../../../02_requirements/nfr/spy_sessions_and_sanitizers_carbon.md)
> - **Carbon Review & Replan (`SPY-C1`–`SPY-C12`, `WP-0A`..`1E`):** [spy_sessions_and_sanitizers_carbon_review_replan_2026-12-11.md](spy_sessions_and_sanitizers_carbon_review_replan_2026-12-11.md)
> - **Carbon Architecture v1:** [spy_sessions_and_sanitizers_carbon_v1.md](../../../04_architecture/spy_sessions_and_sanitizers_carbon_v1.md)
> - **Carbon Detail Design v1:** [spy_sessions_and_sanitizers_carbon_design_2026-12-11.md](../../../05_design/spy_sessions_and_sanitizers_carbon_design_2026-12-11.md)
> - **TUI & GUI Mockups:** [TUI Design](../../../05_design/spy_sessions_and_sanitizers_carbon_tui.md) · [GUI Design](../../../05_design/spy_sessions_and_sanitizers_carbon_gui.md)
> - **System Test Plan & Agent Tasks:** [System Test Plan](../../sys_test/spy_sessions_and_sanitizers_carbon.md) · [Agent Tasks](../../agent_tasks/spy_sessions_and_sanitizers_carbon.md)

## Implementation sequence

**First end-to-end change.** Start one checked interpreter run through Spy. At a pool read, record which generation the handle expected, which generation the pool owns, and the source operation that requested the read. The valid control must read the newly allocated value. The failing control must record the generation mismatch before exposing that value. This gives all four tracks one reproducible interface to qualify.

**Reading order.** The tables below identify the existing owners and which modes they can support. The implementation protocol specifies profile intake, transaction boundaries, on-disk evidence and CI verdicts. The final sections define implementation packages, numbered acceptance scenarios and cross-track promotion criteria.

SKLEE can produce counterexamples offline before live attach works. Native codegen qualification can proceed independently against the same interpreter fixtures. Introduce native live switching after a prepared executable demonstrates correct static checks. This sequence avoids putting implementation of an entire debugger or code generator on the first milestone's critical path.

| Track / final report | Can start with | First independently useful result | Dependency for integrated release |
|---|---|---|---|
| 0 · Spy (this document) | Existing observer, profiler, debug broker, loader and site map | Checked interpreter exposes capability, activation interval and a source-mapped finding through Spy | Prepare and publish the versioned contract below |
| 1 · [simple_01_spy_sanitizers.md](simple_01_spy_sanitizers.md) | Existing sanitizer libraries, strict interpreter and allocator/pool hooks | Automatic indexed pool access and lifetime checks; positive and negative executable fixtures | Track 0 identity and completeness reporting; native automatic coverage needs a qualified producer |
| 2 · [simple_02_sklee.md](simple_02_sklee.md) | Typed MIR, interpreter, bounded solver integration | Generate a concrete input for a failing Simple assertion and replay it as an sspec | Track 0 evidence for correlation; share pool semantics and fixtures with track 1 |
| 3 · [simple_03_native_codegen.md](simple_03_native_codegen.md) | Existing Simple instruction selection, register allocation, encoder and object emission | Link and execute real native objects on x86-64 SysV Linux, with unsupported code failing explicitly | Track 0 manifest for runtime selection; track 1 expected findings and track 2 replay inputs qualify checked code |

## What can be reused

| Existing owner | What the pinned source establishes | Work to add |
|---|---|---|
| Observer contract and event codec | Issued handles, capabilities, prepare/start/poll/drain and a fixed 96-byte little-endian V1 event. Stop is idempotent; a timed-out drain retains the session. | Add a companion schema for operation semantics, findings and observation intervals. Preserve the V1 bytes and event tags. [Contract][contract] · [Codec][codec] |
| Site-to-plan map | Three build modes, expected-epoch validation, deterministic export, and a maximum of 4,096 sites per map. | Map a bounded active selection to immutable build manifests. Report capacity exhaustion for large selections; page an inspection listing independently of activation. Keep control-plane lookup out of per-access checks. [Site map][map] |
| Shared Spy and CLI | Serialized control over admitted tracing providers; raw entry/exit delivery, loss accounting, function profiling and an optional join to memory snapshots. | Add control and evidence views to the existing command family. Keep old profile invocations and fixtures working. [Spy wrapper][wrap] · [Spy CLI][cli] |
| Driver and resident admission | Build preparation and runtime pointcuts are distinct. The automatic resident observer gate currently returns UnsupportedProfile. A Linux E2E harness exists for a specific prepared native module. | Qualify each producer and route with a receipt from an executable test. Preserve the existing refusal for every unqualified target/provider pair. [Driver policy][driver] · [Admission][admit] · [Native E2E][e2e] |
| Joinpoint slots, hot-swap pin and debug broker | Atomic publication for a data slot, retention of pinned images, manifest checks and a generation-based single-writer protocol. The hot-swap table currently has eight image slots. The broker already identifies debug sessions. | Use a prepared dispatch boundary, account for frames and suspended fibers, and attach the control request to the debug session. Keep trace-provider lifetime rules when retaining its code/maps. [Joinpoints][slots] · [Pins][pins] · [Broker][broker] |

## Execution choices presented to the user

| Requested operation | Eligible producer | Result |
|---|---|---|
| Start an application in checked interpreter mode | Interpreter with the selected semantic handlers | Full selected operation coverage from launch for modeled code; disclose FFI or missing operation kinds. |
| Attach to a running interpreter or prepared AOT/JIT | Interpreter safepoint, prepared entry variant, or qualified JIT replacement from retained MIR | Start a new observation interval. Separately identify frames still running old code, and objects or synchronization history of unknown origin. |
| Inspect an ordinary unprepared native executable | Existing runtime API hooks that the executable actually calls | Offer explicit allocator/pool or trace capabilities if present. A per-load/store request receives InstrumentationAbsent. |
| Analyze a function with SKLEE | Offline symbolic MIR provider under a Spy analysis session | Store a bounded analysis result; a witness has its own ID. Replaying it through Spy creates a linked concrete run with its own runtime receipt if checks are activated. |
| Inspect a device launch | Host launch adapter, optionally paired with a device instrumentation provider | State host/device scope separately. A device claim requires actual device-side evidence for the selected kernel image. |

## Shared contract and ownership

The fields below describe logical values. Use existing SDN/schema conventions and existing typed IDs where compatible. Names in this report illustrate the proposed interface.

| Record | Fields and invariants | Owner |
|---|---|---|
| Semantic origin | Module identity, canonical function identity, source/inline provenance, MIR operation and deterministic discriminator within the producing revision. Generated instructions may have an explicit synthetic origin. | Frontend/MIR assigns it **before** lowering discards bounds, types, or mask semantics. |
| Build manifest | Build and MIR schema IDs, target, backend, ABI, module identity, operation kinds and site/provenance map. Records emitted sites, merged/inlined origins, and sites folded or absent. | Compiler emits; loader admits and binds to the actual module instance and manifest incarnation. |
| Execution selector | Build, admitted module instance, manifest incarnation, function and site IDs; optional semantic-origin filter resolves to zero, one or many actual sites. | Spy resolves selectors and displays expansion. A hash or source line alone cannot authorize a live switch. |
| Capability and activation receipt | Producer, mode, check family, qualified operation kinds, coverage boundaries, activation policy, request ID, expected map epoch, committed observation epoch and per-module generation. | Runtime owns qualification and transition. Launch and late attach each have explicit start evidence. |
| Finding and scope | Run/analysis ID, checker/solver version, semantic origin, actual site if available, severity, category, context, occurrence, coverage window, optional allocation/generation, lane or witness ID. | Checker writes facts; Spy renders. Unknown native site and inapplicable runtime epoch in offline analysis are tagged cases. |
| Completion | Independent fields for findings, execution completion and evidence completeness; loss counts and causes; unsupported operations or models; solver budgets for symbolic runs. | Each producer reports its limits; aggregate view preserves them. A witnessed defect survives simultaneous loss or timeout. |

An origin is stable **within its identified semantic build**. For a changed function, compare an explicit provenance mapping or regenerate the witness and replay it. Identical-looking source lines can refer to inlined copies or to different macro expansions. Preserve one-to-many mappings so a vectorized instruction, individual lane and source operation can be distinguished in a diagnosis.

**Storage and compatibility.** Retain the 96-byte raw event stream and the existing memory snapshot format. Write a separate, length-framed, versioned evidence stream with run/build identity in its header and explicit bounds on records. Use event or interval references to join it to the old trace. Publish an immutable final index only after streams have closed; an interrupted write leaves a readable prefix with incomplete status. Use sequence/context and generation for joins. Clock values from different producers need explicit synchronization before calculating elapsed time. Preserve legacy reads of standalone traces.

**Checking and reporting.** A selected memory check executes synchronously at the operation before an invalid side effect. Exceptions such as deferred GPU diagnosis define their own completion boundary. A bounded channel transports findings and optional trace events. Optional trace sampling never samples away mandatory sanitizer checks in a run advertised as fully checked. Retain a sticky first finding and saturating loss counters outside the optional trace buffer. Keep report formatting, solver work, file I/O and allocation out of trace hooks; bound checker shadow state independently. A checked program whose shadow budget is exhausted follows its declared stop/incomplete policy.

## Implementation protocol

### Three kinds of session

| Operation | Process and authority | Lifetime and identity |
|---|---|---|
| Inspect a completed capture | CLI reader validates the final index or an explicitly partial prefix. | Observation already ended. Reading a file does not grant control of the recorded process. |
| Run or attach concrete checks | Debug broker resolves a target; Spy negotiates with its actual runtime provider. | The target has a process incarnation. Its successful activation has an epoch. Session handles from an earlier process are stale after restart. |
| Run symbolic analysis | CLI, Caret, SHS or SSpec opens a local or brokered Spy analysis session. Spy submits admitted MIR and a profile to the SKLEE worker. | The worker receives an analysis ID. Concrete replay starts a child run referring to the analysis ID, immutable witness and expected property. |

A caller should be able to answer three questions from a session response: what it asked to check, what the provider actually admitted and how much evidence the run retained. The profile, the loader's manifest and the runtime receipt supply those answers respectively. A function may be present in a build and have traceable entry points while containing zero prepared memory-check sites.

### Parse a profile and resolve it once

The pinned native program fixture constructs an existing observer request using the following SDN shape. The ABI profile on the active path comes from the provider. The example below uses the off route so it can illustrate the existing schema independently of a particular ABI. [Native program fixture][fixture] · [Trace config parser][parser] · [Extension intake][ext]

```text
trace:
    schema: 1
    instrumentation: off
    backend: auto
    consistency: raw_edges
    patch_mode: quiescent
    events: [entry, exit, tail_exit]
```

The existing parser accepts a sole trace root, validates fields and types, and bounds the payload. Implement independent, versioned extension payloads for diagnostic and symbolic requests. A configuration diagnostic identifies its source span, field and expected type. For example, a checker name inside the trace event list fails during parsing; loading a module for that request would be a side effect of an invalid configuration. The sanitizer report owns the diagnostic profile vocabulary. The SKLEE report owns the symbolic one.

1. Decode schema and extension major before resolving providers. Enforce the registered size, depth and collection bounds of the selected schema. Return a typed diagnostic for duplicate extensions, duplicate fields, invalid UTF-8 or a schema hash mismatch. Run a valid profile with all optional plugins absent to prove parsing has no provider-load side effects.
2. Select the user scope. An explicit session/profile selector defines the requested set; the tag-discovery mode expands eligible annotations when chosen. A named profile on an attribute is a reference to versioned configuration. Two incompatible declarations at equal priority produce an error with both origins. An untagged function remains eligible for explicit selection.
3. Compute supporting scope for the chosen operations, such as allocator generations for pool checks or synchronization providers for a race check. Report the transitive prerequisites and every excluded region. Resolve against the build manifest and actual provider qualification receipt. A tag cannot change the supported instruction set or provide lost history.
4. Publish a normalized immutable plan. Key it by its canonical values and build identity. Two clients submitting equivalent plans get the same plan identity. Request IDs identify individual operations, so repeating an identical plan later can start a distinct observation interval. Required language semantics are enforced independently of all selectors and suppressions.

### Concurrency and retry contract

Keep three counters separate. **Map epoch** detects concurrent configuration edits. **Code generation** identifies the image executing an operation. **Activation epoch** identifies the observation interval the runtime acknowledged. An accepted request records all applicable counters. A suspended fiber can still reference an old image after a new interval has opened; the reporter resolves it using its recorded image identity.

| Transition | Commit point | Failure and recovery oracle |
|---|---|---|
| Prepare a selection | No user-code dispatch change. Stage all allocations, check variants, maps and check-history policy. | If any required stage fails, release only the staged resources. Querying the active plan returns its previous identity. |
| Activate at launch | Install the immutable plan before admitting the first eligible application instruction. | If startup cannot establish required scope, return unsupported/incomplete according to policy before advertising coverage. |
| Activate a running prepared module | One admitted writer publishes the plan under the runtime's quiescence/pin protocol. | Losing a CAS or epoch race returns current committed identity. If the provider uses multiple mutable cells, first quiesce the entire advertised scope; record rollback/fault if any cell fails. |
| Replace a body while a fiber waits | Pin the generation at entry, carry the pin into the suspension record and consume it on final return, unwinding or cancellation. | Switch only new eligible entries. Retain source maps and data for the old body. Backpressure at the eight-generation limit is a surfaced outcome. |
| Cancel an analysis | Spy sends cancellation to the worker; worker closes the state frontier and acknowledges a terminal summary. | Persist already confirmed findings and counts of outstanding states. If the worker dies first, surface interrupted/incomplete and retain submitted input identities. |
| Stop and retry a drain | Mark stopping once, then wait for admitted producers or timeout. | A timeout keeps the original session and buffers alive. If a response was lost, retry retrieves the committed response by request ID and request digest. |

A single controller serializes configuration writes. It never waits for a runtime safepoint while holding a producer-ring lock or waits inside a hook for itself to drain. An operation that could block the application runs in prepare or the control loop. A controller restart consults the live target's incarnation and active receipt before resuming. If the process died between commit and durable acknowledgement, mark the interval indeterminate unless that receipt is independently available. Never repeat activation solely because a coordinator journal entry is missing.

### Evidence joins and storage

Use the existing trace stream for function edges, the memory snapshot for retained-byte samples, and a separate versioned findings file for semantic diagnostics. The broker output journal can carry stdout and stderr for users and agents. Its sequence cursor and stream loss fields can assist navigation. A line containing “assertion failed” is program output; a checked finding is a typed provider record. [Debug output journal][journal] · [Profile V2][profile]

| Logical artifact | Minimum fields | Join and validation |
|---|---|---|
| Run index | Schema, run or analysis ID, parent/witness references, build IDs, execution mode, terminal state, required artifacts with length and digest | Write privately, close and validate children, then publish the index atomically. Recovery reads only complete frames and reports the missing terminal marker. |
| Manifest snapshot | Semantic identity, module build, target layout, exact provider and body variant, origin-to-site mapping, disposition of folded/inlined sites | Validate build compatibility before symbolization. Attach site-bearing records to the exact resident instance. A build mismatch produces an unresolved mapping. |
| Receipt | Client request ID, normalized plan identity, requested/admitted sites and operations, supporting scope, code generation, map epoch, activation epoch, start condition | Preserve the receipt and evidence interval even if a later request disables a checker. |
| Finding | Run ID, producer/version, per-producer sequence and optional clock, property ID, semantic origin, optional physical site, related objects/tasks/lanes and evidence severity | Deduplicate retransmission by producer incarnation and sequence. Two different dynamic occurrences at the same site remain independently countable. |
| Symbolic witness | Pinned semantic build, entry and typed inputs, environmental model and property, replay outcome and file digest | Use the report 2 witness codec; reference it from Spy. A concrete replay has fresh physical identity and its own completeness record. |

Use tagged absence for fields such as a device timestamp or an analysis-only epoch. Nullability here has a semantic purpose; zero is already reserved in parts of the legacy wire protocol. Decode a bounded frame length before allocating, check end-of-file and integer overflow before offset arithmetic, and publish a schema compatibility error if a mandatory record type is unknown. Each producer owns its sequence space. Sorting unrelated producers by local tick value cannot reconstruct a global order. Preserve explicit happens-before relationships only where the solver, runtime or device supplied them.

### Verdict and presentation rules

The proposed structured result has independent **finding**, **execution**, and **coverage** dimensions. Record trace transport loss separately from loss of mandatory checker state. Complete checking of a selected operation family on one observed execution establishes evidence for that execution. SKLEE can claim completeness over an input domain only after every feasible path has been decided under qualified models and declared bounds.

| Example | Display and CI interpretation |
|---|---|
| Valid concrete control; required sites executed; no checker or evidence losses | Completed, zero findings in the named scope. Publish exercised-site counts and the concrete fixture ID. |
| Confirmed stale handle followed by trace saturation | Preserve the finding and fail a clean-run gate. Mark the affected trace interval partial. If the independent checker summary remains intact, keep its own coverage assessment. |
| Optional backend absent on a CI worker | Unsupported/untested for this capability. A required cross-target gate remains open. |
| SKLEE worker exhausts its budget and finds no witness | Incomplete with the open frontier and limit. Returning zero findings is insufficient to pass a complete-domain gate. |
| SKLEE witness replays differently in a checked native build | Preserve symbolic, interpreter and native outcomes. Classify a disagreement and link the three build/site identities for investigation. |
| A fixture intentionally expects a stale-handle finding | Pass the **test scenario** only if the observed category, source, target, coverage and valid control meet its oracle. The captured application outcome still records a defect. |

Expose the same record to TUI/CLI, Caret, CI and machine clients. The default status view should begin with current scope, exact target/provider, finding count, and coverage gaps. The detail view follows a finding to its origin, actual variant, observation window, and replay if one exists. Use cursor pagination and explicit eviction indicators for long sessions. Keep analysis outcome accessible if the optional trace display is incomplete.


## Runtime control transaction

At the CLI boundary use a typed request carrying the session identity, idempotency key, expected plan epoch, profile identity and required scope. The response returns the admitted scope, actual activated epoch, excluded sites, pending old frames and completeness policy. Explicit launch and attach requests take different paths through the transaction table above. A check that requires complete history may refuse late attachment or disclose incomplete history. An explicit full-coverage CI request requires the former behavior if bootstrap state cannot be reconstructed.

**MDSOC+ boundary.** MIR owns operation meaning, the target provider owns observation or emission, the loader owns image admission, and the checker owns its shadow state. Spy is the session coordinator and evidence reader. A pointcut chooses a supported program scope; it cannot change arithmetic semantics or silently promote a host trace to GPU coverage. Keep existing policy mandatory checks active independently of the diagnostic selection. Compile optional providers as separate build groups or linked-in implementations of the same contract. An erased release build must resolve without opening a solver, sanitizer, LLVM or device library.

## User-facing workflow and work packages

Keep `simple spy profile TRACE [--mem SNAPSHOT [--run ID]]`. Proposed new verbs are `simple spy capabilities`, `simple spy enable`, `simple spy status`, `simple spy disable`, and `simple spy findings` on an existing debug session or capture. They should accept the same selection fields in CLI and structured calls. Show the active epoch, scope, retained older frames and coverage gaps immediately. SKLEE is a lazily loaded Spy analysis provider accessed via simple spy sklee run/status/cancel/replay and the same structured session API. Batch jobs create an analysis-only Spy session locally, with no live debugger target required. A future convenience alias would forward to that same service. Sanitizer selection via Spy uses a typed profile and optional @sanitize declaration metadata. SKLEE uses existing assert/assume, contracts, SSpec and optional @sklee metadata. Refer to reports 1 and 2 for exact proposed semantics.

| Slice | Changed owners | Deliverable and exit |
|---|---|---|
| 0A · contract and fixtures | Shared trace contract, MIR origin mapping, sspec fixtures | Capability and finding round trip for one pool operation. Legacy codec golden files identical. Publish fixtures for tracks 1–3. |
| 0B · interpreter launch | Interpreter dispatch, existing debug session, Spy CLI | Launch with selected checks; a real stale handle has source origin and generation. Correct handle run yields a complete zero-finding result for the advertised scope. |
| 0C · partial attach and reporting | Control adapter, manifest admission, bounded evidence writer | Demonstrate old-frame and pre-attach history handling, crash recovery and reattachment. Validate old trace/profile/snapshot readers. |
| 0D · prepared native provider | Driver, loader and one native target | Produce a qualified receipt for prepared x86-64 Linux code. Switch concurrent callers through a validated dispatch boundary. Erased and unadmitted builds return precise capability errors. |
| 0E · partner integration | Sanitizer, SKLEE, codegen, Spy views | Run the joint fixture below and archive a single root index covering all related builds, witnesses and runs. Promote other platforms independently. |

### Shared declaration and profile intake

Reuse the existing attribute parser and semantic registry, plus the versioned AspectParams extension pattern. A tag supplies metadata for test discovery or a diagnostic-selection default. The actual runtime authority stays with Spy and the admitted manifest. Resolve selectors in the semantic build, reject unknown checker/profile values and keep activation state outside the artifact cache. Profile-driven operation requires no source tag. Preserve the existing trace event wire format. An analysis-only session shares IDs, progress, cancellation and evidence indexing with target-backed sessions; only the latter carry runtime observation epochs. Keep solver workers lazily loaded.

## Acceptance tests

IDs below are **proposed scenario labels**. Allocate repository requirement/test IDs using the existing traceability registry when implementing them. Each test must invoke the real public entry point for the claimed layer. A missing provider or unavailable runner is recorded as untested.

| Scenario | Stimulus | Observable pass condition |
|---|---|---|
| SPY-01 · compatibility | Decode archived V1 records and an existing profile with and without a memory snapshot. Include loss, malformed and truncated records. | Existing fields, loss semantics and old wire bytes match baseline. A companion schema produces additive output. |
| SPY-02 · erased build | Compile the same deterministic fixture twice under identical inputs with baseline and candidate, both erased. Attempt access tracing. | Matching normalized output plus byte identity where the existing deterministic route promises it. No probe instructions, checker dependencies or provider startup. Access selection returns InstrumentationAbsent. |
| SPY-03 · identity | Load two modules having the same local site ID; include two inlined copies. Reload one module and retry an old selector. | Four physical occurrences remain distinguishable where emitted. Stale manifest is refused; reports retain source provenance. |
| SPY-04 · launch and partial attach | Start a task, suspend a frame, enable checks, resume it, then call the same function again. | Capability receipt states both frames' generations and which operations were observed. Coverage before attach is explicitly unknown. |
| SPY-05 · transaction | Race two writers with an identical expected epoch, retry a lost response, then inject preparation failure. | Exactly one plan transition wins; repeated successful request resolves to the same receipt. The failed preparation leaves the prior plan active. |
| SPY-06 · lifetime | Pin a suspended frame across eight generations; force capacity pressure, unwind and retry. | Old code and mapping remain readable. Exhaustion returns a typed result; reclamation proceeds only after pin release. |
| SPY-07 · bounded resources | Send 4,097 selected sites to one V1 map, fill the trace ring and inject a confirmed checker finding. | Capacity failure has no hidden truncation. Finding survives saturation or forces the declared finding-loss state. Loss invalidates a complete evidence claim. |
| SPY-08 · stop/recovery | Stop twice, force drain timeout, finalize later. Separately terminate mid-record and open the capture. | No double free. Second drain completes. Prefix reader reports incomplete tail and cannot present a clean verdict. |
| SPY-09 · scope | Execute a cooperative allocator call, an unobserved FFI access and a GPU launch with no device provider. | Three distinct capability outcomes. Host events cannot satisfy an FFI or device access expectation. |
| SPY-10 · history | Activate a history-dependent race or uninitialized-value checker halfway through a run; generate further valid and invalid observations. | Reports disclose pre-activation unknown history. Unsupported coverage is visible even on runs with zero findings. |
| SPY-11 · code generation | Compare old native harness, checked variants, direct calls, inlining, recursion, and a retired module with a late event. | Legacy trace path passes. Every claimed access site is observed or proven eliminated with provenance. Late events map to their original build. |
| SPY-12 · deployment and cost | Run on an LLVM-free host. Measure erased, prepared-idle, and active routes on empty call, pool lookup, array scan and edit-to-runnable workloads. | Dependency manifest and actual loader trace show the selected LLVM-free route. Publish raw samples, code size, p50/p95, CPU/target/features, memory high water, and lost records. |
| SPY-13 · shared profile | Request SKLEE and sanitizer sessions through the structured API and the CLI using profile-only and tagged selection. | Identical typed selection and evidence contracts. Analysis-only session carries no fabricated runtime epoch. Unsupported tags or capabilities are diagnosed. |
| SPY-14 · schema evolution | Submit a valid legacy trace config and new diagnostic config independently, then mix their fields, duplicate an extension or change its major. | Only version-compatible requests reach provider resolution. Each rejection identifies the offending field or extension and starts no worker. |
| SPY-15 · retry after commit | Drop the response after a target acknowledges activation, restart the client and retry the same request, then reuse its ID with a different profile. | Existing epoch and scope are recovered once. The changed request is refused. A dead target with no recoverable receipt yields indeterminate state. |
| SPY-16 · evidence provenance | Replay a witness in a new process, reorder producer-local timestamps, then substitute a different build's symbol map. | Semantic origin and witness link the valid runs. Reordered clocks do not imply causal order, and the substituted map is rejected. |
| SPY-17 · result dimensions | Exercise the six verdict examples above, including negative-test success and trace loss with a still-confirmed checker finding. | CLI, structured output and CI agree on execution, defect, coverage and scenario status; terminal states do not hide a confirmed defect. |

**Performance decision.** Erased output has the existing byte-identity expectation on qualified deterministic routes. For prepared-idle code, propose a starting budget of ≤2% median throughput regression on an application workload and ≤5% text growth for the selectively prepared fixture. Record baseline and candidate on the same machine with alternating order, warmup, at least 30 measured pairs and a confidence interval. An interval crossing the budget is inconclusive. Charge hot-loop checker cost, startup, edit latency, and shadow memory separately. Expansion to further functions or backends follows measured results. These figures are proposed rollout criteria, not measured performance.

## Joint release demonstration

Use a deterministic fixed-capacity pool with one reusable slot. Acquire handle A, release it, acquire handle B at the same index with a new generation, and attempt a checked read. The valid control uses B. The invalid case uses A. Fix the seed, target layout, pool contract and input schema; have the fixture indicate if reuse actually occurred. The stale access must be caught **before** exposing B's contents. Keep the valid control in every run.

1. Track 1 runs the concrete cases through the checked interpreter and reports the stale generation for A and the successful value for B.
2. Track 2 chooses the handle from symbolic input, emits a concrete witness selecting A and records its bounded scope. Replay reproduces the finding in a fresh concrete process.
3. Track 3 compiles the same fixture to an actual object, links/runs it with the proposed native checked path and replays the witness. Compare rule, normalized origin and generation relationship across runs. Native address, module instance and epoch are allowed to differ.
4. Track 0 joins all evidence by build, witness and origin, displays the independently measured coverage of each run and preserves exact mismatch information. Remove a required provider or truncate one capture and verify the integrated gate becomes incomplete.

Add a second fixture after scalar qualification: a masked vector gather with an invalid index only in an inactive lane, then another with the same lane active. Compare scalar reference, checked SIMD native and a qualified device kernel. Active-lane semantics and the observed device completion are release criteria for a device claim.

### Reference data and release ordering

For the single-slot fixture assign old generation 1 and payload 17, then current generation 2 and payload 41. Let the only symbolic input be a Boolean choosing the old handle. The input domain contains exactly two choices. Choosing the new handle returns 41. Choosing the old handle records expected generation 1, actual generation 2, and produces no returned payload. An implementation whose generations start elsewhere compares relative generations and records both actual values.

For the vector fixture use a four-element buffer, four indices [0, 1, 2, 4], and all 16 masks. With bit 0 selecting lane 0, exactly eight masks select lane 3 and have one out-of-bounds active lane. The other eight can load only valid selected lanes. Assert destination passthrough values for each inactive lane wherever the operation specifies passthrough. These fixture counts were checked by independent enumeration in Python while preparing the design. Simple runtime, solver, ABI and hardware execution remain release gates.

| Integration point | Required evidence | Work that can proceed concurrently |
|---|---|---|
| Typed fixtures and schema | Report 0A schema round trip, normalized origin catalog, compatible legacy reader and both concrete reference cases | Audit libraries, prototype the SMT encoder and establish a scalar native compile-and-link baseline. |
| Interpreter and solver | Report 1 checked run finds the old handle; report 2 generates the selecting input and replays it via the same Spy session service | Build the native checked variant and create target ABI fixtures. |
| Native repeatability | Pinned codegen object, linker receipt, actual run, correct new-handle control and same semantic property on the stale case | Extend per-family semantics or per-target legality independently. |
| Runtime switch | Complete prepared-AOT evidence including active frames, stale generations, failed prepare, admitted scope and elapsed time | Windows, macOS and other architectures can each earn separate capability receipts. |
| SIMD/device promotion | Mask matrix, scalar control, measured real target execution and declared host/device coverage | Keep an emulator or CPU reference available for development with its own result classification. |

## References

Source links below are pinned. LLVM XRay documents preparation and runtime control as an external precedent. Linux livepatch documents the consistency problem around active frames. Both are references for the design.

[contract]: https://github.com/ormastes/simple/blob/f1b186e19b00926296f5219d96c304495b2c8d06/src/lib/common/trace/observer_contract_v1.spl
[codec]: https://github.com/ormastes/simple/blob/f1b186e19b00926296f5219d96c304495b2c8d06/src/lib/common/trace/observer_event_codec_v1.spl
[map]: https://github.com/ormastes/simple/blob/f1b186e19b00926296f5219d96c304495b2c8d06/src/lib/common/trace/observer_site_plan_map_v1.spl
[wrap]: https://github.com/ormastes/simple/blob/f1b186e19b00926296f5219d96c304495b2c8d06/src/lib/nogc_sync_mut/trace/xray_spy_v1.spl
[cli]: https://github.com/ormastes/simple/blob/f1b186e19b00926296f5219d96c304495b2c8d06/src/app/spy/main.spl
[driver]: https://github.com/ormastes/simple/blob/f1b186e19b00926296f5219d96c304495b2c8d06/src/compiler/80.driver/driver_xray_policy.spl
[admit]: https://github.com/ormastes/simple/blob/f1b186e19b00926296f5219d96c304495b2c8d06/src/lib/common/trace/observer_resident_admission_v1.spl
[e2e]: https://github.com/ormastes/simple/blob/f1b186e19b00926296f5219d96c304495b2c8d06/scripts/check/check-xray-native-program-e2e.shs
[slots]: https://github.com/ormastes/simple/blob/f1b186e19b00926296f5219d96c304495b2c8d06/src/compiler/99.loader/joinpoint_slots.spl
[pins]: https://github.com/ormastes/simple/blob/f1b186e19b00926296f5219d96c304495b2c8d06/src/compiler/99.loader/hot_swap_pin.spl
[broker]: https://github.com/ormastes/simple/blob/f1b186e19b00926296f5219d96c304495b2c8d06/src/app/cli_debug/debug_broker_adapter_v1.spl

[LLVM XRay instrumentation](https://llvm.org/docs/XRay.html) · [Linux livepatch consistency model](https://www.kernel.org/doc/html/latest/livepatch/livepatch.html)

[fixture]: https://github.com/ormastes/simple/blob/f1b186e19b00926296f5219d96c304495b2c8d06/test/fixtures/xray/xray_native_program_host.spl
[parser]: https://github.com/ormastes/simple/blob/f1b186e19b00926296f5219d96c304495b2c8d06/src/lib/common/trace/observer_config_v1.spl
[ext]: https://github.com/ormastes/simple/blob/f1b186e19b00926296f5219d96c304495b2c8d06/src/lib/common/trace/observer_aspect_config_v1.spl
[journal]: https://github.com/ormastes/simple/blob/f1b186e19b00926296f5219d96c304495b2c8d06/src/app/cli_debug/output_journal_v1.spl
[profile]: https://github.com/ormastes/simple/blob/f1b186e19b00926296f5219d96c304495b2c8d06/src/lib/common/trace/observer_profile_v1.spl
