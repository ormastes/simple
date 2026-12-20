# Simple — execution optimization, long-run reliability and bug prevention

**Final consolidated architecture, detailed design, research review, verification specification and implementation plan**  
**Date:** 2026-12-02 (Asia/Seoul)  
**Repository:** `ormastes/simple` | branch: `release/1.0.0`  
**Pinned source snapshot:** [88615029e13c827d129038fbce80d98b1ae40bac](https://github.com/ormastes/simple/commit/88615029e13c827d129038fbce80d98b1ae40bac), observed 11:39 KST commit time.  
**Status:** Final proposal for implementation; no new compiler build, soak run, production bug publication or repository modification is claimed.

**Reading map:** [Evidence and priorities](#2-verified-existing-foundations) · [Performance contract](#3-performance-contract) · [Architecture](#4-mdsoc-architecture) · [Engines](#5-execution-design) · [Watchdog](#6-unified-watchdog-and-lifecycle) · [MCP](#7-mcp--lsp-integration) · [Leaks and endurance](#8-leak-detection-and-long-run-checks) · [Incident pipeline](#9-bug-report-library--server) · [Prevention](#11-prevent-the-same-bug-from-returning) · [Comment policy](#12-limited-comments-policy) · [Delivery](#15-implementation-sequence) · [Research](#16-references-and-companion-plans).

### Executive decision

1. Correct executor routing and verify the actual released artifact before optimizing; native execution must never be inferred from a requested JIT flag.
2. Extend existing ExecIR, tiered JIT, MIR optimizer, linker, loader and profile infrastructure; do not implement another VM, watchdog framework, bug database or regression-closure engine.
3. Make long-run failure detection independent of the observed process, while keeping ordinary release overhead near zero.
4. Separate raw occurrences, canonical bugs, test evidence and published GitHub issues. Use the existing single-writer bug database and closure gate.
5. Fix the original defect **and** an adjacent defect class through executable prevention; keep only short, justified, traceable comments.
6. Qualify performance, correctness, startup, recovery and memory together, on real supported target lanes. Source inspection is not runtime qualification.

## 1. Decisions and scope

Optimize interpreter, baseline/optimizing JIT, AOT and native loader together, not as four unrelated runtimes. Reuse the existing MCP/LSP, SSpec/SPipe, MDSOC, runtime families, profiling/spy, SDN tracking and release infrastructure. Add a shared fault-detection contract, external watchdog, durable bug-report library, optional report server and GitHub adapter. Every verified fix must satisfy the existing executable prevention gate, not merely add a comment. No always-on heavy instrumentation in release binaries; no hidden fallback or silent success.

Evidence vocabulary: **inspected source** (retrieved selected files at the pinned commit), **documented design** (not proof of implementation), **historical result** (identified prior artifact), **proposed** (new contract or target), and **qualified** (future execution with exact artifact and compatible environment). The audit is targeted, not a whole-tree correctness or coverage claim. Merge overlapping APIs rather than add duplicate services. The two Dec 1 companion plans govern detailed pure-Simple linking, startup/size and provider isolation; this document is the controlling cross-engine reliability and optimization qualification plan, not a competing subsystem design.

## 2. Verified existing foundations

| Release branch evidence | Observation / action |
|---|---|
| [README](https://github.com/ormastes/simple/blob/88615029e13c827d129038fbce80d98b1ae40bac/README.md) | Documents staged self-hosted compilation, interpreter, loader, SMF, SSpec/SPipe, traceability, MDSOC and five runtime families; preserve their boundaries. |
| [Interpreter watchdog](https://github.com/ormastes/simple/blob/88615029e13c827d129038fbce80d98b1ae40bac/src/app/interpreter/core/watchdog.spl) | Monotonic timeout flag plus WatchdogManager host timer; start stops previous timer. Verify per-execution ownership and nested/concurrent calls; extend existing manager instead of duplicating it. |
| [Stage2 build watchdog](https://github.com/ormastes/simple/blob/88615029e13c827d129038fbce80d98b1ae40bac/scripts/check/stage2-build-watchdog.shs) | Existing CPU/RSS/log/output monitoring, Windows sampler, opt-in termination. Extract shared semantics and retain compatibility wrapper. |
| [JIT optimization design](https://github.com/ormastes/simple/blob/88615029e13c827d129038fbce80d98b1ae40bac/doc/05_design/runtime/optimization_plugin_jit_hotspot.md) | Describes provider kind, backend applicability, cost classes, prefiltered pass registry, avoiding redundant LLVM passes. Audit actual code before extending. |
| [MCP Windows launcher](https://github.com/ormastes/simple/blob/88615029e13c827d129038fbce80d98b1ae40bac/bin/simple_mcp_server.cmd) | Admitted native binary/hash verification or source fallback; documents shared log-file collision and GNU/MSVC resolution. Preserve admission and per-instance output. |
| [LSP MCP orphan process incident](https://github.com/ormastes/simple/blob/88615029e13c827d129038fbce80d98b1ae40bac/doc/08_tracking/bug/lsp_mcp_server_process_leak_2026-07-05.md) | Recorded 48 orphan processes; source audit did not prove the original client owner. Do not impose a global singleton or idle exit on stdio clients. Track exact launcher/PID/EOF, verify bounded descendant cleanup; recheck diagnostics subprocess timeout API and earlier fix claims. |
| [Generated bug tracker](https://github.com/ormastes/simple/blob/88615029e13c827d129038fbce80d98b1ae40bac/doc/08_tracking/bug/bug_report.md) | Generated report can be stale/empty; reconcile with the merged sharded bug DB and test evidence. |

### 2.1 Additional inspection: concrete reuse and blockers

All paths in this table are relative to the [pinned source tree](https://github.com/ormastes/simple/tree/88615029e13c827d129038fbce80d98b1ae40bac). The reported behavior describes the retrieved source, not a freshly executed binary.

| Existing owner | Finding / impact | Priority |
|---|---|---|
| `src/compiler/95.interp/execir.spl` | Flat four-slot i64 register instruction layout, pooled constants, typed integer/control-flow subset, selective fallback. Extend this path rather than inventing new bytecode. Check actual supported calls/float/text/memory and emit capability receipts. | P0/P3 |
| `src/compiler/95.interp/execution/tiered_jit.spl` and `tiered_jit_manager.spl` | Pure Simple tier policy vs interpreter-private Rust/Cranelift extern bridge; current bridge compiles retained source via `rt_jit_compile_source`. Preserve the split, replace repeated source compilation with validated typed IR transfer. | P0/P4 |
| `src/compiler/95.interp/execution/sprof_hotspot_bridge.spl` | Profile counts and source are advisory; explicitly lack typed MIR/deopt/proof facts. Do not manufacture proof flags from profiling. | P4 |
| `doc/05_design/native_module_cache_invalidation.md` | Existing full versioned native witness and exact-match admission design; reuse witness pattern rather than a weaker hash-only cache. | P3/P4 |
| `src/lib/nogc_sync_mut/fault_detection.spl` | Module-global timeout/recursion state; clock sampling every 1,024 polls. Potential ownership interference for concurrent jobs; inspect all call sites. A poll-count bound is not a wall-time bound. | P1 |
| `src/lib/nogc_async_mut_noalloc/execution/watchdog_manager.spl` | Facade documents seed background timer but C lane only recording timeout seconds. Distinct host and pure-Simple states. Demonstrate actual timeout/recovery per native lane. | P1 |
| `doc/08_tracking/bug/fault_detection_module_missing_2026-11-13.md` | Historical missing import and explicit guard release after measured seed scope-exit failure. Test exact-once recursion, deadline and resource release on all exits; source fix is not qualification. | P1 |
| `src/app/mcp/main.spl`, `src/lib/nogc_async_mut/mcp/main_lazy.spl` | Canonical framing/64 MiB framed cap and request transient heap scopes already exist in app; sequential dispatch/ignored cancellation and alternate lazy server require behavioral parity audit. JSONL must have a bounded incremental reader too. | P1 |
| `test/02_integration/app/simple_lsp_mcp/lsp_process_lifecycle_test.cjs` | Existing tracked native lifecycle fixture (EOF, simultaneous clients, descendant timeout, subsequent ping). Nov 3 report says AUTHORED_UNRUN/TEST_BLOCKED. Qualify this before adding longer runs. | P0/P1 |
| `test/03_system/app/mcp/feature/mcp_failure_prevention_spec.spl` | Existing release-blocking wrapper/endpoint/cache/NFR matrix, requires admitted native. Historical Aug 26 report 3/5 green, cache marker and LSP timeout red; no assumption about current verdict. Its own process invocation also needs bounded ownership audit. | P0/P1 |
| `scripts/check/check-mcp-lsp-nfr-evidence.shs` | Existing 20-sample, 1 s startup, 200 ms request p95, 1 GiB RSS defaults; time/Perl/FIFO-based harness. Preserve legacy checker name; move primary measurement to portable monotonic owned process harness. | P1/P5 |
| `src/lib/nogc_sync_mut/database/bug.spl`, async counterpart, `doc/05_design/infra/tracking/bug_db_shards.md` | Existing sharded canonical bug DB; frozen legacy, per-bug sealed shard, merged loader, ten-column core and side tables. Audit family adapters; write via the shard-aware authority. | P2 |
| `src/lib/nogc_sync_mut/io/process_ops.spl` | Existing ProcessObservation V1/V4, owned-process V3 opaque start/poll/cancel/result/collect/release, bounded streams and process governor. Adopt these as the supervisor's process adapter; do not expose raw process handles in application contracts. | P1 |
| `src/lib/nogc_async_mut/mcp/bugdb_resource.spl` | Existing read/write MCP bug resource, imports bug-close gate; has split-table parsing path. Consolidate semantics onto canonical API, audit all writer entrypoints. | P2 |
| `src/app/bug/closure_gate.spl` | Existing pure closure evaluator: exact pre-fix RED, adjacent prevention case or reviewed exception, post-fix GREEN on required backends, no active workaround, resolved refs and snapshot consistency. Extend, do not weaken. | P2/P5 |
| `src/app/bug/workaround_index.spl` | Existing workaround annotation grammar and derived-index owner. Reuse it; validate new annotations and expiry through existing index. | P5 |
| `doc/07_guide/infra/tracking/bug_fix_claims.md` | Existing atomic exclusive claims, 2 h heartbeat/24 h stale policy and pending verification flow; reconcile with implementation. No duplicate concurrent fixing. | P2 |
| `doc/04_architecture/infra/traceability.md`; `config/traceability.sdn` | Canonical evidence eligibility/projection design, RunnerTestDb sole observations writer, trusted policy and immutable snapshots. Source/test enforcement opt-in today; stage rollout by changed roots. | P5 |

### 2.2 Real performance evidence: do not optimize a mislabeled executor

The [Dec 1 Simple JIT/Bun report](https://github.com/ormastes/simple/blob/88615029e13c827d129038fbce80d98b1ae40bac/doc/10_metrics/compiler/simple_jit_bun_performance_2026-12-01.md) identifies Windows RC72 Phase 4 MinGW binary from `cfee5deb62f144289837451fbbd45c94454af84e`, Bun 1.4.5, warm files and fresh process launch timing. All Simple arithmetic JIT requests fell back to interpreter; the recursive fixture failed with access violation 0xC0000005 in both Simple requests. It measured no native-JIT/Bun ratio. The report does not establish the cause or current source behavior. The WSL-share row used Windows executables; it is not a Linux result.

The [Aug 18 ExecIR benefit envelope](https://github.com/ormastes/simple/blob/88615029e13c827d129038fbce80d98b1ae40bac/doc/01_research/compiler/startup_performance/execir_benefit_envelope_2026-08-18.md) reports historical meta-interpreted ExecIR vs tree-walk speedups (~211x loop fixture and ~99x call fixture), with encoding overhead. Both were executed in a Rust-seed test engine context; it is an architectural opportunity, **not** a claimed improvement in today's native release or a C/Bun comparison.

First action: rebuild the pinned source and issue strict execution receipts; record the existing arithmetic and recursion fixtures across actual interpreter, Fast JIT, Optimized JIT, AOT and SMF loader. Track ordinary correctness incidents through the canonical closure workflow; require native route proof before any JIT performance claim. Keep legacy samples with their true identities and outcomes.

### 2.3 P0 inventory deliverable

Trace real execution through CLI classifier → dispatcher → engine → provider → actual artifact. Audit both MCP server routes, existing process observation and resource-cap providers, debugger/spy/XRay, sprof admission, JIT code cache, allocator families, canonical sharded bug DB, SCV/build integration, release wrappers and generated reports. Produce a source-to-contract matrix (source-present/partial/missing/unsupported, actual-invocation proof and qualification verdict). Pin source, compiler and runtime separately; preserve Stage3/4 boundaries. For each duplicate implementation identify authoritative owner, compatibility caller and migration test. Do not add a replacement where an existing owner is adequate.

## 3. Performance contract

Ratios are proposed elapsed times relative to equivalent release Simple AOT on same host, inputs, semantics and thread count, excluding startup for steady-state. Targets are geometric means over representative workloads; report outliers and failures separately.

| Execution mode | Initial gate | Stretch |
|---|---:|---:|
| Typed interpreter | <=10x | 3–5x |
| Baseline JIT | <=3x | <=2x |
| Hotspot JIT | <=2x | <=1.2x |
| Native loader | <=1.3x | <=1.1x |
| AOT | 1x reference | competitive with C/Rust; Go for compile/startup |

Interpreter should beat standard Lua/CPython on equivalent workloads; JIT targets Bun/V8/LuaJIT; loader compared with warmed JVM/native execution. Require actual comparisons, not claims based on architectural similarity. Record cold/warm startup, first result, JIT warmup, compile CPU time, peak private memory, throughput, p50/p95/p99 latency, allocations, binary size and total cost. Warm small CLI startup goal <=10 ms, stretch <=5 ms; measure per OS, no universal guarantee. Run empty main, hello, argument parsing, arithmetic, branch, recursion, allocation, UTF-8, collections, sorting, regex, async I/O, GUI callbacks, MCP requests and build workload. Include long-lived code churn and no-GC/GC modes.

### 3.1 What is enough for scripting?

For a workload with native-equivalent script fraction f and script slowdown r, the application slowdown is approximately (1 − f) + f × r before bridge overhead, assuming all other costs unchanged. Thus 10x dispatch can be acceptable for a configuration file spending only 1% of native time in script (1.09x total); it is not acceptable for a compute-heavy GUI callback or data pipeline. Measure actual call-boundary, serialization, GC and scheduler costs separately.

| Profile | Appropriate engine | Acceptance intent |
|---|---|---|
| Short configuration/shell/build orchestration | ExecIR, cached ExecIR, native libraries | first useful result and small private footprint; 5–10x CPU-only allowed when overall latency acceptable |
| Small GUI event, MCP/LSP interactive handler | ExecIR + selective baseline JIT | no missed responsiveness budget; measure p95/p99 event and queue latency, not just op/s |
| Repeated SimpleScript, compute-heavy request | Fast/Optimized JIT | 2–3x AOT initial, Bun/V8 competitor by comparable semantics |
| Long-running service, native plugin, SSD simulation | Opt JIT/AOT/loader | steady 1–2x AOT performance, stable memory and tail latency |
| Baremetal/firmware | AOT/noalloc | target-native timing, deterministic resource bound; JIT only if explicitly supported |

Bun/V8 are dynamic runtimes; static types can reduce checks, boxing and indirect lookups, but I/O, libraries, allocator, ABI and compiler quality still dominate many workloads. Beating Bun on every program or architecture is not an unconditional promise. Report typed numeric kernels, dynamic interoperability, containers/text and end-to-end cases separately.

### 3.2 Measurement protocol and receipts

Reuse [compiler/loader/script cross-language evidence guide](https://github.com/ormastes/simple/blob/88615029e13c827d129038fbce80d98b1ae40bac/doc/07_guide/infra/testing/compiler_loader_script_crosslang_performance.md) and existing startup/size, cross-language and interpreter/JIT scripts. This proposal adds columns and fixtures without relaxing its strict admission; existing stronger checks remain. The [asserted-statistics bug](https://github.com/ormastes/simple/blob/88615029e13c827d129038fbce80d98b1ae40bac/doc/08_tracking/bug/performance_receipts_accept_asserted_statistics_2026-08-24.md) records prior source fixes and pending qualification: a signed report alone was insufficient. Recompute statistics from complete raw samples, validate exact output against committed oracle, and bind the canonical Stage4 chain. Preserve paired tool identities and exact raw argv.

| Measure | Required boundary/experiment |
|---|---|
| Empty main, Hello, arg consume, arg greeting | direct process spawn → entry/first output/exit; cold artifact (document cache state) vs warm-files fresh launch; native/cached/source separate |
| Parser/type/MIR/bytecode/cache | non-overlapping stage times or explicit nested spans; total critical path must reconcile |
| JIT | first call, baseline compile/link/publish, promotion and OSR/deopt events, warm-up trace, steady windows |
| Loader | mmap/metadata/relocation/init, first callable function, validated cache hit vs miss, long-lived generation churn |
| AOT/build | cold full, warm no-op, incremental edit, actual compiler/linker CPU, object bytes, final closure; SCV/lock/cache separate |
| Resource | total/peak resident, private/commit, live heap, executable cache, threads/FDs; missing metric explicitly unavailable |
| Services | offered vs completed load, queue wait, wall latency, p50/p95/p99 and rate, timeouts/errors, cancellation/reap latency |
| Diagnostics | same artifact/profile/workload paired off/minimal/sampled/full; compare overhead and feature closure |

Interleave A/B trials with recorded random seed; use independent process repetitions, pinned binaries, same work/semantics, CPU/thermal/host load and filesystem context. For initial engineering smoke use >=10 independent launches; release use >=50 or existing stronger requirements; 100+ for useful p95 and 1,000+ service samples for p99 where feasible. Report count, raw observations, estimator (nearest rank if existing), median/p95, paired confidence interval and outliers. Small sample p99 is not a robust estimate; state sample limits.

Warm JIT must mean repeated work inside the same process. Store chronological samples; classify steady/stable, unstable, or not established rather than discard a fixed number blindly. Compare total latency-to-work over 1/10/100/1,000 operations in addition to warm throughput. Distinguish measurement setup from product work; count failures and timeouts in denominators; do not optimize only green samples. Test output from input-dependent work so constant folding cannot remove the intended algorithm. Verify explicit mode and fallback=false per timed sample. Benchmark native comparators on the same OS/CPU where available; QEMU and cross-emitted images are separate lanes.

Raw receipt: RunId, snapshot, exact compiler/runtime/benchmark executable digests, target/CPU feature mask, bootstrap stage, requested and observed executor/provider/tier, cache status, configuration/witness hash, timing boundaries, raw work/output digest, check verdict, warmup sequence, errors, RSS units and scope, environment and diagnostic profile. Gate fails closed for missing/mismatched identity, fake PASS, incomplete samples, missing checksum, fallback or unsupported mode. A source hash is not the binary hash.

Historical comparison for context: [Sep 2 Apple M4 report](https://github.com/ormastes/simple/blob/88615029e13c827d129038fbce80d98b1ae40bac/doc/10_metrics/compiler/simple_python_bun_interpreter_cpu_2026-09-02.md) reports seed interpreter 2.3–5.0x slower than Bun, 13–14x faster than CPython on three integer workloads, but coarse timing and non-Stage4 provenance; useful to choose fixtures, not claim current speed. The Dec 1 RC72 evidence likewise cannot qualify native JIT.

## 4. MDSOC architecture

```mermaid
flowchart TD
  F[Shared typed frontend] --> M[HIR / MIR and semantic contracts]
  M --> P[Optimization provider registry]
  P --> I[Interpreter]
  P --> J[JIT]
  P --> A[AOT / loader]
  I --> R[Runtime fault and telemetry facade]
  J --> R
  A --> R
  R --> W[External supervisor]
  MCP[MCP / LSP / Caret / SPipe] --> W
  W --> B[Local bug-report library and spool]
  B --> S[Optional report server]
  S --> G[GitHub issue adapter]
  B --> T[Regression registry / SSpec]
  T --> CI[CI and release gates]
```

Separate capsules: execution semantics, optimizer providers, profiling, fault policy, platform process supervision, incident schema/storage, transport, regression policy and MCP adapter. Use existing module locations where possible. Core runtime depends only on lightweight fault/event interfaces; no HTTP/GitHub/database dependency in interpreter/JIT/AOT or baremetal. Server and external supervisor can be separate native programs. Static link essential functionality; load optional heavy diagnostic/optimizer providers through existing backend isolation model. Pure Simple for shared code, narrow platform FFI for process ownership, clocks, dump/allocator mechanisms. No allocation runtime uses fixed-size records and caller-owned buffers. MDSOC lint denies reverse dependencies and direct platform calls outside adapters.

### 4.1 Module placement and dependency rules

These are ownership assignments and proposed extension points, not a request to create every named module immediately.

| Layer | Existing anchor / preferred placement | Responsibility |
|---|---|---|
| Common value model | existing `std.common.process`, traceability and runtime-family contracts | immutable ExecutionId, deadlines, observations, incident headers, outcome enum, unit types; pure, no host IO |
| Semantic optimization | `src/compiler/60.mir_opt`, existing provider manifests | typed facts, cost/target eligibility, deterministic pass planning |
| Executable IR | `src/compiler/95.interp/execir.spl` | compact validated instruction representation and interpreter |
| Adaptive policy | existing `tiered_jit.spl` then compiler-common owner if necessary | tier selection, profiles, budgets, compile admission; no app/server deps |
| Code publication/linker | existing `src/compiler/70.backend/linker`, common linker contract, runtime loader | symbols, relocations, callable generation ownership, cache validation |
| Fault policy | existing fault_detection/WatchdogManager/execution_guard | execution context, safepoint checks, cancellation, recursion guard |
| Process adapter | `std.nogc_sync_mut.io.process_ops` + existing HAL/FFI | owned process lease, capability, bounded IO, observations, collection |
| Supervisor application | existing launch/build/worker owner; optional separate native supervisor | external supervision policy, evidence and durable spool, restart policy |
| Incident library | optional hosted runtime-family library | bounded local occurrence capture/ingest; no GitHub dep |
| Canonical bugs | shard-aware database and closure_gate, workaround index | BugId, claims, state transition and verification authority |
| Evidence | RunnerTestDb / std.common.traceability | test observations, eligibility, revision and scope; immutable outputs |
| Report server | optional application service | aggregated occurrences, redaction, search, outbox; never core runtime dependency |
| MCP/LSP/Caret/CI | existing SDK, registered tools, SPipe, CLI | read-only projections and authorized use of existing bug APIs |

Distinguish logical owner from physical library. Use MDSOC capsule manifests, family checks and imports to ensure common/noalloc cannot drag network/storage/GC or optimizer-provider dylibs into minimal binaries. Supervisor/reporter can themselves be AOT-compiled through qualified native lane. Backend-specific heavy diagnostics are optional providers, not mandatory frontend linkage.

### 4.2 Proposed typed interfaces

Use actual Simple naming/types during implementation; these are contract sketches, not supported syntax/API claims.

```text
ExecutionContextV1 = { execution_id, parent_id?, session_id?, generation,
                       cancellation, deadline?, resource_budget, trace_handle }
ExecutionResultV1 = Completed(ValidatedResult) | Cancelled(Cause)
                  | Failed(FaultSummary) | Unavailable(Capability)
EngineReceiptV1 = { requested, actual, provider, artifact_id, cache_status,
                    fallback_reason?, semantic_revision, terminal_outcome }
Observation<T> = Known(T, provenance) | Unavailable(reason) | Invalid(reason)
ExecutionPolicy = { deadlines, progress_rules, ownership_scope, budget,
                    diagnostic_profile, restart_policy, reporting_policy }
```

No sentinel zero for missing metrics. Never infer actual mode from a request. Cross-tier calls share types and ABI where validated; preserve language error/overflow/UTF-8/lifetime semantics. The lightweight observation facade writes bounded events without allocations in noalloc profile. Never put full file paths, source, user arguments or runtime dumps into default trace events.

## 5. Execution design

### 5.1 Interpreter

The existing [startup architecture](https://github.com/ormastes/simple/blob/88615029e13c827d129038fbce80d98b1ae40bac/doc/01_research/compiler/startup_performance/startup_perf_architecture_2026-08-17.md) already proposes ExecIR tiers 0A/0B, fast and optimizing tiers, optional aspect loading, segment-based SMF and shared caches. Treat the following as its completion and reliability qualification, not a fifth execution engine.

* Benchmark parse/typecheck/lowering separately from dispatch. Cache immutable typed bytecode keyed by source/module dependency hashes, compiler/runtime ABI, language settings, target and semantics. Reject stale entries.
* Expand existing ExecIR, not a second bytecode design: add appropriate float, checked typed operations, calls, arrays/objects, UTF-8 and supported FFI in independently verified slices. Resolve local/global/function identifiers and field offsets in lowering; unbox statically known types. Keep AST/MIR interpreter as reference/fallback, with explicit actual-mode receipt. Avoid dynamic semantic shortcuts.
* Use register widths/index encodings selected by measured cache behavior; compare current fixed four-i64 words, a compact encoding and predecoded executable form. Low branch cost can trade against instruction/constant memory. Only change encoding with schema version, validation, compatibility and measured improvement.
* For dynamic operations, use bounded side caches (site ID + type/revision guard) patterned after adaptive interpreters; immutable shared code bytes, execution-local feedback where possible; invalidate at revision change. Avoid per-op allocation, repeated hash lookups, repeated checks proved invariant and per-op error text creation.
* Keep native library intrinsics shared with AOT; call via validated typed ABI, not per-element conversion. Batch data transfer to libraries/UI, measure crossings and string conversions. Simple uses native UTF-8 text; any JS UTF-16-observable semantics or external encoding must be preserved at explicit boundaries.
* Profile opcode pairs before introducing superinstructions; avoid oversized dispatch tables and instruction-cache regressions. Reuse call-frame/arena storage with explicit ownership; never reuse externally retained objects.
* Batch safepoint polling (loop backedges, function entries and long operations); no wall-clock syscall on every opcode. Preserve existing 1,024 polling idea as starting stride; derive elapsed latency bound under slow ops, insert checks at mandatory boundaries and before/after cancellable native calls. Native blocking calls need provider timeout/cancellation or external process ownership. Bounded poll count alone does not bound wall time.
* First verify recursion guard, call ABI and arithmetic/date/text conversions against reference. Mark unsupported instructions; no silent zero/missing result. Benchmark lowered hot path and total preparation cost separately.

### 5.2 JIT / loader

* Share MIR pass registry, cost classification, target lowering, symbol/relocation and native linker services with AOT; profile via existing spy/sprof interfaces rather than another profiler.
* Baseline tier compiles quickly with low-cost passes, optimizing tier uses sampled hotspots and medium/high budgets only when predicted remaining runtime savings justify compile cost. Budget formula: expected remaining calls times saved time per call > compilation cost plus cache/memory cost.
* Optimize typed arithmetic, direct calls, constant folding, redundant checks proved safe, escape analysis, loop-invariant motion, bounds-check elimination with proofs, SIMD and allocation elimination. Never weaken required language checks to win benchmarks.
* Validate MIR after transformations in diagnostic builds. Shared semantic differential tests for interpreter, JIT tiers, AOT and loader. Record optimization pass/provider version and selected CPU features.
* Compile asynchronously with bounded queue and process/CPU budget; coalesce same function/revision/target; cancel stale work. Queue saturation leaves the current valid tier running. Baseline may compile synchronously for tiny work only under measured budget.
* Use same typed MIR/ExecIR identity, not repeated source parse via current source bridge. Compiler issues typed analysis/semantic proof handles. Imported sprof is observational only. No source rewrite is admitted merely by counters or names.
* Choose Interpreted (ExecIR), Fast, Optimized as semantic tiers; provider may be Simple-native, Cranelift or LLVM only where admitted. A cheap baseline emitter can be evaluated after existing fast lane is functional, borrowing V8's cheap bytecode-to-native idea without adopting JavaScript speculation unnecessarily.
* Publication at safe boundaries with a generation descriptor retaining actual executable pages, data/GOT, relocations, unwind metadata, stack maps, callbacks and call targets as needed. Use common frame ABI and explicit on-stack replacement/deoptimization mappings; unsupported OSR leaves old code running and promotes future calls only. A byte-buffer pin is not proof a callable mapping survives.
* Retire code only after active frames, references, callbacks and asynchronous tasks leave; use a proven reclamation protocol with bounded pending retirement. Cap executable code, metadata, profiling and cache sizes. On saturation stop promotion or retire safely, never reclaim live code. Use supported OS executable-memory policy. Record generation publication/retirement, active frame count and lifetime receipt.
* Loader reuses profile and optimizer to replace eligible native functions while preserving revision semantics and ABI. No native-code hot replacement on unsupported hosts; report unsupported state explicitly.

### 5.3 Adaptive policy, cache and convergence

Define a conservative payback: expected remaining work × (estimated time per unit in current tier − estimated time per unit in proposed tier) must exceed compile + queue + linkage + publication cost plus a configurable margin and memory cost. Estimates derived from profile windows with confidence and bounded history; require minimum work/call/backedge threshold, hysteresis, cooldown after invalidation and failure backoff. If a cost estimate is unknown, favor correctness and the cheaper tier. For example, a 2 ms compilation saving 0.5 μs per call requires >4,000 future calls just to break even before overhead. Short scripts should normally avoid high-cost tiers.

Use numeric entry/backedge counters and low-frequency sampling; per-worker sharded counters rather than a global contended increment. Enable richer Spy/XRay or sprof selectively with declared budget. Never attach profile evidence as semantic proof. Config per OS/CPU/engine and workload class; no universal hardcoded thresholds.

AOT/loader cache uses authoritative witness from existing NativeModuleCacheWitnessV1 design. Include schema/version, complete parse-time source and selected dependency interface/resolver/layout facts, compiler/runtime ABI, target/CPU flags, provider and options, runtime family, optimization and debug policy; profile identity for profile-specific generated output. A cheap stable hash may locate candidates; complete validated witness determines reuse. Negative module-resolution entries carry explicit "present miss" and context generation; invalidate when candidates change (existing guide). Publish manifest/receipt after finalized artifact via existing atomic owner; no partial hit. Bound memory and disk; evict only unused generations, use quotas and measure hit/miss benefit. Persistent JIT artifacts require supported ABI/format and qualified code admission; otherwise cache IR only.

Test all eligible modes on compact-vs-reference ExecIR, calls, checked arithmetic and errors, exception paths, FFI, recursion depth, load/unload, revision invalidation, 1,000 generation cycles, concurrent promotions, cancellation during compile and stale-cache invalidation. Hold out representative PGO workloads; do not tune only benchmark fixtures.

### 5.4 AOT

* Fast compile mode: cheap canonicalization, incremental file/module cache, reuse target-independent results. Release mode: expensive optimization, LTO/PGO only when measured worthwhile; avoid duplicate backend passes. Diagnostic mode: verifier, symbols, sanitizers on supported native backends, contracts and trace IDs.
* Preserve host-only Phase3 and full Phase4 provider model from prior plan; verify effective build definitions and actual artifacts. File-based incremental builds, libraries not unnecessary shards, use the pure Simple linker owner for common relocation/layout/symbol closure; share linker with loader/JIT where semantics match.
* Learn from ThinLTO summaries/parallel backend cache and PGO: bounded cross-module import cost, expensive passes only release/diagnostic selection, validate profiles against exact source/ABI and holdout workloads. Optimize size and startup layout in tandem; startup entry, critical symbols and hot blocks are measurable.
* In baremetal/noalloc, avoid any dependency on hosted services, asynchronous compilation or heap. In all profiles preserve unwind/stack metadata needed by supported diagnostic builds; compare output correctness and bootstrapped toolchain equivalence. Do not add report server to minimal binaries.

## 6. Unified watchdog and lifecycle

Two independent layers:
1. In-process cooperative cancellation: per-job monotonic deadline, cancellation token, progress counters, last stage and bounded event buffer. Child budgets inherit remaining time; heartbeat is not progress.
2. External supervisor: extend existing ProcessObservation V1/V4, native-owned process V3 opaque lease, process governor and process_run_bounded. Observes exact owned process identity (PID plus creation identity or OS handle), process tree, exit status, resource usage and protocol health even when runtime crashes or is blocked. Never terminates unrelated processes by process name. Do not duplicate process-spawn/collect HAL.

Ownership is hierarchical (service session → request → owned worker → descendants). An ExecutionContext owns recursion counters, guard, deadline and cancellation, not a global singleton. Child deadline = min(parent remaining hard deadline, requested deadline), with checked monotonic arithmetic and independent cancellation state. Starting a nested job cannot reset or disarm its parent or another session. A guard releases exactly once across success, language error, early return and cancellation; catastrophic process death is handled by supervisor. Reuse current WatchdogManager with capability-admitted host adapter and deprecated compatibility wrappers until migration. Seed timer and native C environment recording are different capabilities; neither implies actual deadline enforcement for native AOT.

Maintain four explicit clocks: launch/handshake; queue residence; execution deadline; shutdown/reap. Store UTC wall time only for audit; use monotonic elapsed for deadlines. Clock/suspend/host-pressure anomalies carry separate infrastructure context. Heartbeat means control loop is responsive, not application work. Progress is monotonic work units or meaningful stage changes. Never extend past hard upper bound; do not treat idle healthy stdio as hang. Report a timed-out computation without classifying it as a defect until expected-vs-actual policy is considered.

State machine:

```mermaid
stateDiagram-v2
    [*] --> Starting
    Starting --> Ready: handshake admitted
    Starting --> Cancelling: startup deadline
    Ready --> Running: work accepted
    Ready --> Collecting: session EOF
    Running --> Waiting: declared bounded wait
    Waiting --> Running: progress
    Running --> Collecting: result or death
    Waiting --> Collecting: death
    Running --> Suspect: no progress
    Waiting --> Suspect: deadline
    Suspect --> Running: valid progress before limit
    Suspect --> Cancelling: deadline or confirmed stall
    Running --> Cancelling: cancel or cap
    Cancelling --> Collecting: cooperative exit
    Cancelling --> Terminating: grace expired
    Terminating --> Collecting: process exits
    Collecting --> Finalized: outcome and cleanup receipt
    Finalized --> [*]
```

The session supervisor may retain Ready across many job completions; the diagram describes an owned-job lifecycle. A single terminal outcome is committed atomically per execution attempt; a normal-response/cancellation race has an explicit winner. Late completion is diagnostic only, not a second terminal result. Cleanup failure remains a distinct required observation; a result can fail admission even with valid output if process ownership was not retired. A durable occurrence is generated for unexpected/failing outcomes, not automatically for all valid user cancellations. Retries start a new ExecutionId linked to the original. No infinite wait on a fault reporter.

| Detection | Evidence / behavior |
|---|---|
| Crash/abort | Exit reason, exception/signal, build ID, bounded last events, optional restricted dump |
| Unexpected death | Supervisor detects exit or lost child; distinguish external kill, OOM if evidence available, unknown otherwise |
| Wall timeout | Monotonic hard budget; cooperative cancellation then bounded grace; terminate owned worker/tree if configured |
| Deadlock / stall | No meaningful progress plus active work and phase-specific threshold; capture wait/stack evidence where supported |
| Livelock | CPU active but stage/iteration/result progress stalled; do not classify solely by CPU |
| Silent success | Exit 0 without required output/artifact/protocol response fails |
| Memory leak | Post-warmup retained memory slope and allocation/resource ownership evidence, not RSS alone |
| Resource leak | Handles/FDs, threads, child processes, timers, mappings, JIT code and pending requests |
| Slow regression | Compare stage latency and throughput against pinned host baseline; distinguish environmental pressure |

### 6.1 Starting supervisory policy (configurable)

| Limit | Starting proposal | Interpretation |
|---|---|---|
| Active service observation | 1 s cadence | event/wait-driven where possible; no continuous busy poll |
| Build/soak resource sample | 5–15 s | record requested/actual sample interval |
| Small interactive job | 30 s hard maximum unless explicitly classified long job | operation-specific budgets; LSP diagnostics preserves existing 10 s |
| Cancellation grace | 2 s | cooperative stop and output drain |
| Forced termination grace | next 3 s | owned scope only; then report cleanup unavailable if unverified |
| Long build stall | 5 min no meaningful progress | warning/escalation, classify stage and CPU/IO before action |
| Memory | warn at 80% of configured cap | OS-enforced limit where supported; distinguish soft pressure from hard boundary |
| Restart | capped e.g. 3 in 10 min, backoff | only supervisor-owned, restart-safe service; no implicit replay of side effects |
| Output | bounded per stream and aggregate | retain truncated marker/digest/count; drain or terminate according to declared policy |

Existing defaults may be stronger and are retained until compatible evidence justifies a change. User-defined long operations need explicit hard ceiling; progress cannot reset it indefinitely. Externally observed limits do not depend on target cooperation. If a hard cap or tree retirement is unavailable, expose capability; strict CI must reject the lane rather than pass uncapped. Distinguish timeout from valid cancellation, child crash from OOM (requires OS evidence), host outage from product hang.

Use OS/service manager for supervisor's own liveness where deployed (e.g. systemd service watchdog). Supervisor exit, missing monitor capability, invalid policy, or failed spool writes are explicit infrastructure states. Do not blindly restart MCP stdio; its client owns session reinitialization. A worker can be replaced if session semantics permit. A service can be restarted with recorded reason, budget and backoff; never automatically rerun non-idempotent tools.

### 6.2 Resource ownership and crash capture

Extend existing process-owned start/poll/cancel/result/collect/release and bounded stream contracts; verify provider support by runtime family and OS. Bind owner before child execution can create descendants where OS permits. Use process handles/leases not recycled PID alone, and verify exit and pipe closure separately. Drain bounded outputs asynchronously; cancellation first, bounded termination of owned scope if authorized by configured policy; collect/close/reap. Child exits but retained descendant or pipe open is cleanup incomplete, not success. Avoid host-wide kill scans. Existing broad resource monitor may remain a distinct administrator control, not a job-level prevention mechanism.

Crash path: record tiny fixed fault summary (engine/site/revision, execution ID, monotonic sequence, signal/exception category if safely available). No allocation, locks, network or symbolization in failing handler. External supervisor captures OS result, retained event tail and optional approved dump; preserve build ID and matching symbol/code-generation maps for offline symbolization. Abrupt death may leave no in-process evidence, hence supervisor source. Out-of-process capture patterned after Crashpad; process-memory dumps opt-in restricted diagnostics, never automatic public reports. Baremetal uses preallocated ring and reset reason/host collection when available.

Profiles **off** (no optional telemetry; mandatory safety/semantic checks preserved), **minimal** (terminal outcome, counters), **sampled** (stage/resource metrics) and **full** (targeted traces, diagnostic symbols, sanitizers, CI). Select at build/runtime through existing provider/Spy policy; no per-op string format, network or tracing branch in off profile where physically removable. Verify profile overhead with exact paired artifacts. Log bounded numeric records; format at collection boundary.

## 7. MCP / LSP integration

* Keep existing launchers and SDK; add supervision at actual process-owner boundary (client/launcher or supervised worker). One isolated stdio session per independent client; pooled persistent server only for explicit multi-client transport.
* stdout exclusively protocol; stderr/per-instance logs; protect framing under concurrent requests and diagnostic messages. Standard MCP stdio uses newline-delimited UTF-8 JSON; Content-Length is a Simple/LSP compatibility path, not standard MCP stdio. Pin negotiated framing per connection, preserve compatibility only where explicit, use bounded incremental line/header/body reads and serial writer. Current 64 MiB framed cap is not proof of an equivalent JSONL cap. Test native and source paths separately, Windows GNU/MSVC, concurrent clients, disconnect, EOF, cancel, invalid request and child process cleanup.
* Preserve existing transient per-request allocation scopes and promotion of persistent caches/tool state in `src/app/mcp/main.spl`. Make begin/end and pause/resume/promote balanced on every terminal path; measure per-session retained bytes and exclude legitimate bounded shared state. Ensure no persistent object references released request memory. Do not remove scopes merely to fix symptoms. Audit lazy route's finite iteration ceiling and repeated state; consolidate only after native/source parity.
* Split control loop (read/initialize/ping/cancel/EOF) from tool work queue with ordered serialization of responses. Per-session concurrency negotiated/configured; state-mutating operations keep existing serialization and transaction semantics. Run long blocking/native tasks in supervised owned workers. Map request ID to execution ID, remove exactly once on terminal result, bound queue and per-client memory. No reuse of a request ID while active.
* Track session ID, request ID, operation ID, deadline, queue wait, stage and progress. Apply backpressure with bounded queues, per-client concurrency, max message size and output cap; maintain responsiveness for ping/cancellation/control while long work executes in separate worker.
* Implement negotiated MCP cancellation/progress behavior by protocol version; protocol revision 2025-11-25 documents best-effort request cancellation and progress tokens, later revisions must be read independently. Do not cancel initialize; do not conflate task cancellation and request notifications. A cancellation is not proof of stopped worker. Handle active request and response race with version-specific result rules. Progress events require meaningful increasing units and unique active tokens. On disconnect cancel owned work, close pipes, reap children; do not blindly retry non-idempotent operations.
* Expose read-only diagnostic tools via existing MCP registration: execution_health, runtime_metrics, incident_list, incident_get, regression_status. Administrative actions remain local or explicitly authorized. Provide safe bounded snapshots, not arbitrary dump or environment access. Never require MCP server itself to be alive to detect its death.
* Regression for historical orphan bug: first qualify existing `lsp_process_lifecycle_test.cjs` against an admitted native binary (three tracked cycles, empty EOF, concurrent clients, known descendant test, post-timeout ping). Then exercise production wrapper, retain child identity, initialize, close stdin, verify owned descendants retired; repeat 100 cycles in affected PR/nightly, 10,000 in weekly endurance by capacity. Strengthen fixture wall-clock wait to monotonic and OS identity proof. Verify per-instance logs and bounded process_run_bounded diagnostics timeout; original 48-process attribution remains open.
* Requalify existing `mcp_failure_prevention_spec.spl` and NFR checker; no source-only fallback admitted. Current shell defaults are diagnostic starting compatibility targets, not final SLO. Use portable process supervisor and correlated JSON parser, not grep-only response marker. Report initialize-to-ready, queue wait, request p95, RSS/private metrics, exit cleanup and exact executable digest; unsupported platform is explicit.

### 7.1 MCP/LSP workload and SLO plan

| Test | PR/smoke | Nightly/weekly |
|---|---|---|
| Initialize + tools/list + ping + close EOF | production wrappers, native and compatibility lanes separately | repeat 100–10,000 sessions; 2/8/32 independent clients within host cap |
| Repeated real read-only LSP diagnostics/navigation | valid fixtures and error cases | same repo snapshot, mixed short/long requests; compare cold/warm index/cache |
| Concurrent long job + ping/cancel | cancellation response/version, worker retirement and post-cancel ping | bounded worker pool, saturation, slow-reader and orderly disconnect |
| Idle | no false timeout before actual configured policy | hours idle with subsequent valid request; no automatic singleton/idle exit regression |
| Resource | bounded output and per-session log path | allocation-scope enabled/opt-out diagnostic comparison; handle/child/arena/JIT growth |
| Failure | simulated child exit, cap/deadline, EOF/partial input | repeated recovery, server unavailable, stale generation, concurrent shutdown |

Use ordinary correctness and lifecycle fixtures, not attack payloads. Preserve endpoint acceptance criteria including existing <=1,000 ms startup and <=200 ms p95 small request default on comparable host; stretch <=100 ms startup and <=50 ms p95 lightweight cached operations, explicitly excluding slow tool work. For busy service record interactive ping/control p95 <=100 ms under agreed load, queue and completed throughput; policy values calibrated per platform. Never drop long requests from latency denominators. UI event handling includes application bridge, memory and rendering separately.

## 8. Leak detection and long-run checks

Measure live allocations, arena usage, GC live bytes after collection where supported, private/committed memory, peak RSS, mapped/shared memory, code cache, handles, threads, child processes, task queues and per-session retained objects. RSS may reflect allocator retention or shared pages; do not call it a confirmed leak by itself. For GC, compare equivalent collection phases; for no-GC, verify ownership/arena release and allocation deltas; for noalloc, assert no allocation and bounded static pools.

After warmup and stable workload, sample at fixed intervals; compare equivalent quiescent checkpoints. Initial service test budget: no unbounded growth; investigate sustained >1 MiB/hour private retained growth or >0.1% of budget/hour with repeatable trend; use fixture-specific threshold, absolute cap and resource invariants. The warning threshold is not a universal leak proof: allocator arenas, caches, shared mappings and working set can legitimately fluctuate. Require zero unexplained live children, leaked session handles and completed-job retained request state. Test code-cache churn, hot swap, repeated cancellation, reconnect, parser errors, failed compilation, background jobs and module unloading. Do not mask leaks with periodic restart; restarts are containment and evidence preservation only.

### 8.1 Measurement and endurance experiment

1. Start exact admitted binary, record allocator and runtime family, observe baseline after setup; use a no-work control session and 15–30 min representative warm-up for long test (report if still warming).
2. Execute fixed repeated batches with equal mix/size, sample live/active/resident/retained/private/commit/caches separately as available. Include checkpoint after each session close with workers drained and equivalent collection phase (never force GC in production performance run solely to improve memory numbers).
3. Compare retained bytes and resource counts per completed operation **and** per active wall hour. Estimate robust trend (median pairwise or comparable regression), noise band/control and confidence over independent repeats. Use cumulative test time and request count; explicitly handle phase shifts and periodic GC. Do not average away peak or cap violations.
4. Separate bounded plateau, suspected growth, confirmed retained allocation/ownership leak, environmental noise and unsupported telemetry. Review distribution and allocation ownership; promote confirmed leak via bug workflow. If a budget is exceeded CI fails even absent confirmed root cause.
5. Nightly 1–4 h, weekly 24–72 h run mix, plus accelerated 1,000 generation churn and 10,000 session cycle count where feasible. Hold throughput constant or report offered/completed counts. Store first/last checkpoint, trend, peak and incident evidence. Run teardown at end and check no unexplained child, handle, queue, allocation or code-generation retention. Run 32-bit pressure and noalloc fixed-pool counters separately.

| Quantity | Interpretation |
|---|---|
| Live allocated bytes | retained objects/ownership at equivalent checkpoints |
| Allocator active, resident, retained | allocator slack/cache and page behavior; not interchangeable |
| Private/commit vs resident/RSS/PSS | different OS/accounting scopes; explicitly name API, units, shared mapping treatment |
| GC live bytes after equivalent collection | compare retained object population, not pre/post collection samples |
| Cache bytes and entry age | legitimate if bounded and policy-obedient; track eviction/retired generation references |
| FD/handle/thread/child/task count | exact ownership balance after job/session teardown; platform availability |
| CPU and stack high-water | sustained load, stack/recursion and scheduler cost; noalloc static pool max use |

For sanitizer lanes use ASan/UBSan/LSan where native compiler support exists; TSan in separate compatible runs; exit-only leak detection cannot establish correctness of long-lived in-process caches. JIT-generated code and Simple-native allocator require explicit supported metadata/ownership checks even if host sanitizers pass. Diagnostic mode can incur significant slowdown; never use it for release speed comparisons.

Profiles: minimal release counters; sampled diagnostics; full debug/CI (ASan/LSan/UBSan where supported, TSan separate run, native allocator instrumentation); leak checks for generated code and Simple-managed memory through explicit runtime counters. Signal/exception handlers record minimal preallocated data only; symbolization, compression and uploads outside failing process.

## 9. Bug report library / server

One versioned IncidentRecord shared across all execution modes. This is a high-frequency runtime occurrence library, **not a second engineering bug DB**. An observation is not necessarily a bug: expected cancellation, user error and configured resource policy can be valid behavior.

| Identity | Scope |
|---|---|
| ExecutionId / AttemptId | One executed attempt; retries are separately identified |
| OccurrenceId | Immutable fault observation/evidence record; idempotent ingest |
| FingerprintV1 | Candidate group, versioned deterministic signature of similar symptoms |
| BugId | Curated canonical sharded repository bug; confirmed attribution separate from grouping |
| RegressionCaseId / RequirementId | Executable witness and invariant IDs resolved through traceability |
| ExternalIssueRef | Repository + issue number associated with canonical BugId, not one per event |

Proposed typed schema (illustrative, adapt to existing SDN conventions):

```text
IncidentRecord
  schema_version, incident_id, occurrence_id, fingerprint_version
  build_id, source_revision, target_triple, runtime_family, engine, optimization_tier
  component_id, rule_id, category, severity, observed_at, monotonic_elapsed
  session_id?, operation_id?, trace_id?, process_identity?, exit_reason?
  requested_engine, actual_engine, provider, fallback_reason?, generation?
  observed_timestamp, supervisor_version, cleanup_receipt, capture_profile
  expected_policy, observed_metrics, last_stage, evidence_quality
  normalized_stack_ids, bounded_event_tail, artifact_refs
  reproduction_test_id?, regression_rule_id?, issue_ref?, status
```

Use semantic IDs/unit types for durations, byte sizes, counts, build hashes; no raw public primitive ambiguity. Optional fields only where unavailable by design. Immutable finalized occurrence + append-only status events; never overwrite evidence with later assumptions. Distinguish observed timestamp (collector clock), occurrence timestamp (producer if available) and monotonic duration. Map event name, severity, trace/span ID, resource and instrumentation scope to OpenTelemetry export optionally; no OpenTelemetry SDK in minimal runtime. Fingerprint from normalized fault category, component, stable function/site IDs and relevant invariant, excluding volatile PID/time/address; include algorithm version. Platform, engine, build and provider are dimensions, optionally grouping qualifiers for known distinct fault classes. Unknown frames yield low-confidence group; identical fingerprint does not establish root cause. Keep raw occurrences linked to grouping candidate; manually verified bug association and audited merge/split preserve originals.

Pipeline: runtime emits bounded event -> supervisor finalizes incident -> local atomic spool (temporary then rename and supported durable directory/file synchronization, crash recovery) -> background bounded sender -> optional central server ingest validates schema, auth and quota -> dedup/upsert transaction -> reports and GitHub adapter. Local mode fully functional offline; retry exponential backoff with jitter and occurrence idempotency key. Cap queue/disk; preserve severity summaries and dropped-event counters; never block target on server/network. Server stores searchable metadata and content-addressed restricted artifacts, updates occurrence count/first/last seen, per-build regression dimensions and status. Reuse existing SDN/DB storage where suitable; high-frequency store is not Git-tracked source.

### 9.1 Crash-tolerant storage and optional deployment

```mermaid
sequenceDiagram
    participant T as Target runtime
    participant W as Owned supervisor
    participant L as Local incident spool
    participant S as Report server
    participant G as GitHub adapter
    T-->>W: Bounded observation / exit
    W->>L: Atomic finalized occurrence
    L-->>W: Durable local receipt
    L->>S: Approved occurrence batch
    S-->>L: Acknowledge persisted IDs
    S->>G: Curated BugId outbox
    G-->>S: Issue reference or pending reconciliation
```

Event capture path: per-worker ring or existing Spy/trace buffer, bounded fixed-size event IDs and counters, terminal summary reserve. Overflow increments dropped event counters (not false success). Collector owns formatting, symbolization, compression and upload. On crash before local durability, report known evidence gap; do not promise lossless capture under power loss/disk failure. Record spool health separately.

Proposed library boundaries: `IncidentSink` for bounded observation; `OccurrenceStore` append/read/ack with quotas; `IncidentProjector` pure normalization/grouping; `BugAssociationAdapter` mediated canonical DB operations. Reuse existing structured SDN and pure Simple storage/messaging mechanisms. Local spool location configurable under existing app data/temp policy (persistent state must not use ephemeral test directory accidentally); unique per-instance segments and atomic writer ownership. Reuse OS atomic write/locking facilities. Replay only committed records; corrupted/truncated records quarantined with report, not treated as empty.

Deployment profiles:
* Local development / embedded host: local incident snapshots and existing CLI/MCP query; no daemon/network needed.
* CI: supervisor writes bounded evidence under existing `build/test-artifacts/`; attach sanitized summary/run receipt to required checks; expire artifacts separately from committed regression source.
* Team: separate self-hosted optional report service, durable store and configurable retention, authenticated ingest for designated builds; report UI or CLI reads same projection.
* Centralized: same versioned API; use existing service auth and storage provider; all high-rate occurrence writes stay out of git. Shard by project/tenant as needed; no project mixing by default.

Proposed service APIs (read/ingest only unless existing bug authorization permits): batch occurrence ingest with per-record status, grouped list with capped pagination, occurrence metadata/read by ID, authorized evidence links, health/spool metrics. Idempotency scoped by project + occurrence ID; mismatching payload for same ID flags conflict, not overwrite. Ack only after committed ingestion. Separate bounded ingest worker and GitHub dispatcher, so slow GitHub cannot stall collection. Backpressure, exponential jitter retry with maximum delay/rate and operator-visible dead letter. If disk cap reached, keep critical summaries, expire approved low-priority data per policy, increment loss counters; never pretend every report survived.

Privacy: default local-only; allowlist metadata, redact secrets and user content before export, no full memory dumps or environment values by default. No default capture of raw MCP tool arguments, source, proprietary firmware, workspace path, API keys or user data. Public issue text uses summarized ordinary bug evidence. Review artifact visibility and retention; optional restricted dump upload separately approved. Provisional local cap 256 MiB and TTL 30 days, server metadata 90 days (tune per project); preserve approved regression fixtures independently. Authentication least privilege, bounded payloads, TLS, access audit. Server outage must not crash or slow execution. Test redaction and retention at export boundary, not merely UI display. No external publication enabled by this proposal.

## 10. GitHub / local tracking

Local occurrence store is runtime evidence authority; canonical BugDatabase is engineering bug authority; RunnerTestDb is test observation authority; GitHub issues are curated external projection, not raw crash stream. Integrate existing generated report and regression registry; never manually maintain duplicate totals.

**Critical repository constraint:** `doc/05_design/infra/tracking/bug_db_shards.md` documents frozen legacy `doc/08_tracking/bug/bug_db.sdn` plus seal, with new/changed bugs written to `doc/08_tracking/bug/db/<bug_id>.sdn` and its policy-governed .csm seal. The inspected sync BugDatabase exports checked merged-shard loading, atomic/file-lock helpers and canonical save. Legacy async wrapper comments and older README describe earlier monolithic writer; audit all runtime-family callers and migrate to same authoritative shard mechanism. Do not rewrite, reseal or append the frozen monolith. Retain exact ten-column core tables, mandatory difficulty rules and approved side tables. Large occurrence data and test streams stay outside Git; add only schema-approved links/metadata to relevant per-bug shard if necessary. Preserve legacy opaque-tail round-trip and tombstone semantics. Verify seal, ID/stem, table schema, unchanged unrelated shards and deterministic merged view. Generate counts from merged view, not bugs_active alone; missing input cannot become successful zero. Inspect bug-gen/tracking/stats/seed readers explicitly (documented gaps), port projections to checked merged view where supported.

Existing claim workflow: atomic claim, heartbeat at least every 2 h, 24 h stale policy, release/verification-pending disposition. Honor existing `bug-claim.shs` and claim side table; no duplicate fixes by concurrent Caret/LLM sessions. Existing docs and status enum terminology vary; audit actual transition authority and require executable evidence for any verified-fixed state. Publishing an occurrence never implicitly claims or closes a bug.

Default outbound adapter disabled until configured and authorized. One issue per confirmed fingerprint; dry-run preview, human review for public publication, or preapproved private repository policy. Include sanitized symptom, first/last build, supported OS/engine, evidence quality, regression test ID and owner, not raw logs. Link existing issue and update significant transitions only; throttle and reconcile uncertain results. GitHub creation endpoint has no documented exactly-once idempotency guarantee. Use durable outbox keyed by canonical BugId + repository + publication policy, serialize mutations, mark issue with stable canonical ID, persist response, and if response is lost reconcile against existing links/issue data before retry; leave uncertain operation pending manual reconciliation rather than blindly create duplicate. Respect Retry-After/reset, rate limits, conditional GET and bounded backoff. Draft in local preview first. Prefer scoped GitHub App Issues write authorization over broad token; no credentials in target runtime or artifacts.  CI artifacts may expire; store durable minimal test evidence in repository. Mark issue verified fixed only when regression gate passes on affected matrix; reopen on recurrence. Separate issue creation from transport: GitHub scoped credential belongs to adapter, never runtime. No external issues are created by this design task.

## 11. Prevent the same bug from returning

Closed loop: detect -> normalize/report -> classify -> confirm with regression case -> root cause -> enforce invariant -> fix -> verify across execution modes -> CI gate -> track recurrence. A report without root cause remains observed, not fixed.

Regression registry entry: BugId, symptom, root cause evidence, affected component/revisions/platforms, invariant/requirement ID, exact and adjacent test case IDs, guard IDs, verification matrix, owner, status and issue/EADR reference. Use existing traceability and closure evaluator instead of a second status machine. Generalize fixes into reusable contracts, types, lint rules and property tests where appropriate. Never use a comment as the sole prevention mechanism.

### 11.1 Mandatory verified-fix gate (existing contract, stronger admission)

Use `src/app/bug/closure_gate.spl::bug_closure_evaluate_v1` as authoritative pure decision. Its fix contract already asks for:
1. Exact reproducer observed RED before fix at affected source/artifact.
2. Distinct adjacent prevention case or independent reviewer-approved not-applicable exception.
3. Both GREEN on every required backend/target lane at candidate snapshot; no unsupported/skipped/cached/not-run qualification.
4. No active workaround, resolvable proof references, complete index, unchanged bug/head/workaround snapshot when committing decision.
5. Non-fix dispositions (duplicate/invalid/wontfix/deferred/triage) are explicitly **not** verified fixes.

A structural `NotObserved` closure input is not observed execution evidence. Ensure CLI/MCP/server/automation writers cannot elevate it to verified fixed; require actual RunnerTestDb observations with authorized trusted policy and exact context. If pre-fix execution is unavailable, retain pending/appropriate non-fix status under existing policy; do not invent a RED. If historical evidence is used, closure evaluator must verify its eligibility. Fix implementation merged ≠ verification complete. Recheck snapshots atomically before update; race reruns evaluation or leaves pending.

Proposed workflow: collect -> triage -> link/confirm -> existing claim -> exact RED (+ adjacent witness design) -> root fix -> candidate GREEN matrix -> closure gate -> verified fixed -> monitor recurrence. Root-cause confirmation may be conservative; group similarity never closes or auto-fixes. Owner and due date per engineering prevention action; independent review for exception. Recurrence on affected release generates new occurrence and explicit reopen/review transition; preserve prior verified snapshot evidence.

Traceability uses trusted policy outside candidate, immutable planned run set and complete observations. RunnerTestDb is sole observation writer, records every attempt plus incomplete runs. Derived graph/cache can be discarded, last-valid projection labeled as such. CI rejects fake PASS labels, zero assertions, skipped targets, stale results, weaker candidate-edited policy and missing required proofs. Test both must-pass and must-fail control for each new lint/admission rule; use warn/error/off rollout with off avoiding cost where optional. Hard correctness and resource invariants are not optional lint. For exact candidate checks bind source+artifact+environment; if GitHub merge queue enabled include merge_group and authorized check producer. Preserve regression witnesses on supported lanes after bug closes.

Examples:
| Defect class | Durable prevention |
|---|---|
| Orphan MCP children | Owned-process lifecycle abstraction + tracked EOF/reap integration gate |
| Shared per-process log file | Per-session log ownership API + simultaneous-client test |
| Timeout API regression | Architecture/lint rule requiring bounded process API + cancellation test |
| JIT cache use after retirement | Revision/lifetime contract + retirement stress test |
| AOT/JIT semantic mismatch | Shared differential SSpec suite |
| Unbounded queue or cache | Typed capacity, backpressure, resource invariants + long run test |
| False successful build | Required artifact contract and exit/result validation |
| Stale bug report | Generated report freshness and registry consistency gate |

### 11.2 Deterministic testing, formal checks and real-system tests

Adopt FoundationDB-style deterministic simulation for ordinary lifecycle/concurrency fault handling: inject clock, scheduler, storage and process adapter under pure policy, replay same seed, ordered logical decisions, model/configuration and exact binary/source environment. A seed alone cannot guarantee same behavior across different binaries/OS. Simulated failure is not proof of OS-level recovery. Run separate real process, native backend and hardware lanes.

Test classes:
* Pure state/property: state-machine transitions, checked deadline math, bounded queue and ring, exactly-once terminal outcome, immutable evidence, dedup and retry; generate valid ordinary ordering permutations, shrink failing examples to minimal fixture.
* Differential language semantics: reference interpreter vs ExecIR vs strict Fast/Optimized vs AOT/loader; integers/overflow/errors, floating semantics by declared rules, text/UTF-8, structures, calls/recursion, alloc/GC/noGC, async/FFI capability. Compare observable result and required error/side-effect trace, not raw memory addresses. Avoid accidental undefined behavior in comparator languages.
* Controlled fixture: normal/exception/timeout/cancel/EOF, parent death, dead child, invalid/missing output, output cap, clock unavailable, allocator failure, server offline/disk full, stale lease, concurrent clients, late result, leak and resource-cap detection. Only owned local fixture workers; no unrelated process or external system targeted.
* Regression: minimal precise failing test, independently meaningful adjacent prevention test, positive/negative oracle, qualified full-system result on exact candidate; full suite/soak separate from minimal witness.
* Formal: connect prior TLA+/Lean plan where present; model one terminal winner, no orphan ownership if supported provider returns cleanup success, no retirement before generation quiescence, no durable ack before commit, non-lossy idempotent retry under assumptions. State assumptions (finite timeout, bounded callbacks, supported OS guarantees) and fairness/liveness limits. Lean/typed compiler contracts for arithmetic and value/ABI invariants where justified. Models don't prove native OS implementation; integration tests remain required.

Fault classification: observed-only, reproduced, root-caused, fixed-pending, verified, non-fix disposition. For every P0/P1 incident retain first failure, causal evidence, action owner and root-class prevention. Postmortem asks what permitted recurrence, not who caused it. Avoid automatic changes to product code based on unreviewed crash evidence.

## 12. Limited comments policy

Prefer types, named functions, assertions, executable contracts and EADRs. Do not ban all comments; allow non-obvious WHY, invariant, ABI/OS workaround, safety/ownership reasoning, performance constraint or reference to a real bug/ADR where code cannot express the rationale.

Proposed lint:
* Public API documentation and required legal notices excluded from inline comment budget.
* Ordinary implementation comments <=3 lines per non-obvious decision; one stable reference, e.g. `# Invariant BR-0123: each stdio session owns its own logs; clients run concurrently.`
* More detail goes in architecture/design/bug record; exception via named rule, owner and review date. Initial per-file inline comment ratio warning >10% (excluding API docs, generated files, licenses and approved complex algorithms); never delete useful reasoning merely to meet a numeric quota.
* Reject redundant narration, commented-out code, untracked TODO/FIXME, obsolete dates/status claims, pasted bug report or AI-generated essays. Track TODO with real ID; validate bug/ADR references and test existence.
* Existing long historical wrapper comments: move chronology to incident/EADR, retain short invariant and reason at decision point. Do not churn unrelated files.
* Preserve current `@req`, coverage and test-spec metadata semantics; use structured existing metadata, not prose, for machine-enforced traceability. Reuse current workaround grammar, e.g. `# @workaround bug=canonical_bug_id recover=abcdef1 expires=2027-01-15 reason=Temporary provider compatibility` (illustrative ID/revision/date only). For new entries require real BugId, owner, reason, valid reviewed recovery/expiry; validate with existing parser/index, mandate expiry policy and reject active workaround on verified closure. Do not create a second pragma. A temporary workaround must not hide unsupported capability/fallback.
* Example permanent comment: `# Invariant: session owns its log stream; concurrent clients must not share it. See actual BugId/EADR.` Prefer a stable resolved reference in real code, not placeholder. The executable ownership invariant and concurrent-client test remain the authority.
* Comments are counted on changed lines and relevant existing-file context; 10% is advisory diagnostic, never sole reason to remove a meaningful comment. A 3-line limit may be exceeded for complex ABI/safety algorithm by documented exception; do not weaken reasoning to satisfy metric.
* Gate new or changed comments for reference integrity and budget; warn first, then promote precise violations to errors. No auto-generated comments for every bug. Comments do not substitute for regression tests.

## 13. Platform support

| Platform | External process/resource provider | Notes |
|---|---|---|
| Linux | existing owned process provider with process groups/pidfds where available, delegated cgroup v2, proc metrics | pressure vs hard cap, cgroup memory event evidence where available; avoid double-counting shared RSS; test descendants |
| Windows | Job Objects and process handles, private/commit metrics | MSVC/GNU, bind owned job before child creates descendants where supported, handle inheritance and nested-job capability; separate logs, bounded retirement |
| macOS | process identity/groups, task metrics where available | respect permissions, JIT platform policy, verify descendant behavior |
| BSD | platform-specific process facilities, rusage/sysctl | capability matrix; validate each supported BSD |
| SimpleOS | native scheduler/process/resource provider | implement missing capability with explicit unsupported status until verified |
| Baremetal / RTOS | hardware watchdog, monotonic timer, fixed fault ring and host/JTAG/T32 collection where supported | no heap/HTTP required; reset reason retained where hardware permits |

Instrument via HAL and test provider capability. Release profiles must not pull unsupported dynamic libraries or diagnostic server dependencies into noalloc targets. x86-64, AArch64, x86-32, ARM32, RISC-V 64/32 and any other promoted target: independently qualify semantic execution, native JIT mapping, AOT emitted output, executable ABI, memory/clock/provider support. Emission, QEMU execution, real hardware execution and production qualification are distinct evidence levels; not all combinations are supported. Use existing CPU/OS support matrix and target-feature receipt. Windows WSL Linux binary lane is distinct from Windows binary on WSL filesystem. Where process containment is unavailable on a host, disclose weaker capability; no false hard-cap guarantee. SimpleOS and baremetal hardware watchdog support must be proved on actual targets or reported not qualified.

### 13.1 Operational metrics and risk register

| Signal | Owner / expected response |
|---|---|
| Time to detect + time to reap | Supervisor; compare configured sample/grace bounds, record late/unavailable |
| False positive and missed fixture rate | CI; controlled deadline/idle/wait positives and negatives |
| Lost event count, spool age/fullness, oldest pending send | Incident library; alert without blocking runtime |
| Repeat bug rate by qualified release | Bug tracking; compare verified-fix history, reopen/retriage |
| Tier hit/fallback, compile queue, generation retirement backlog | JIT/loader; stop promotion on cap, identify invalidation reason |
| Per-request allocation/live/private slope and p99 | MCP and runtime; root cause by allocation scope, cache, provider |
| Startup retained closure and profile overhead | Build/release; demand-loaded providers, compare off/minimal/sampled |
| Test evidence missing / unsupported matrix cell | CI; qualify or explicitly revise promotion support, not fabricate pass |

Risks: extra instrumentation reducing startup/dispatch performance; process ownership weak on unsupported lane; JIT native routing still unqualified; cache witness cost dominates hit; memory metric false positives; reporter crash/disk cap; duplicate remote issue after uncertain network; bad closure evidence; commenting policy causes deletion of useful constraints. For each, retain compatibility path/feature flags, test support and benchmark before promotion. Rollback must preserve evidence schema and invariants; never roll back to unbounded process lifetime or silently relabel engine. New schema readers versioned, old records readable; migrate one component at a time.

## 14. CI schedule and acceptance

| Lane | Work | Gate |
|---|---|---|
| PR fast | unit/contract tests, interpreter vs AOT subset, MCP EOF/cleanup, comment/trace lint, startup smoke | zero functional failures; modest budget |
| PR affected | changed optimizer/backend differential tests, JIT cache churn, resource lifecycle, performance repeated samples | zero unexplained crashes/leaks; no confirmed >5% regression beyond noise |
| Nightly | all supported engines, 1–4 h MCP/LSP and compiler workloads, sanitizer lanes, seeded property tests | no unbounded growth, missing results or orphan children |
| Weekly | 24–72 h soak, cross-host resource checks, process recycling and long-running service | no unexplained death/hang, no violated resource budget |
| Release | full supported matrix and historical regression suite, deploy exact wrappers/binaries, performance and overhead budgets | explicit evidence for each supported row; block unresolved critical failures |

Benchmark pinned CPU/build/profile and use repetitions and confidence intervals; rerun noise-sensitive failures on same host. Compare p95 as well as median. Track monitoring overhead independently: release with optional instrumentation off <=1% steady-state target vs equivalent prior core, sampled diagnostics <=3% typical target; heavy CI unrestricted but budgeted. Use bounded ring buffers (e.g. 64 KiB per worker configurable) and a global cap; benchmark memory cost. Test watchdog itself with deterministic clocks and benign fixture workers, parent death, output cap, low disk, unavailable metrics, crash during report write, server outage and shutdown races.

### 14.1 Proposed release acceptance matrix

Keep the existing test policy where stronger; new target budgets are staged engineering objectives, not a retroactive claim of currently qualified results. An affected-row failure blocks promotion for that lane. Unsupported lanes are separate from fail, skip or unrun; only explicit supported-matrix updates can alter required lanes with review.

| Requirement ID (proposed, map to existing registry IDs) | Evidence | Pass condition |
|---|---|---|
| EXEC-01 | strict execution route test + receipts | actual=requested for every qualification sample, no hidden fallback, valid results |
| EXEC-02 | differential SSpec and actual backend invocation | same supported language semantics across all execution tiers |
| PERF-01 | cross-language receipt and raw samples | initial tier targets §3, performance regression investigated and no >5% confirmed regression unless approved specific tradeoff |
| PERF-02 | isolated startup, memory and footprint tests | §3 profiles and companion startup/size budgets; no unintended closure |
| WATCH-01 | simulated and actual child outcomes | expected normal/cancel/timeout/death recognized, terminal uniqueness and owned cleanup receipt |
| WATCH-02 | real target timeout and idle-safe tests | deadline overshoot bounded by declared policy + observed platform scheduling tolerance; valid idle stays healthy |
| MCP-01 | real production wrapper lifecycle + requests | exact artifact, expected protocol behavior, bounded queue, timeout and EOF, post-timeout ping where session intended to survive |
| LEAK-01 | repeated checkpoint and soak | no undrained owned workers/resources; bounded retained memory/caches; no sustained above-budget trend |
| REPORT-01 | spool/recovery/ingest fixture | no duplicate occurrence count for identical ID, explicit loss on unavailable durability, no runtime dependency on server |
| REPORT-02 | privacy/export and adapter fixture | no unapproved data export or external issue, uncertain remote operations reconcile or remain pending |
| BUG-01 | existing closure evaluator, real test observations | exact pre-fix RED, distinct prevention or independently approved exception, post-fix green scope, no live workaround; exact snapshot |
| DOC-01 | changed-scope lint/reference controls | resolvable decisions and bug refs, expired workaround detected, no mandatory explanatory text deleted |
| PLATFORM-01 | provider capability + native or hardware receipt | claimed lane actually executes with observed capabilities; unsupported clearly represented |

### 14.2 CI orchestration details

Use existing SPipe/SSpec planning and build/test runner. One immutable manifest selects required cases by modified owners, affected dependency edges and support matrix, not arbitrary test author labels. Build candidate once per lane and pin artifacts; reuse only if proof matches exact source, target and policy. Run jobs in owned process scopes with resource budgets. Always emit partial receipt on infrastructure failure; on skip/unrun mark reason. Never treat all tests filtered out as a passing obligation. Nightly/weekly jobs run beyond PR and keep same evidence schema; schedule with existing CI infrastructure, not a new scheduler. Scale workers by available host RAM/CPU to avoid test-induced host pressure; measure and isolate shared-host noise for performance lanes.

At release, publish a concise generated matrix: requested/actual engine and ABI, capability, build digest, case counts, p50/p95, resource peak/trend, incidents, complete vs unrun and policy version. Store raw artifacts separately with integrity and retention, summary with stable references. Include first-object time, final result, retained file/temp cleanup for build runner. Admission uses trusted checker code, not report-authored verdict. Do not advance support status based on only source-based, seed, or emulated evidence where native evidence required.

First two integration targets: existing MCP/LSP failure-prevention system spec and strict JIT/Bun harness; they directly connect the user's reliability and speed concerns. Do not mark previously documented RED or TEST_BLOCKED lanes resolved until actual qualified runs exist.

## 15. Implementation sequence

Durations are rough engineering estimates, not promised calendar dates; adjust after P0. Sequence by dependency, with optional parallel lanes after shared contract stabilization. Each work package needs named owner, exact candidate, SSpec/traceability IDs, measurement receipt and migration/rollback note.

| Phase | Deliverable and concrete work | Exit gate |
|---|---|---|
| P0, inventory + correctness baseline (about 1 week) | Pin exact release; audit CLI→engine routing, native JIT lane, recursion failure, current Bench harness, ProcessObservation, bug shards and MCP lifecycle. Run existing tests against admitted binaries. | No native speed claims from fallback. Record route/recursive result, qualified or blocked evidence, owner map and baseline. |
| P1, lifecycle/fault foundation (1–2 weeks) | Per-execution guard/deadline, capability checks; existing owned process start/poll/cancel/collect; external supervisor; wrapper EOF/timeout/parallel clients; transient scope cleanup. | Real native deadline and lifecycle tests; no unrelated process operations; no singleton regression. |
| P2, incident/bug pipeline (1–2 weeks) | Bounded local occurrence spool and normalization, optional transport, merge-aware bug adapter, claims/closure gates, generated report, bounded read-only diagnostic MCP projection; GitHub adapter dry-run. | Durable ingest/dedup/failure tests, no legacy DB rewrite, no unauthorized exports, actual evidence before closure. |
| P3, interpreter (2–4 weeks) | ExecIR coverage expansion, semantic verification, register/call/alloc/dispatch improvements, typed cached IR and explicit fallback, measured safepoint latency. | <=10x initial AOT envelope on qualified suite; each change has verified benefit and no semantics or leak regression. |
| P4, JIT/loader/AOT (3–6 weeks) | Strict actual routing, shared compiler-issued typed IR and proofs, adaptive cost budget, native provider selection, shared linker/loader generation management and witness invalidation, PGO/AOT/cache and startup reductions. | Fast <=3x, Optimized <=2x, loader <=1.3x initial envelope; native Bun/JVM/C/Go comparisons with exact per-target evidence, generation churn gate. |
| P5, endurance + prevention (2–3 weeks, overlapping) | Nightly/weekly soak, telemetry/retention calibration, deterministic fixtures and formal model, regression lineage, comment/annotated workaround checks, real CI/platform matrix. | 24–72 h selected long-run results, no violated supported budget, closure and traceability evidence, verified negative/positive controls. |
| P6, release admission | Complete supported matrix, ship profile-selected minimal/runtime providers, compatibility wrappers, docs/operators, migration and rollback. | Trusted candidate-specific checks, no unresolved critical failure on supported rows; explicit unavailable rows, public claims match evidence. |

### 15.1 First landing series

Avoid large changes that mix performance tuning, telemetry architecture and correctness fixes.

1. **Receipt/qualification PR:** actual execution receipt from final executor, strict JIT route proof and test the normal arithmetic and recursive correctness fixtures; preserve source/seed diagnostic labeling.
2. **MCP qualification PR:** use existing native lifecycle test and production failure-prevention suite; record exact owned process cleanup, independent clients, protocol receipt and timing sources. Any existing failure becomes a canonical linked bug, not a weaker check.
3. **Fault-context PR:** isolate deadline and recursion state per execution, scoped guard finalization and native/seed capability tests. Add adjacent independent-session/nested execution cases.
4. **Process observation PR:** reuse existing opaque owned lease/provider; monotonic wait and bounded output, definitive collected status plus external observation adapters. Keep legacy APIs where compatibility is needed.
5. **Occurrence storage PR:** local bounded store and deterministic fingerprints; no network dependency, no schema widening of legacy bug table, tested offline/disk failure.
6. **Tracking projection PR:** merged-view bug counts, evidence admission/writer review, generated report freshness and existing bugdb resource integration. Validate sealed shard round trips, untouched shard and legacy bytes.
7. **Interpreter series:** split ExecIR expansion by independently eligible feature; benchmark a compiled/admitted interpreter, prove use, verify checksum, memory and clock budget.
8. **Compiler series:** integrate typed JIT bridge, shared optimization authority, generation lifetime and cache witness incrementally; each capability only promoted on validated provider.
9. **Service/CI series:** asynchronous MCP control and workers, request lifecycle and retention, diagnostics policy, scheduled endurance and trusted verification gates.
10. **Reporting integration series:** optional team server and GitHub adapter; test local dry-run/uncertain response, require explicit configured authorization before publication.

Owners by capsule: interpreter/runtime, compiler/JIT/loader, platform process HAL, MCP/LSP/Caret, SPipe/CI, incident/bug/traceability. Coordinate via current bug claims and MDSOC boundaries. Preserve rollback flags where optional, but never bypass essential correctness, ownership or cancellation invariants. Keep release profile closure verifiable, and avoid a new mandatory server.

### 15.2 Definition of done checklist

- [ ] Qualified pure-Simple interpreter, Fast JIT, Optimized JIT, AOT and loader receipts for supported lanes; no fallback represented as native.
- [ ] Historical RC72 recursion issue and original MCP orphan observation attributed or honestly pending with exact evidence; existing lifecycle/failure-prevention tests qualified where supported.
- [ ] Startup, throughput, memory and profiling overhead compared on reproducible fixtures; documented unsupported/capability gaps.
- [ ] Per-execution watchdog, external supervisor and owned descendant cleanup work on admitted platforms; timeout, crash/death, cancellation, silent success, leak and resource failures are distinguishable.
- [ ] Long-run 1–4 h / 24–72 h tests retain raw observations/trends and actual process identity; no unbounded cache/retention or unexplained orphan.
- [ ] Bug-report library works offline; optional authorized server and GitHub projection do not alter normal runtime footprint or required correctness paths.
- [ ] Canonical shard-aware bug writer, existing closure gate and RunnerTestDb authority preserved; verified bug has exact and adjacent executable evidence and no active workaround.
- [ ] Limited comments policy distinguishes required documented rationale and tracked temporary workaround; no false semantic guarantees from prose.
- [ ] Cross-target matrix, minimal/noalloc dependency closure and release artifacts independently verified; migration/rollback and operator docs complete.

## 16. References and companion plans

### 16.1 Research comparison and adaptation

References are primary project docs, papers or engineering guidance. The Simple-specific decisions in this plan are engineering proposals; the cited external work does not establish Simple performance or reliability.

| Research/reference | Proven approach / lesson | Simple adaptation |
|---|---|---|
| [V8 Sparkplug (2021)](https://v8.dev/blog/sparkplug) | Low-cost baseline compilation from bytecode and interpreter-compatible frames reduce preparation and tier transitions. | Extend ExecIR/cheap native tier; compatible frame/stack map contracts; measure startup and code quality. |
| [V8 Maglev (2023)](https://v8.dev/blog/maglev) | Intermediate fast optimizing tier between baseline and highest optimization tier addresses warmup vs throughput tradeoff. | Reuse Interpreted/Fast/Optimized semantic tiers; choose backend and pass budget by cost and workload, not duplicate optimizers. |
| [WebKit JavaScriptCore speculation/tiering](https://webkit.org/blog/10308/speculation-in-javascriptcore/) | Multiple tiers and guarded speculative optimization, deoptimization and reoptimization policy. | Use static type facts first; admit speculative paths only with explicit proofs and frame reconstruction; limit churn. |
| [CPython PEP 659](https://peps.python.org/pep-0659/) | Adaptive instruction specialization for dynamic operations. | Specialize typed operations statically; adaptive side cache only for necessary dynamic/foreign behavior. |
| [LLVM ORC v2](https://llvm.org/docs/ORCv2.html) | JIT symbol materialization and resource management model. | Extend shared linker and generation lifecycle; optional provider, not second linker. |
| [LLVM ThinLTO](https://clang.llvm.org/docs/ThinLTO.html), [LLVM PGO](https://llvm.org/docs/HowToBuildWithPGO.html) | Summary-based scalable cross-module optimization, representative profile feedback. | Select pass costs/parallelism, dependency witness, held-out workloads; profile not semantic evidence. |
| [Bun runtime](https://bun.com/docs/runtime), [Bun bytecode caching](https://bun.com/docs/compiler/bytecode) | Fast CLI/runtime and ahead-of-time bytecode caching route. | Distinguish raw source, cached execution and packaged artifact; independent comparison. |
| [Barrett et al., Virtual Machine Warmup Blows Hot and Cold](https://arxiv.org/abs/1602.00602) | Repeated VM runs do not always converge to stable peak performance. | Retain chronological warmup/steady runs and instability; measure latency-to-N operations. |
| [Benchmarks Game measurement methodology](https://benchmarksgame-team.pages.debian.net/benchmarksgame/how-programs-are-measured.html), [Google Benchmark interleaving](https://github.com/google/benchmark/blob/main/docs/random_interleaving.md) | Separate preparation from run; repeat/interleave to mitigate drift. | Actual-engine admission, equivalent work, independent raw statistic recomputation, host context. |
| [The Tail at Scale](https://research.google/pubs/the-tail-at-scale/) | Service tails matter beyond median. | Track queue and high-percentile latencies plus errors under representative load. |
| [MCP lifecycle](https://modelcontextprotocol.io/specification/2025-11-25/basic/lifecycle), [transport](https://modelcontextprotocol.io/specification/2025-11-25/basic/transports), [cancellation](https://modelcontextprotocol.io/specification/2025-11-25/basic/utilities/cancellation), [progress](https://modelcontextprotocol.io/specification/2025-11-25/basic/utilities/progress) | Version-specific handshake, stdio, cancellation and progress semantics. | Pin negotiated protocol and distinguish idle/heartbeat/progress/deadline; keep compatible framing explicit. |
| [Linux cgroup v2](https://docs.kernel.org/admin-guide/cgroup-v2.html), [pidfd_open](https://man7.org/linux/man-pages/man2/pidfd_open.2.html), [Windows Job Objects](https://learn.microsoft.com/en-us/windows/win32/procthread/job-objects) | Process identity and supported scoped resource/lifecycle facilities. | Reuse owned-process HAL, validate capability, report tree cleanup/pressure accurately, no global kills. |
| [systemd service watchdog](https://www.freedesktop.org/software/systemd/man/latest/systemd.service.html), [Crashpad design](https://chromium.googlesource.com/crashpad/crashpad/+/main/doc/overview_design.md) | Service liveness and process-independent crash collection. | External watchdog for runtime and supervisor health, minimal crash-path work, restricted optional dumps. |
| [jemalloc metrics](https://jemalloc.net/jemalloc.3.html), [Apple memory profiling](https://developer.apple.com/documentation/xcode/gathering-information-about-memory-use) | Memory accounting differs by allocator and OS. | Compare appropriate live/private/resident/retained and resource ownership; no RSS-only leak claims. |
| [Clang ASan](https://clang.llvm.org/docs/AddressSanitizer.html), [LSan](https://clang.llvm.org/docs/LeakSanitizer.html), [LLVM testing guide](https://llvm.org/docs/TestingGuide.html) | Diagnostic instrumentation and precise regression tests complement full programs. | Diagnostic lanes plus exact/adjacent SSpec and real-system soak; native support explicit. |
| [FoundationDB paper](https://www.foundationdb.org/files/fdb-paper.pdf), [simulation documentation](https://github.com/apple/foundationdb/blob/main/documentation/sphinx/source/testing.rst) | Deterministic simulation with injected ordinary failures and workload oracles. | Injectable clock/storage/scheduler/process interface, replay exact context, keep real OS tests separate. |
| [OpenTelemetry log data model](https://opentelemetry.io/docs/specs/otel/logs/data-model/) | Structured occurrence/observation timestamps and trace correlation. | Versioned compact local event and export mapping, no heavy required dependency. |
| [GitHub Issues REST](https://docs.github.com/en/rest/issues/issues), [API best practices](https://docs.github.com/en/rest/using-the-rest-api/best-practices-for-using-the-rest-api), [required checks](https://docs.github.com/en/pull-requests/how-tos/merge-and-close-pull-requests/troubleshooting-required-status-checks) | Scoped issue workflow, throttling/retry and exact candidate required checks. | Durable outbox with uncertain-state reconciliation, opt-in publication, trusted check and merge-group evidence. |
| [Google SRE postmortem practice](https://sre.google/sre-book/lessons-learned/), [Google review: handling comments](https://google.github.io/eng-practices/review/developer/handling-comments.html) | Learn from failures and clarify code before adding explanatory prose. | Root-class prevention, reviewed action owner/due date, short why comments with stable references. |

### 16.2 Repository evidence and companion designs

All selected source facts in §2 reference the pinned [release snapshot](https://github.com/ormastes/simple/tree/88615029e13c827d129038fbce80d98b1ae40bac). Historical measurements are separately attributed to their binary, setup and revisions. Important additional owner docs:

- [Existing bug DB sharding design](https://github.com/ormastes/simple/blob/88615029e13c827d129038fbce80d98b1ae40bac/doc/05_design/infra/tracking/bug_db_shards.md): canonical save/merge/seal and documented reader gaps.
- [Existing bug closure evaluator](https://github.com/ormastes/simple/blob/88615029e13c827d129038fbce80d98b1ae40bac/src/app/bug/closure_gate.spl) and [workaround index](https://github.com/ormastes/simple/blob/88615029e13c827d129038fbce80d98b1ae40bac/src/app/bug/workaround_index.spl): regression proof and temporary workaround ownership.
- [Existing process observation owner](https://github.com/ormastes/simple/blob/88615029e13c827d129038fbce80d98b1ae40bac/src/lib/nogc_sync_mut/io/process_ops.spl): versioned observations and native-owned process leases.
- [Existing MCP failure-prevention spec](https://github.com/ormastes/simple/blob/88615029e13c827d129038fbce80d98b1ae40bac/test/03_system/app/mcp/feature/mcp_failure_prevention_spec.spl) and [historical RED evidence](https://github.com/ormastes/simple/blob/88615029e13c827d129038fbce80d98b1ae40bac/doc/08_tracking/bug/mcp_failure_prevention_spec_pre_existing_red_2026-08-26.md).
- Companion Dec 1 plans reviewed: `simple_jit_loader_hotspot_optimization_plan_design_architecture_2026-12-01.md` (pure Simple linker, native receipt, JIT vs Bun / loader vs HotSpot), `Simple_Optimization_Plan_2026-12-01.md` (Stage0 startup, closure/size, common benchmark fixtures). Keep their detailed technical decisions and reconcile overlap through existing authorities. Prior deterministic architecture/TLA+, DSL/backend separation and traceability plans are context; formal changes must reuse their verified owners.

**Final principle:** Faster execution is admissible only with identical supported semantics, bounded resources, trustworthy measurements, process-independent failure detection and durable regression prevention. A crashed or hung MCP must not prevent its own incident from being observed where the supervisor is available. A fixed bug cannot close solely because a comment was added.
