<!-- codex-design -->
<!-- codex-architecture -->
# Simple JIT, Loader and Shared Linker Optimization

## Combined plan, design and architecture

**Date:** 2026-12-01, Asia/Seoul.  
**Repository:** `ormastes/simple`.  
**Branch reviewed:** `release/1.0.0`.  
**Source snapshot:** `ebfbdb137b53164332cf076e97df76fe6a82baf3`, whose commit time is 2026-12-01 13:55:53 KST. This is the fixed review baseline, not a promise that a moving branch remains at this revision. [R00]

**Status:** source-grounded implementation proposal. This document combines the requested plan, architecture, detailed design, target matrix and acceptance criteria. No new runtime benchmark, production implementation, repository commit or universal performance result is asserted by this document.

**Performance targets:** Simple JIT against Bun; Simple loader and cached execution against the Sun/HotSpot JVM lineage. “Sun VM” is interpreted here as HotSpot, using a named, pinned contemporary OpenJDK/HotSpot build for measurement. Java bytecode compatibility is outside this requirement.

## Executive decisions

1. **Make the selected executor real and observable first.** The recent RC72 report measured interpreter fallback under JIT requests. It cannot establish native JIT speed. Correct strict routing, executor receipts and recursion before tuning optimization thresholds.
2. **Preserve three semantic tiers:** Interpreted, Fast and Optimized. Choose Simple native, Cranelift or LLVM providers by qualified capabilities, cost and workload. A provider brand is not a tier.
3. **Use one optimization authority.** Keep semantic rewrites in the existing MIR optimizer. Extract reusable hotspot policy from interpreter-private code; JIT, loader and offline PGO consume it through common contracts.
4. **Share the pure Simple linker's existing machinery.** Keep object readers, symbol closure, relocation evaluation, stubs, veneers and layout under `src/compiler/70.backend/linker/`. Extend the existing `src/lib/common/linker/` contracts. Introduce an explicit public runtime-link facade instead of copying a linker into the JIT or loader.
5. **Give one loader service authority over published code.** Its generation descriptor must retain executable mappings, GOT/data, stack maps, unwind metadata and callers. Existing image-byte pins do not by themselves establish executable-memory lifetime.
6. **Use inexpensive observations by default.** Numeric entry/backedge counters and optional sampling feed the shared policy. Spy supplies selective richer evidence. `.sprof` observations never manufacture typed-MIR, alias or deoptimization proofs.
7. **Treat 32/64-bit and OS coverage as a tested matrix.** A declared target, emitted object, or QEMU result is a distinct evidence level from native JIT execution. Bun comparisons require a runnable Bun on the same target. Other targets receive native qualification and explicit reference baselines.
8. **Exploit reuse across runs.** The loader should recover validated native artifacts and profiled layout without initializing a compiler on a cache hit. Compare this with HotSpot's normal and applicable CDS/AOT-cache modes, not only an archive-disabled JVM.

All work below is proposed unless explicitly identified as an existing source fact. Numerical acceptance targets are engineering objectives, not measured Simple performance.

## Contents

- [1. Recent report and its limits](#1-recent-report-and-its-limits)
- [2. Current implementation and gaps](#2-current-implementation-and-gaps)
- [3. Requirements and success definitions](#3-requirements-and-success-definitions)
- [4. Shared architecture and ownership](#4-shared-architecture-and-ownership)
- [5. Module placement and migration](#5-module-placement-and-migration)
- [6. Contracts and identity](#6-contracts-and-identity)
- [7. Execution routing and native calls](#7-execution-routing-and-native-calls)
- [8. Hotspot observation and admission](#8-hotspot-observation-and-admission)
- [9. Adaptive compilation and tier promotion](#9-adaptive-compilation-and-tier-promotion)
- [10. JIT optimization program](#10-jit-optimization-program)
- [11. Loader optimization program](#11-loader-optimization-program)
- [12. Shared runtime linking and safe publication](#12-shared-runtime-linking-and-safe-publication)
- [13. Persistent cache and invalidation](#13-persistent-cache-and-invalidation)
- [14. CPU coverage, including 32-bit](#14-cpu-coverage-including-32-bit)
- [15. Operating-system and execution profiles](#15-operating-system-and-execution-profiles)
- [16. Benchmark and measurement design](#16-benchmark-and-measurement-design)
- [17. Performance and resource budgets](#17-performance-and-resource-budgets)
- [18. Correctness and formal verification](#18-correctness-and-formal-verification)
- [19. Implementation roadmap and review gates](#19-implementation-roadmap-and-review-gates)
- [20. Decisions, risks and completion checklist](#20-decisions-risks-and-completion-checklist)
- [21. Evidence and references](#21-evidence-and-references)

## 1. Recent report and its limits

### 1.1 The report requested

The matching report is `doc/10_metrics/compiler/simple_jit_bun_performance_2026-12-01.md`. PR **#13268** merged it at **13:36:41 KST on December 1, 2026**, commit `513ea4216e2d4bb825c55f143d82b4dda1fb985e`. This is the report from the recent one-hour window. Its contents remain present in the later review snapshot. [R01] [R02]

The measured Simple executable is **Phase 4 MinGW RC72 built from `cfee5deb62f144289837451fbbd45c94454af84e`**, not a newly built executable from the source snapshot reviewed here. Its SHA-256 is `fa360e85c385cf73235801ac8fc5763ebc194a3a14e9e253e75b505b47c95da4`. The comparator is **Bun 1.4.5**, executable SHA-256 `e06ad0864463c68892ae71a2a64af7eae1585cac5dd9b80bc042f45605587cb1`. Keep these identities in historical evidence. [R01]

### 1.2 What was measured

Windows 11 build 26100, x86-64, Intel Family 6 Model 79; a shared host; nine measured fresh-process launches after an initial launch. Files were warm. Neither a cold filesystem-cache experiment nor an in-process JIT warm-up experiment was performed. The WSL-share pass ran the **same Windows executables** against a different file location; it was not a Linux runtime comparison. [R01]

| Arithmetic fixture | Bun p50 / p95, ms | Simple interpreter p50 / p95, ms | Simple JIT request p50 / p95, ms | Actual Simple JIT-request engine |
|---|---:|---:|---:|---|
| NTFS | 1,888.9 / 9,912.0 | 4,300.9 / 9,025.8 | 3,278.1 / 9,635.5 | Interpreter fallback |
| WSL share | 1,747.1 / 8,309.0 | 1,780.4 / 4,524.0 | 1,761.1 / 3,044.7 | Interpreter fallback |

Arithmetic produced the expected `8386560`. Simple's `fib(20)` runs failed with Windows access violation `0xC0000005` in both requested modes, before a successful sample or checksum. Bun produced `6765`. Explicit threshold-one requests also fell back. The report's source-loading, parsing and HIR windows do not measure native JIT compilation, publication or warm execution, and some windows overlap. [R01]

### 1.3 Consequences for this plan

- There is **no measured native Simple JIT/Bun ratio** in this report. Do not rename the fallback rows “Cranelift” or “LLVM.”
- The large variation and tiny fixtures make these rows unsuitable for estimating long-running native throughput or predicting optimization gains.
- The recursion failure is a correctness blocker. Its error code does not establish whether the cause is ABI lowering, interpreter recursion, a runtime representation error or something else.
- The current source audit and RC72 binary measurements are separate evidence. Later source changes require a rebuilt, identified binary and a new retained run.
- First reproduce both fixtures with strict actual-engine receipts. Then measure compilation, startup, warm-up and steady execution independently.

The existing comparison harness, `scripts/perf/interp_jit/profile-interpreter-jit-vs-bun-python.shs`, provides workloads and an SDN receipt starting point. Extend its evidence contract and share its fixtures; do not create another set of subtly different benchmarks. New measurement logic should use the project's pure Simple tooling, retaining existing platform launch wrappers where needed. [R03]

## 2. Current implementation and gaps

### 2.1 Findings at the pinned source snapshot

| Concern | Verified source state | Required work |
|---|---|---|
| Source CLI routing | `cli_run_file` reaches `interpret_file`; the interpreter driver explicitly builds Interpret options. [R04] [R05] | Resolve an execution request once and dispatch through the selected executor. |
| Execution receipts | The wrapper labels a successful `interpret_file` result as interpreter, although that function can successfully run a validated cached SMF. [R04] [R05] | Return the actual executor/artifact evidence from the final execution owner. |
| Installed native lane | `StaticJitLaneV1` is an existing injectable lane with useful failure diagnostics. [R06] | Reuse it and the backend plugin contracts. |
| Multi-module JIT | The Cranelift static lane selects the last MIR module; its source says earlier modules are not compiled there. [R07] | Compile and link the demanded module/call closure, including recursion and imports. |
| Hybrid execution | Hybrid HIR/MIR code reaches `LocalExecutionManager`, whose current binding imports `app.io.jit_sffi`; this service is interpreter-backed and rejects serialized MIR/native-backend construction. [R08] [R09] [R10] | Remove the compiler-to-app dependency through a lower-layer port and install a qualified native service. |
| Tier 2 | `TieredJitManager` returns early after leaving Interpreted; it explicitly records that no Tier-2 compiler runs. [R11] | Implement compilation, linking, publication and verified entry into Optimized code. |
| Admission | Nonempty `.sprof` source sets `typed_mir` and `safe_deopt`; default tiered registration also sets both true. [R11] [R12] | Separate observations and profitability from compiler-produced validity evidence. |
| Optimizer reuse | A unified optimizer registry, typed MIR passes, cost classes and optimizer identity already exist. Dynamic descriptor routing also has an explicit unresolved-provider failure path. [R13] [R14] | Extend these owners rather than introduce a JIT-only pass framework. |
| Target contracts | `MirTargetContext` and `BackendCapabilityAttestationV2` already distinguish normalization/declarations from attested target/CPU features. [R15] [R16] | Extend their projections to runtime linking, ABI and execution qualification. |
| Spy | The observer wire includes module instance, generation, function/site and context/sequence. Its profile fold indexes only function ID and does not account for lost regions. [R17] [R18] | Correct identity, completeness and time provenance; add bounded streaming aggregation. |
| Bare-metal observation | The emitter has explicit initialization, a fixed ring and disclosed loss; replay is a separate channel. [R19] | Preserve those properties and add sampled counters without conflating replay and profiling. |
| Shared link contracts | `LinkRequestV1`, `LinkExecutionPolicyV1` and `LinkReceiptV1` already live in `src/lib/common/linker/`. [R20] | Add versioned runtime-image/publication projections without changing frozen V1 layouts. |
| Relocations | The linker and loader already share the SMF relocation value oracle; architecture-specific encoders exist. [R21] [R22] | Complete runtime use of admitted encoders and target-aware layout, without duplicating formulas. |
| Object intake | Linker and loader contain distinct `ObjectProvider` implementations. [R23] [R24] | Converge common discovery/read/cache behavior; retain compilation policy as an injected service. |
| Loader services | Heavy compiler/provider/JIT services are created lazily. [R25] | Keep cache-hit and load-only paths compiler-free. |
| Generic instantiation | The legacy `note.sdn` producer was removed; its reader explicitly rejects that route. [R26] | Connect the current generic/cache contracts to a compiler service after validating their producers. |
| Code lifetime | Image-byte pins, mapping ownership and executable retirement are not one connected lifetime contract in the inspected replacement/sweeper paths. [R27] [R28] [R29] [R30] | Fix lifetime authority before enabling concurrent adaptive replacement. |
| Pure Simple linker qualification | The internal linker remains explicit opt-in; source availability and completion-receipt shape are not whole-platform execution proof. [R31] | Reuse the engine without silently changing hosted defaults or bypassing existing target gates. |
| Remote/local JIT scaffolding | `JitBackendOps` includes mock operations and constant results. [R32] | Isolate test doubles; real providers must report Unsupported until implemented and qualified. |

### 2.2 Corrections to earlier assumptions

The small earlier `.sprof` patch generator was a proposed fail-closed change, not a landed integration. The defect remains at this snapshot. Clearing the bridge's booleans is useful but insufficient: default registration also needs correction, and a validated compiler-admission path must exist so useful external profiles can still trigger compilation.

The earlier hotspot planning times were historical measurements under different artifacts and conditions. The current planner source includes a single-pass scan and instrumentation. Reproduce planning cost on an identified current binary before calling it an 85–100× current regression. Source-pattern recommendations remain distinct from semantic proofs. [R33]

No proposed typed-IR implementation should be treated as shipped merely because an old document or spec names it. `src/compiler/70.backend/jit_typed_ir.spl` was absent at this snapshot. Build on the existing MIR representation and verified provider boundary.

## 3. Requirements and success definitions

### 3.1 Product requirements

| ID | Requirement | Acceptance evidence |
|---|---|---|
| REQ-01 | Strict JIT executes qualified native code or returns an explicit error. | Executor receipts, native-entry witness and no-provider/compile-failure negative controls. |
| REQ-02 | JIT outperforms Bun on each claimed overlapping target and workload family. | Same-host paired suite, exact output, retained samples and confidence intervals. |
| REQ-03 | Loader startup/reuse competes with HotSpot, including applicable archive/cache modes. | Matched application milestones, isolated loader spans and cache-hit/miss lanes. |
| REQ-04 | Hotspot optimization serves JIT, loader and offline PGO through shared logic. | Shared policy/pass owner; three consumer integration tests. |
| REQ-05 | Pure Simple linker owns shared linking algorithms. | Public facade, one relocation oracle, dependency graph and output parity. |
| REQ-06 | Both 32-bit and 64-bit targets have explicit semantics and qualification. | Target-specific ABI, lowering, relocation, runtime and native execution suites. |
| REQ-07 | CPU/OS coverage expands without another optimizer or loader implementation per target. | Capability-driven composition; unsupported tuples fail explicitly. |
| REQ-08 | Tier promotion, replacement and eviction preserve active execution. | Concurrent publication/retirement tests, unwind/callback coverage and state-model checks. |
| REQ-09 | Profiles cannot authorize an unsafe rewrite. | Forged/stale/cross-generation evidence is rejected; source-only facts remain observations. |
| REQ-10 | Valid cached native code runs without rebuilding IR or starting a compiler. | Cache-hit receipts with zero frontend/codegen jobs and correct invalidation. |
| REQ-11 | Profiling, compilation and caches respect time/memory budgets. | Overhead and RSS/code-cache measurements; queue and capacity stress tests. |
| REQ-12 | Phase 3 stays local and small; Phase 4 supports optional backend plugins. | Composition closure/size evidence; debug and release plugin qualification. |
| REQ-13 | Bare-metal and constrained OS profiles remain usable. | Bounded/noalloc observation, explicit maintenance compilation or offline PGO, target execution evidence. |
| REQ-14 | Existing language behavior and public entry forms are preserved. | Differential correctness across interpreter, native tiers and loaded artifacts. |

### 3.2 What “faster” means

The goal is a verified result over a declared workload and target matrix. A finite suite cannot prove superiority for every possible program, and a platform where Bun cannot run cannot supply a Bun timing. Preserve the broad portability objective while making every performance claim name its scope.

For latency, define `R = Simple time / comparator time`; lower is better. For throughput, use equal work and report elapsed time or invert the throughput ratio explicitly. A target/workload win requires correct equivalent output and a confidence interval supporting `R < 1`. A proposed product objective is a geometric-mean ratio at or below **0.90** for each primary target suite, with no hidden material regressions. A claim that every mandatory row is faster requires every such row to pass; a suite average alone does not satisfy that claim.

Measure startup, warm-up and steady execution separately. A native cache win is a cache win; an AOT win is an AOT win; neither should be presented as uncached JIT throughput. Likewise, loader timing alone cannot be compared to a whole JVM process and called a VM-wide victory.

## 4. Shared architecture and ownership

### 4.1 Architecture

```mermaid
flowchart TD
    A["CLI and embedding API"] --> B["Execution session"]
    C["Counters, sampling and Spy"] --> D["Profile store and hotspot policy"]
    D --> B
    B --> E["Typed MIR and optimizer"]
    E --> F["Qualified codegen provider"]
    F --> G["Shared Simple runtime-link facade"]
    H["AOT build and cached artifacts"] --> G
    G --> I["Loader publication and lifetime"]
    I --> J["Callable generation"]
    J --> C
```

This is the control/data flow for compilation and publication. Ordinary native calls do not travel through the whole graph. They use a stable callable handle or a qualified direct edge and update only admitted low-cost observations.

### 4.2 Responsibility boundaries

| Owner | Owns | Main consumers |
|---|---|---|
| Common contracts | Target identity, portable IDs, artifact descriptions, versioned requests/receipts and opaque handles | All layers |
| Observer/profile layer | Counts, samples, time domains, loss/completeness, stable profile records | JIT policy, loader prewarming, offline optimizer |
| Hotspot policy | Profitability, cost budget, candidate ordering, retry/backoff | Execution session and loader optimization jobs |
| Existing MIR optimizer | Typed semantic analyses and rewrites, analysis invalidation and pass identity | AOT, Fast/Optimized compilation, cached rebuilds |
| Backend provider | Target machine code, object metadata, ABI lowering, stack/unwind information | Shared linking service |
| Pure Simple linker | Object/SMF intake, symbol/section graph, closure, relocation, stubs/veneers and layout | AOT output, JIT publication, loader |
| Loader publication service | Executable-memory transaction, entry table, generations, leases, rollback and reclamation | JIT, cached execution, module replacement |
| Composition root | Installs static/dynamic providers and OS services; selects supported product profile | CLI, embedded API, remote target executor |

The linker does not decide that a speculative rewrite is valid. The JIT does not own another memory mapper or independently reclaim loader-owned code. The loader requests compilation through a compiler port; it does not become a parser/typechecker.

### 4.3 MDSOC boundaries

Use the existing optimizer, backend-plugin and linker capsule contracts. Implement cross-cutting profiling as a selectable feature whose disabled form is erased. Install adapters once at startup or first demand, outside hot dispatch.

Common layers carry contracts and pure portable data; they do not import app, driver, concrete backend or loader implementation modules. Userland compositions can use the existing MDSOC+ mechanisms. Kernel and driver profiles retain their constrained architecture and noalloc closure. The accepted linker design keeps kernel loader twins with shared golden fixtures; this proposal does not force compiler imports into the kernel. [R34]

In particular, `src/lib/common/linker/` must not import `compiler.common` or MIR types. It carries neutral target/signature/artifact projections. A compiler-side adapter projects `MirTargetContext`, backend attestations and analysis identity into those records; this keeps dependencies directed from compiler adapters to library contracts.

## 5. Module placement and migration

### 5.1 Existing owners to extend

| Existing path | Reuse decision |
|---|---|
| `src/lib/common/linker/` | Canonical cross-layer link contracts; extend by versioned records or companion interfaces. |
| `src/compiler/00.common/backend_plugin/model.spl` | Retain capability attestation and provider origin; add required runtime capability projections. |
| `src/compiler/00.common/mir_target_context.spl` | Retain target normalization and versioned identity framing; add needed data-model projections through the target owner. |
| `src/compiler/00.common/cache_contract/` | Reuse portable references, semantic manifests, generic-template/open-need and admission contracts. Validate production producers before integrating them. |
| `src/compiler/60.mir_opt/` | One semantic optimizer and pass registry. |
| `src/compiler/70.backend/linker/` | One object/SMF/symbol/relocation/layout implementation family. |
| `src/compiler/70.backend/backend/static_jit_lane.spl` | Existing installable native-lane seam. |
| `src/compiler/95.interp/execution/` | Interpreter adapter and session integration during migration; stop treating its private planner as the shared policy owner. |
| `src/compiler/99.loader/loader/` | Existing mapping, services, cache and module lifecycle implementations. |
| `src/compiler/99.loader/hot_swap_pin.spl` | Existing identity/pinning mechanism to connect to actual mapping lifetime. |
| `src/lib/common/trace/` | Shared observation contract and profile aggregation. |
| `src/lib/nogc_async_mut_noalloc/spy/` | Bounded bare-metal trace producer; preserve its replay separation. |

### 5.2 Proposed additions and extractions

These are **proposed paths**, not claims that files already exist. Check the landing tree and reuse an equivalent owner if one has been added meanwhile.

| Proposed location | Purpose | Migration source |
|---|---|---|
| `src/compiler/00.common/execution_contract_v1.spl` | Request, selection, function/loop identity and executor receipt; no concrete MIR or app imports | CLI environment-derived selection and duplicated manager status |
| `src/compiler/00.common/hotspot_contract_v1.spl` | Observation summary, analysis handle, budget and decision records | `tiered_jit.spl` public data |
| `src/compiler/60.mir_opt/hotspot/policy.spl` | Pure profitability and provider/pass selection | Existing tiered hotspot planner and optimizer registry |
| `src/compiler/60.mir_opt/hotspot/admission.spl` | Typed-MIR and guard/state-map admission | Existing analysis-backed specialization logic |
| `src/compiler/70.backend/backend/jit_session.spl` | Canonical compiler-facing session and job control, using injected execution/publication ports | Tiered and hybrid managers |
| `src/lib/common/linker/runtime_image_v1.spl` | Target-bound image/symbol/relocation view and opaque code-artifact IDs | Existing LinkRequest and ObjectCodeUnit concepts |
| `src/lib/common/linker/code_publication_v1.spl` | Publication transaction, callable generation and lifetime port contracts | Loader mapper/hot-swap boundary |
| `src/compiler/70.backend/linker/runtime_link.spl` | Public in-memory link facade over current engines | Existing parser/resolver/relocation/layout owners |
| `src/compiler/99.loader/loader/code_publication.spl` | Concrete publication/lifetime authority | Existing exec mapping, object mapper, generation and hot-swap machinery |
| `src/lib/common/trace/hotspot_profile_v1.spl` | Stable observation projection and bounded fold state | Existing observer profile and `.sprof` adapter |

Do not move all optimizer code into the linker. Share each concern at its natural existing owner. The session in layer 70 depends on common ports; a composition root installs the layer-99 publication implementation, avoiding a new backend-to-loader import cycle.

### 5.3 Extraction sequence

1. Record live importers at the landing revision and preserve externally used facades.
2. Define a small contract from behavior already required by two consumers. Add native/interpreted parity fixtures where representation differs.
3. Route both consumers through the canonical implementation before deleting a duplicate.
4. Move pure policy/identity upward; keep backend-specific encoders and OS memory effects behind their existing boundaries.
5. Require symbol, relocation, error and lifetime parity. Do not use a directory move as a substitute for convergence.
6. Remove compatibility forwarding only after caller migration is complete. Old historical inventories are not evidence that a file is still unused.

The accepted linker design names `gpu_smf/smf_reloc_formulas.spl` as the shared value oracle. Keep that owner during the first implementation slices; a neutral rename may follow a separate, verified migration. [R21] [R34]

## 6. Contracts and identity

### 6.1 Extend existing identity authorities

`BackendCapabilityAttestationV2` already distinguishes Unknown, ConfirmedBaseline and ConfirmedFeatures and records exact attested targets/CPUs/features. A broad descriptor's `JitExecute` declaration is not sufficient. `MirTargetContext` preserves target details and states that normalization is not capability admission. Reuse both. [R15] [R16]

An execution qualification is the intersection of:

`codegen + object/relocation support + ABI + executable-memory service + runtime closure + actual execution evidence`.

Extend qualification with named capability facts such as native calls, exception/unwind support, GC stack maps, loop OSR, guarded side exits, concurrent publication, retained-export leases, relocation kinds and code model. Unknown is a real state and never coerces to supported.

### 6.2 Identity domains

| Identity | Required fields and purpose |
|---|---|
| Runtime observation key | Execution/session ID, module instance, generation, function ID, optional loop/site ID; prevents collisions in one process. |
| Persistent function key | Semantic module digest, stable function identity, generic specialization, language/MIR schema and relevant dependency semantics; permits cross-run profile reuse. |
| Target identity | ISA/subarchitecture, OS, ABI, pointer/data model, endianness, required CPU features, code model and runtime contract. |
| Artifact identity | Semantic/typed-IR digest, provider implementation/version, optimizer identity, target, runtime/sysroot and assumptions. |
| Published generation | Opaque generation/region IDs, callable signature, exact mappings and dependency leases; never a bare address as identity. |

Map runtime IDs to persistent IDs using the exact code/debug map belonging to that generation. Neither a raw PC nor a numeric function ID is stable across executions. Do not compare profiles solely by function name.

### 6.3 Compiler evidence

The proposed `AnalysisHandle` is issued by the compiler analysis owner after checking the typed MIR for an exact semantic/target identity. An imported file or source string cannot construct a trusted handle merely by setting a Boolean. A retained certificate must be revalidated against its producer/version and dependencies; a digest alone is not evidence that an analysis ran.

Admit distinct operations:

| Operation | Required evidence |
|---|---|
| Semantics-preserving baseline compilation | Valid typed MIR, supported ABI/runtime, qualified codegen and publication |
| Static proven optimization | Exact analysis results required by that pass, still valid after preceding transforms |
| Guarded specialization | Static validity plus guard plan and a correct side exit/deoptimization route |
| Loop OSR | Complete live-state mapping at an admitted safepoint and compatible target frame |
| Module replacement | Compatible module/API/ABI identity, initialization/state policy and protected old-code lifetime |

A non-speculative function does not inherently need full deoptimization. The old blanket `safe_deopt` flag should become operation-specific evidence. Source-pattern scans can request an analysis or estimate benefit; they cannot establish aliasing, range, borrow or escape facts.

Represent unavailable analysis as Unknown. The current `jit_var_optimization_facts_none()` includes true defaults for `no_escape` and `borrow_reassign_safe`; those values must not become a future proof shortcut. Convert such fields to explicit evidence states and add missing-analysis negative tests while preserving existing consumers during migration. [R33]

### 6.4 Artifact and link contracts

A runtime code artifact carries code/data sections, exact target/data layout, symbol definitions/imports, relocations with provenance, alignment and branch-range needs, entry signatures, initialization/finalization requirements, and applicable unwind/GC/deopt/observer maps. An ObjectCodeUnit consisting only of name plus raw bytes is insufficient for general cross-module or cross-target publication.

Retain separate representations for executable addresses, serialized offsets and opaque handles. A wire `u64` address field is checked before conversion to a 32-bit target address. On a 64-bit host compiling for a 32-bit target, host pointer width must never silently determine target layout.

### 6.5 Formats and compatibility

New human-readable settings, decisions and receipts default to **SDN**. JSON remains an explicit interoperability export or a pre-existing required wire format. Preserve current `.sprof`, SMF and KPF wire versions; extend through versioned optional sections/records and explicit compatibility rules. Unknown mandatory semantics cause rejection, not best-effort execution. [R20] [R35]

## 7. Execution routing and native calls

### 7.1 One request, one selection, one authoritative result

Normalize direct source, `run`, `-c`, SMF and embedding API requests into one execution request. Resolve explicit interpreter selection, JIT strictness, cache policy, target and backend preference once. Pass that request through driver/session APIs; avoid independent environment reads that disagree about the selected engine.

The executor returns an execution result carrying output status and actual-engine evidence. A wrapper cannot infer the engine from the function it called. Preserve the current CLI forms and expose fallback reasons for automatic mode. Strict JIT rejects unavailable native providers, unsupported ABI/features, compile/link failures and disabled executable memory.

Define three distinct request/evidence cases:

| Case | Interpretation rule | Receipt rule |
|---|---|---|
| Adaptive execution | Cold interpretation and later native promotion are allowed by the selected policy | Report the mixture and any fallback reason |
| Native-required execution | The declared requested program scope, by default all requested user code, must run natively; unsupported reached code fails instead of interpreting | Report the strict requirement and its full scope; never weaken it to a hot-loop check |
| Benchmark native region | A separately declared timed entry/region must be native; setup may use other engines | Report that limited scope; this is not proof that the entire program satisfied a native-required request |

Keep CLI and API semantics identical. Reject contradictory explicit interpreter and native-required selections. Map the existing strict setting to the native-required contract, not silently to adaptive execution. Count actual native entries and interpreted work within each scope; do not label an entire process native because one helper compiled.

### 7.2 Typed native entry

Replace generic `[i64]` packing as the universal ABI with signature-specific lowering and checked call adapters. Cover signed/unsigned integers, booleans, f32/f64, pointers and slices, aggregate returns/sret, closures, callbacks and exceptions according to each admitted signature. A 32-bit target still needs correct language-level i64 arithmetic and calling convention.

Use interpreter bridges at actual tier boundaries. After publication, native-to-native calls should be direct within a stable retained generation or use a stable entry cell for replaceable cross-generation edges. Resolve names once; retain compact numeric IDs and typed handles. Recursive and mutually recursive functions compile/link as a connected unit when required, so internal calls resolve before any entry becomes callable.

### 7.3 Production provider installation

Keep `StaticJitLaneV1` and backend SDK installation at composition roots. The interpreter-backed `jit_sffi` adapter remains an honestly labeled fallback. A real native provider must return an explicit handle/artifact or error; mock loading/register values cannot be accepted in release compositions. [R06] [R10] [R32]

The existing run/execute callbacks do not themselves transfer relocatable artifacts or mapping ownership. Add a versioned compile-to-artifact operation through the existing provider SDK, preferably adapting its object-emission capability. Providers that return only a raw callable pointer cannot enter shared reclamation until they expose an owned code handle and compatible lifetime obligations. For LLVM, prefer object emission into the shared Simple runtime-link facade; if an ORC execution adapter remains, its memory manager must delegate to the publication authority or retain a separately explicit ownership boundary. Never let ORC and the loader independently free the same allocation.

Avoid serializing typed MIR through text for every same-process promotion. Use an owned MIR handle or stable internal representation locally; serialize only when crossing a versioned worker/process boundary. The session retains enough source/IR identity for later optimization without retaining every cold source buffer indefinitely.

## 8. Hotspot observation and admission

### 8.1 Observation modes

| Mode | Mechanism | Intended use |
|---|---|---|
| Off | Instrumentation erased where statically selected | Minimal release/embedded profile |
| Counters | Numeric function and loop counters, sampled merges | Default adaptive JIT |
| Sampling | Periodic PC/call-edge samples using an admitted clock/source | CPU-cost discovery with bounded overhead |
| Selective Spy | Bounded trace bursts for selected modules/functions | Call topology, latency and diagnostic refinement |
| Detailed tracing | Explicit, bounded capture with loss receipts | Debugging and controlled profiling |

Replay continues through its existing separate contract. Full tracing is neither required for JIT operation nor a substitute for deterministic replay.

### 8.2 Hot-path design

Allocate dense counter slots when functions/loops become executable. Use per-thread or per-executor counters with saturating updates and periodic merging. Avoid a shared atomic or text-keyed dictionary update on every call/backedge where the execution model permits local ownership. A threshold crossing sets a compact pending bit or bounded queue entry; it does not parse source, build a pass registry, read a clock, open files or compile inline.

Backedges are essential: a function called once can execute a long-running loop. Before OSR is qualified, discovering that loop can optimize subsequent calls or a separately compiled region invoked at a semantics-preserving boundary; it cannot speed the already running frame simply by changing an entry pointer.

Instrument the actual interpreter call/backedge owner and emitted native entry/backedge points. Do not assume calls nested inside an interpreter automatically pass through a hybrid wrapper's counters.

### 8.3 Correct shared profile aggregation

The existing 96-byte observer wire is suitable for detailed events and already includes identity fields. Preserve V1; do not reinterpret an old event kind as a loop counter. If detailed loop/branch events are needed, negotiate a new version or optional stream with explicit semantics. Counters can use a separate compact in-memory projection and flush into the shared profile store. [R17]

Correct the profile fold as follows:

- Aggregate by module instance, generation and function ID, with context-local stacks.
- Distinguish function entries from completed calls. Record open/incomplete spans separately.
- Treat loss, sequence discontinuity and relevant transition/end events as explicit boundaries. Do not pair an exit with an entry across an unknown lost region and report a precise duration.
- Carry clock domain, units, tick frequency and conversion validity. Preserve raw ticks when conversion is unavailable; never label them nanoseconds merely because a field has an `_ns` suffix.
- Merge only compatible profiles; record sample probability, loss and confidence. Profile absence means unknown, not cold or safe.
- Bound buffers, tables and retained history; streaming folds avoid repeatedly processing an ever-growing event array.

### 8.4 External `.sprof` and loader use

An external profile supplies priorities, frequency estimates and layout hints. Resolve it against the module/function semantic identity, then ask the normal compiler service for any needed validated IR and analyses. Layout-only consumers remain useful even when source/IR is unavailable.

Implement the `.sprof` fail-closed correction and the validated admission route together. Tests must cover nonempty source without proof, default registration, valid compiler-issued evidence, stale evidence, incompatible target and layout-only hot filtering. The loader can prefetch or prepare hot modules from advisory data without claiming semantic proof.

## 9. Adaptive compilation and tier promotion

### 9.1 Tier meanings

| Tier | Meaning | Provider choice |
|---|---|---|
| Interpreted | Correct cold/fallback execution | Existing interpreter |
| Fast | Low-latency native compilation with cheap validated optimization | Qualified Simple native, Cranelift or suitable LLVM configuration |
| Optimized | Higher-cost optimization justified by observed or retained workload benefit | Qualified provider with necessary passes and runtime support |

A cache hit may enter Fast or Optimized directly after validation. A target can have Fast without Optimized, or local interpretation with remote/offline code generation. Advertise that exact state. Do not add a mandatory fourth tier solely because several providers exist.

### 9.2 Benefit model

Use a conservative estimate:

\[
B = \widehat{N}_{remaining}(T_{current}-T_{candidate})
    - C_{analysis} - C_{compile} - C_{link} - C_{publish}
    - C_{interference} - C_{expected\ exits}.
\]

For loops, use estimated remaining iterations and per-iteration savings. For application phases with uncertain duration, use a bounded horizon and lower-confidence benefit estimate. Historical profiles can seed estimates but are discounted when workload identity or phase changes.

Compilation consumes a CPU/time/memory budget even when the arithmetic benefit is positive. Account for queued delay, code-cache growth, foreground contention and thermal limits. Start with measured heuristics and simple backoff; advanced prediction is optional and must justify its own cost.

### 9.3 Job state and publication

Keep execution tier separate from job state. A Fast function remains usable while an Optimized job is queued or running.

```mermaid
stateDiagram-v2
    [*] --> Observed
    Observed --> Queued: admitted benefit and budget
    Queued --> Compiling: worker accepted
    Compiling --> Linking: valid artifact
    Linking --> Initializing: image and metadata validated
    Initializing --> Ready: state admitted
    Ready --> Published: identity still current
    Published --> Retired: replacement or invalidation
    Retired --> Reclaimed: all lifetime obligations released
    Queued --> Deferred: budget or cancellation
    Compiling --> Failed: compile failure
    Linking --> Failed: relocation or mapping failure
    Initializing --> Failed: initialization or migration failure
    Ready --> Retired: stale generation
    Deferred --> Observed: new evidence
    Failed --> Observed: relevant input changed or backoff elapsed
```

Deduplicate jobs by function/specialization, source generation, target, provider and optimization policy. Recheck dependency identity immediately before publication. Stale worker output cannot overwrite a newer generation. A failed optimization preserves valid old code. Retrying depends on changed evidence or bounded backoff, not every subsequent hot call.

### 9.4 Complete Tier 2

Replace the tiered manager's early-return behavior with continued lightweight observation for Fast functions. Compile the Optimized candidate through the shared MIR/provider pipeline; link and publish through the loader service. Increment successful promotion counters only at publication, and record actual entries separately so “compiled” is never confused with “executed.”

Initially permit non-speculative optimization with stable entry replacement. Add guarded specialization only with valid exit maps. Add OSR after live-local, stack, exception, GC and callback state translation is correct. Repeated deoptimization records a reason and triggers hysteresis/backoff rather than an endless compile/exit cycle.

## 10. JIT optimization program

Prioritize measured bottlenecks and algorithm/data-layout improvements. Preserve semantics, including overflow, floating-point behavior, exceptions, effects and ordering. The existing MIR optimizer remains the implementation authority. [R13] [R36]

| Optimization | Implementation direction | Correctness/profitability gate |
|---|---|---|
| Dispatch removal | Dense function IDs, typed entry handles, native-to-native edges | Tier boundaries, hot replacement and dependency lifetime remain correct |
| Avoid repeated frontend work | Cache validated HIR/MIR by semantic identity; retain only demanded closure | Changed source/ABI/analysis invalidates the right artifacts |
| Constants and dead code | Existing constant propagation, folding and DCE over typed MIR | Effects and observable exceptions preserved |
| SSA promotion | Promote eligible local mutable storage and eliminate redundant loads/stores | Valid SSA transform plus borrow/escape facts |
| Allocation elimination | Escape analysis, scalar replacement and temporary-buffer reuse | Object identity, lifetime, finalization and alias semantics preserved |
| Copy reduction | Ownership-aware moves, slice views, packed arrays and bulk operations | No invalid borrowed view or changed copy-on-write behavior |
| Inlining | Hot call-edge weighting, small callee budget and recursion-aware growth limits | Inline dependencies enter invalidation key; cold code growth bounded |
| Loop invariants | LICM and predicate hoisting | Dominance, effects, exception ordering and alias proofs |
| Bounds checks | Range analysis, induction facts and loop versioning when exits are valid | Edge/empty/overflow cases; retain checks when proof is absent |
| Strength reduction | Target-cost-aware induction and address simplification | Integer semantics and pointer provenance remain valid |
| Loop unrolling | Measured trip counts, code-size budget and backend cost model | Instruction-cache pressure and compile time included |
| Vectorization | Existing backend/passes with alignment, alias and CPU-feature contracts | Scalar tail, misalignment, overlap and strict FP parity |
| Branch optimization | Profile-weighted layout, cold splitting and proven/safely guarded specialization | Observed bias is not proof; unexpected branches remain correct |
| Generic specialization | Demand-driven monomorphization, shared dictionary fallback where applicable | Exact type/ABI identity; cap variant count |
| Dynamic dispatch | Inline caches only where dynamic lookup exists; direct typed calls elsewhere | Guard receiver/shape/method identity and invalidation |
| Register allocation | Fast allocation for small functions; higher-quality allocation for hot code | ABI callee-saves, spills, stack maps and code-size effects |
| Strings and collections | Specialized representations/algorithms where existing semantics admit them | Unicode, mutation, iteration and hash behavior preserved |
| Intrinsics and bulk memory | Target-supported implementations of existing language/runtime operations | Feature detection and fallback; no benchmark-only semantics |
| GC/safepoint overhead | Eliminate redundant safe checks using proven region properties | Bounded responsiveness, roots and moving-GC compatibility |
| Async and concurrency | Reduce unnecessary allocation/dispatch in real runtime paths | Same scheduling, cancellation and synchronization semantics |
| Whole-program opportunities | Summaries and bounded cross-module optimization for retained hot closure | Invalidation cost and code growth included |

Avoid running every pass at maximum level. Maintain cheap, medium and expensive portfolios selected by function size, observed benefit and target. Do not duplicate expensive LLVM optimizations in Simple when LLVM already performs them well; preserve Simple-owned language/borrow/range facts through lowering so the backend can exploit them.

Bun's JavaScriptCore uses an interpreter, Baseline, DFG and FTL with profiling and tier transitions. This motivates attention to warm-up and recompilation, but does not require Simple to clone JSC's tier count or dynamic-language machinery. Static type information is an opportunity only when the emitted and executed code actually uses it. [E01]

## 11. Loader optimization program

### 11.1 Loader performance model

Measure separate costs for discovery, manifest/identity checks, file open/read/mapping, object decoding, symbol closure, relocation, executable sealing, initialization, first call and subsequent calls. Attribute CPU, wall time, page faults and bytes touched. A fast map operation can still lose at first use if it defers excessive work.

The loader's primary advantage should be **validated reuse**: a previously optimized artifact enters execution without rerunning parsing, MIR lowering or machine-code generation. HotSpot's CDS and AOT-cache features provide relevant startup/reuse comparisons; they are not identical to a native-code cache and must be labeled by the artifacts actually reused. [E02] [E03]

### 11.2 Loader optimizations

| Work | Design | Measurement |
|---|---|---|
| Demand-only closure | Load only modules/symbols reachable from the entry and required initialization | Files, bytes and modules touched before first useful result |
| Indexed intake | Cache validated archive/module indexes and stable symbol IDs; avoid repeated full scans | Lookup p50/p95 and decoded member count |
| Shared ObjectProvider | One byte/discovery/cache owner with loader/compiler policy adapters | No duplicate reads, compiler contexts or object reconstruction |
| Batch linking | Resolve a demanded strongly connected module group once | Closure/relocation time and allocation count |
| Hot function clustering | Use validated profile weights for function/block order and page locality | Instruction/TLB/cache misses, resident pages and workload time |
| Hot/cold separation | Place infrequent code and metadata away from startup/hot pages | First-use faults and steady throughput; output-size budget |
| Lazy cold resolution | Stable typed stubs only for symbols/relocations whose semantics permit delay | First-call penalty, eager-vs-lazy totals and error timing |
| Dependency prefetch | Budgeted prefetch based on profile confidence and observed I/O latency | Useful-prefetch ratio, bytes read and RSS |
| Persistent native artifacts | Reuse target-qualified relocatable images with compiler/optimizer identities | Cache-hit startup with zero codegen jobs |
| Prevalidated metadata | Reuse parsed records after content/admission identity checks | Validation CPU and cache invalidation correctness |
| Coalesced code regions | Link hot groups into regions instead of one mapping per small symbol | Syscalls, fragmentation, address range and code-cache RSS |
| Separate writable bindings | Keep per-process GOT/entry cells separate from shareable immutable pages | PSS/private dirty memory across processes |
| Relocation partition index | Replace repeated relocation-by-symbol scans with validated intervals/indexing | Scaling over symbol and relocation counts |
| Negative lookup cache | Key misses by namespace and module/dependency generation | Repeated-miss latency; new symbol becomes visible after change |
| Initialization discipline | Preserve required ordering/once semantics while skipping unrelated work | First useful result, dependency cycles and initializer effects |
| Profile-guided precompilation | Request profitable code before likely first use under a budget | Startup-plus-workload total, background CPU and false predictions |
| Hot replacement | Stage candidate fully, publish one generation and retain old frames | Replacement pause, live correctness and retained-memory bound |
| Bounded reclamation | Age chooses candidates; lifetime authority approves release | Reclaimed bytes, no active-frame free and bounded retire queue |

The current relocation partitioner validates ownership by scanning code symbols for each relocation. A sorted extent index or an ordered sweep can reduce lookup cost after validating non-overlap; retain width, overflow and exact-owner checks. This is a concrete algorithmic opportunity, not a measured gain. [R37]

Do not blindly defer TLS setup, mandatory imports, initialization or error checks whose timing is observable. Lazy linkage is a policy capability, not a universal replacement for eager correctness.

### 11.3 Current generic metadata

The legacy instantiator's rejection is intentional and should remain until a supported producer exists. Evaluate the existing `generic_template_section_v3`, `generic_open_need_v1`, `needed_instance_v1` and portable-artifact contracts in `00.common/cache_contract/`, including actual producer/reader call sites. Route a missing specialization to the normal compiler service using retained typed metadata and semantic identity. Do not revive a removed `note.sdn` format solely to satisfy old tests. [R26] [R35]

A loader-only distribution should still load existing native artifacts. Compiler services and optimizing backend libraries are optional dependencies activated only when a cache miss requires compilation and the product profile allows it.

## 12. Shared runtime linking and safe publication

### 12.1 One linker with distinct outputs

The shared facade accepts an admitted artifact graph and chooses an output sink:

- **AOT sink:** writes a file image using existing ELF/COFF/Mach-O/SMF format policies.
- **Runtime sink:** lays out an in-memory image, calculates target relocations, and hands a complete publication transaction to the loader service.
- **Remote sink:** produces the same target-bound relocatable artifact/plan for an admitted target executor, with explicit transport and target addresses.

Share intake, resolution, formulas and layout policy. Keep file output and live-process memory effects separate. `native_image_publish.spl` stages and renames output files; it is not a live executable-memory publication authority. [R38]

A useful in-memory graph contains sections/blocks, defined/imported symbols, edges/relocations, retention roots and metadata dependencies. Build this from existing representations and adapters, not another object-file parser. Relocation application must reject unknown kinds, overflow and impossible branch ranges or synthesize a qualified veneer/stub. The same goldens exercise file and runtime encoders.

LLVM ORC demonstrates modular compilation and object linking, including separate target processes. Simple can use a qualified LLVM provider while retaining its own public artifact and publication contracts. LLVM target code generation alone does not establish that Simple can link and execute that target. [E04]

### 12.2 Publication transaction

1. **Admit inputs.** Check target, ABI, semantic/optimizer/runtime identities, signatures and required features.
2. **Prepare closure.** Resolve imports and initialization order; allocate exact region/data/GOT/metadata ownership records.
3. **Construct privately.** Allocate writable storage and copy/emit code. Public entry cells still point to old valid code.
4. **Relocate.** Apply checked target formulas and encodings; allocate range-constrained stubs/GOT where needed. No unresolved mandatory relocation survives.
5. **Finalize metadata.** Register required unwind, stack, GC/deopt and observer maps using the same generation identity. Verify all failure cleanup obligations are recorded.
6. **Seal and synchronize.** Apply platform-approved executable permissions and instruction-cache synchronization before any public entry can reach the candidate. The provider defines its required ordering.
7. **Initialize or admit state.** Apply the module's existing initialization protocol and once/failure semantics. Stage pure/preparable work privately. A cold load runs required effectful initializers at the defined language boundary, before callable exposure unless the language explicitly uses synchronized lazy initialization. A replacement reuses compatible state or performs an explicitly supported transactional migration; refuse unsupported layout changes or migrations requiring irreversible effects before starting them.
8. **Revalidate and publish.** Confirm dependencies/generation still match, coordinating initialization and commit with the single publication writer. Atomically publish one immutable generation descriptor or entry-table root. A lazy-initialization state machine remains part of that descriptor when applicable.
9. **Retire the prior descriptor.** Remove it from future dispatch, but retain resources while active frames, dependent direct edges, callbacks, exported handles or observers require them.
10. **Reclaim through one authority.** Release metadata and mappings only after the platform/runtime lifetime obligations are satisfied. Failed frees remain owned and retryable.

Construction failures before publication destroy or quarantine candidate resources. A publication conflict discards stale work. Cold-load initializer effects cannot be promised reversible: retain the language's failed-initialization state and diagnostics, and never publish a half-initialized callable image. Live replacement must use the stricter admitted state-transition policy above. Never free old code before a replacement is fully admitted and callable.

### 12.3 Current lifetime disconnect to resolve

At the reviewed snapshot, `HotSwapImage` retains `image: [u8]` and reader/generation state. `moduleloader_replace_live` later requests `unmap_symbol(old_sym)` after publishing candidate symbols; these operations are not tied to those image reader pins. Successive candidate mappings use generation-scoped keys, while retirement uses the public old symbol name. The age sweeper similarly requests unmapping without an active-frame contract. These are source-level contract gaps with potential stale-pointer and retention consequences; this audit did not reproduce a runtime failure. [R27] [R28] [R29] [R30]

Bind pins to an immutable `PublishedGeneration` that owns **the exact mapping IDs**, not only bytes or names. The descriptor includes executable ranges, data/GOT, unwind and stack maps, entry cells, observer identity and outgoing dependency leases. Keep public symbol identity distinct from the internal generation mapping key.

### 12.4 Call and reclamation discipline

Begin with one publication writer and explicit reader/call leases, matching the existing writer contract. **Acquisition itself must be race-safe:** reading a generation pointer and then incrementing its count is insufficient if reclamation can occur between those operations. Adapt the existing fixed-slot/generation CAS protocol, or use an established hazard/epoch protocol with revalidation. A reader protects the candidate descriptor before dereferencing executable metadata, confirms the published generation still matches, and retries safely on a mismatch. Slot reuse must distinguish generations to prevent ABA.

Hold the acquired lease across the complete compiled dynamic extent, including exceptions and callbacks. Avoid a shared atomic on every internal native call by retaining the generation at the outer boundary or using a proven epoch/safepoint scheme. Native direct edges require outgoing generation dependencies or a controlled rebind protocol. Test a reader paused after observing the root but before acquiring retention while the writer replaces and attempts reclamation.

A time/age threshold is an eviction heuristic, not evidence that no instruction pointer or return address reaches a mapping. Retained FFI pointers must carry an explicit lease/release API or keep their generation resident. If reclamation cannot be proven, retain within the budget or refuse additional publication; do not free optimistically.

The observer contract currently retains provider code/maps until process exit. Preserve that rule or version its lifetime contract with a proven consumer migration; the JIT's cache policy cannot silently override it. [R17]

## 13. Persistent cache and invalidation

### 13.1 Layers

| Cache | Key/content | Hot-path expectation |
|---|---|---|
| In-process dispatch | Compact function ID to typed callable generation | No filesystem access or parsing |
| Typed IR/analysis | Semantic digest plus compiler/IR/target and analysis versions | Reuse on promotion; bounded retained memory |
| Native artifact | Relocatable sections, symbols, metadata and required assumptions | Validate and link/map without redoing codegen |
| Link/layout plan | Input graph, target/code model, layout/profile and resolution policy | Reuse when graph and constraints match |
| Persistent profile | Stable semantic function/loop identities plus observation provenance | Advisory scheduling/layout; never trusted proof |

### 13.2 Native cache key

Include semantic source/IR identity, instantiated types, public ABI and relevant dependency semantics, compiler/backend implementation version, optimizer selection/version, target triple/data model/endianness/CPU features, runtime/sysroot identity, GC/exception/stack-map ABI, code model, applicable instrumentation and specialization assumptions.

Bind layout-sensitive artifacts to the selected profile/layout policy version. Keep raw profile counts outside the basic correctness identity when they only affect profitability; unnecessary cache churn would erase reuse. Separate validity changes from a profile refresh that merely suggests a better artifact.

Use existing canonical codecs and action-key rules, with a versioned domain for any new projection. Avoid ad hoc delimiter strings and name-only keys. Preserve current cache admission authority instead of introducing a JIT-only “trusted cache” shortcut. [R14] [R15] [R35]

### 13.3 Publication and reuse

Persist relocatable artifacts or qualified position-independent images, never process-specific absolute pointers. Write artifacts completely, verify their content identity, then publish an index/manifest update transactionally. On read, check identity and supported schema before mapping. A malformed/stale cache entry produces a miss or strict diagnostic; it must not become execution evidence.

Share immutable mapped pages only when relocation, signing and OS constraints permit it. Keep writable process-specific bindings separate. Measure proportional/private memory when evaluating multi-process sharing; summed RSS double-counts shared pages.

### 13.4 Invalidation

Use the existing semantic dependency mechanisms as the starting point. Record direct inlining/specialization dependencies and reverse edges. On change, invalidate the affected artifact closure, redirect future entries to valid code, cancel stale jobs and retire old mappings through the lifetime service. An unchanged public ABI does not preserve the validity of inlined implementation bodies. Conversely, an unrelated source change should not force a whole-cache flush. [R39]

Redirecting future entries is sufficient for active frames only while their retained generation and assumptions remain valid. If a mutation invalidates a mutable assumption used by running optimized code, require a guard/side exit, an acknowledged safepoint handshake with valid deoptimization state, or delay that mutation until affected frames drain. Retaining code bytes alone does not make obsolete assumptions true. Include these assumption dependencies in invalidation and publication ordering.

Negative lookup and compile-failure entries include the relevant generation/identity and a reason. They expire on relevant changes and bounded retry policy, not on every call or only at process exit.

## 14. CPU coverage, including 32-bit

### 14.1 Qualification model

Maintain one SDN matrix keyed by target tuple, CPU feature set, provider and product profile. Each cell separately records:

1. Representable target/format.
2. Machine-code emission.
3. Relocation/linking and runtime closure.
4. ABI/correctness execution, with native/remote/emulated provenance.
5. Fast-tier execution.
6. Optimized-tier execution.
7. OSR/deoptimization/concurrent replacement, when supported.
8. Performance qualification against a named runnable comparator.

No step implies the next. A cross-compiled object does not make the host capable of directly calling it. Hardware family, ABI and OS are independent dimensions; an ISA can support several data models.

### 14.2 CPU work matrix

This is the **implementation and qualification scope**, not an assertion of current Simple support. Cranelift's current documented native architecture set is x86-64, AArch64, RISC-V 64 and s390x; 32-bit targets need another qualified provider. [E05]

| CPU family | Widths/data models to qualify | Provider strategy | Main target-specific work |
|---|---|---|---|
| x86 | i686/32-bit; x86-64 with OS ABI distinctions | Simple native/LLVM; Cranelift candidate for x86-64 | Stack arguments, SSE/x87 policy, Win32 conventions, Win64/SysV differences, branch range |
| Arm application/realtime | ARM/Thumb 32-bit; AArch64 64-bit; explicit ABI variants | Simple native/LLVM; Cranelift candidate for AArch64 | ARM/Thumb interworking, hard/soft float, AAPCS, veneers, cache synchronization |
| Cortex-M | Thumb 32-bit under board/RTOS capabilities | Small baseline or host compilation plus loader; LLVM where qualified | Execute-from-RAM, code/data buses, bounded memory, interrupts and noalloc paths |
| RISC-V | RV32 and RV64, exact ISA extensions and ABI | Simple native/LLVM; Cranelift candidate for RV64 | XLEN, calling convention, paired relocations, relaxation, atomics and instruction sync |
| IBM Z | s390x 64-bit | Cranelift/LLVM candidate after complete integration | Big-endian data, ABI, object and OS runtime |
| PowerPC | PPC32/PPC64 with explicit endian/ABI variants | Qualified LLVM or Simple provider | Function descriptors where applicable, TOC, endian, branch range and atomics |
| MIPS | 32/64-bit with explicit ABI/endian variants | Qualified provider; remote/offline first where practical | Delay/branch semantics, ABI differences, GOT and relocation pairs |
| SPARC | 32/64-bit | Qualified provider; target-specific executor | Register windows, ABI and relocation coverage |
| LoongArch | LA64 and any separately implemented 32-bit provider | Capability-gated provider; no assumption of LA32 backend availability | ABI, instruction selection and full link/runtime qualification |
| Other 32/64-bit CPUs | Examples: Xtensa, Hexagon and m68k; enumerate actual registered variants | Explicit extension provider or remote/offline lane | Full codegen/link/runtime contract; never generic success based only on word width |
| WebAssembly | wasm32/wasm64 virtual targets | Existing Wasm backend and host engine | Virtual ISA/runtime capabilities; not a local CPU machine-code JIT claim |

The matrix is extensible to every registered target. Adding a name does not complete a port. Existing 8/16-bit firmware targets may use interpreter, offline optimization and static loading as their profile permits; this proposal does not require an optimizing local JIT to fit devices without the memory/execution resources for one.

### 14.3 Required 32-bit work

- Preserve language-level i64/u64/f64 operations, including helpers or register pairs. Narrow only when a valid range proof preserves semantics.
- Separate pointer width, value-slot width, address-space limit, stack alignment and atomic capability. Do not infer them all from “32-bit.”
- Honor exact integer/float argument and return rules, aggregate layout, sret, varargs where admitted, TLS, exception/unwind metadata and GC roots.
- Range-check serialized offsets/addresses before conversion; reject truncation. Test near address-space boundaries and signed relocation limits.
- Select atomics from actual ISA/runtime capabilities. Per-thread counters avoid requiring lock-free 64-bit increments on every 32-bit backedge.
- Budget fragmented virtual address space and contiguous code-region requirements. Code-cache failure must retain working execution.
- Test Arm vs Thumb entry bits/interworking, RV32 ISA/ABI combinations and i686 stack/float rules independently.

The generic `src/lib/common/target.spl` helper contains coarse defaults, including a fixed host choice and broad alignment/atomic assumptions. Audit its production consumers and converge them on the admitted target/ABI authority; do not use those helper defaults as new JIT portability proof. [R40]

### 14.4 Host, target and execution placement

Local JIT requires compatible process ISA/ABI and an admitted executable-memory service. Cross compilation can run on a different host, but the artifact executes in a matching target process/device. QEMU is valuable for functional and ABI coverage; retain emulated results separately from native performance.

For remote firmware work, reuse the same artifact/admission/link semantics and place transport, memory writes, cache synchronization and entry control behind a target-executor adapter. No host function pointer can stand in for a remote address. Mock register reads or “loaded” messages never qualify the lane. A 64-bit compiler can produce 32-bit code without making mixed-width direct calls inside an incompatible process valid.

## 15. Operating-system and execution profiles

The rows below are required design/qualification lanes. They do not declare that every CPU/OS combination is meaningful or already supported.

| OS/profile | Execution/publication design | Performance baseline |
|---|---|---|
| Linux, glibc and musl | Target ABI, mmap/protection, instruction synchronization, unwind/GC and process policy | Bun where available; pinned HotSpot for loader/application lanes |
| Windows | Explicit Win32/Win64/ARM64 ABI, executable allocation/protection, instruction-cache flush, unwind/SEH and relevant control-flow policy | Native Bun/HotSpot on overlapping targets |
| macOS | Target ABI, permitted JIT allocation/write protocol, code signing and unwind integration | Native Bun/HotSpot on overlapping supported hardware |
| FreeBSD | Native OS ABI/memory/unwind integration; native test runner | Bun where its published build runs; HotSpot distribution when available |
| NetBSD/OpenBSD/DragonFly | Separate OS qualification, executable-memory policy and runtime closure | Runnable local comparator; otherwise Simple AOT/interpreter reference |
| Android | Exact API/runtime/ABI and executable-memory capability; thermal-aware runs | Bun's applicable experimental/native build with status recorded; other references separately |
| iOS/iPadOS | Local JIT only for explicitly permitted deployment capabilities; otherwise AOT/interpreter/offline PGO and signed artifacts | Same-device admissible references; no invented Bun row |
| SimpleOS userland | Native loader service, target executable permissions, instruction sync and bounded resources | Simple AOT/interpreter and system workload baselines |
| SimpleOS kernel/drivers | Noalloc constrained loader; shared contracts/goldens without heavy userland compiler closure | Boot, latency and firmware/system workloads |
| Bare metal without OS | Preallocated observation; board-specific executable RAM and cache maintenance; offline PGO by default | Board cycles/latency/energy against matched static code |
| RTOS/firmware | Explicit maintenance or host-compiled update windows; predictable execution phase | Deadlines, jitter, memory and target cycles |
| Solaris/illumos/AIX and other hosted targets | Explicit extension port and capability qualification | Named installed reference; no inferred support from an ELF writer |

Bun's current installation documentation lists x64/ARM64 builds for Linux, Windows and macOS; its 1.4 release documentation additionally describes native FreeBSD and experimental Android builds. Therefore “Bun does not run on BSD” is not a valid blanket assumption. Verify the exact build on each benchmark host. [E06] [E07]

Windows generated-code publication must include the required cache-coherency operation; Microsoft's documentation explicitly assigns that responsibility to the caller. Apple's hardened-runtime JIT support has an entitlement/write-protocol boundary. Model these as platform capabilities and errors, not as reasons to silently run an interpreter under a JIT receipt. [E08] [E09]

### 15.1 Build composition

**Phase 3:** local CPU, minimal required static provider/runtime, small execution facade, no eager LLVM/plugin scans and no all-target initialization. A pure AOT/loader build can omit compilation entirely.

**Phase 4:** debug and release builds can install the qualified dynamic backend/linker/provider set. Load only the provider required by the request or subsequent promotion. Test both configurations and preserve artifact identity differences.

Use file-based artifacts and shared caches as the default coordination mechanism. An optional resident worker may reduce repeated work, but it must use the same keys/receipts and have a measured startup/RSS benefit. Do not make a daemon a hidden prerequisite for small commands.

## 16. Benchmark and measurement design

### 16.1 Reference engines

Retain **Bun 1.4.5** as the historical RC72 comparison anchor. For each new comparison, pin Bun's exact version/revision/binary digest; optionally keep a separately labeled current-stable lane. Main JIT comparisons use Bun's normal runtime execution. Bun compiled executables, bytecode caches and AOT modes belong to separate deployment comparisons.

For “Sun VM,” select a pinned **OpenJDK 25 HotSpot build** as a reproducible baseline and optionally a second named current supported release. Record vendor, build, JVM flags, GC, heap limits and archive state. This is a proposed baseline, not a claim that JDK 25 is the latest or fastest release.

Measure default HotSpot and applicable CDS/AppCDS/AOT-cache modes. Include preparation/training cost separately and amortized over repeated runs. JDK 25's documented AOT profiling can make prior method profiles available at startup; do not characterize modern HotSpot as always starting with no retained profile knowledge. [E02] [E03]

### 16.2 Required measurement lanes

| Lane | Timed interval | What it establishes |
|---|---|---|
| J-COLD | New process, empty application compilation/profile cache, launch to useful result | End-to-end uncached startup |
| J-FILES | New process, warm filesystem but empty JIT artifact cache | Warm-file startup; matches the historical category |
| J-CACHE | New process, validated native artifact/profile cache | Persistent reuse benefit |
| J-FIRST | In-process selected entry through first correct native result | Compilation/link/publication plus first call |
| J-WARMUP | Time and total work until declared steady state | Tier-up/optimization benefit and interference |
| J-STEADY | Equivalent hot work after a recorded warm-up policy | Native steady throughput/latency |
| J-PHASE | Workload changes after optimization | Deopt, invalidation, backoff and recovery |
| L-COLD | Discovery through first callable module, empty loader cache | Loader miss cost |
| L-CACHE | Same application after validated artifact reuse | Loader/cache startup gain |
| L-LAZY | First access to cold imports/modules | Deferred cost and error behavior |
| L-REPLACE | Concurrent replacement with active calls | Pause, correctness and retained memory |
| L-SHARE | Several processes using the same artifact set | PSS/private memory and startup sharing |

Report OS page-cache condition separately from compiler, loader, artifact, profile and process-resident cache state. “Warm” is not a sufficient cache description.

### 16.3 Workloads

**JIT suite:** arithmetic and recursion smoke fixtures; runtime-input scalar integer/float loops; a single-call long loop; nested hot callees; array traversal/reduction; branch-heavy search; dictionaries; strings/Unicode; allocation and object lifetime; callbacks/exceptions; and representative application kernels. Add async/I/O/server workloads as full-runtime categories, with matched concurrency and semantics, rather than attributing every difference to code generation.

For JS `Number` versus Simple integers, choose inputs whose semantics match or use a separately named fixed-width/BigInt category. Keep overflow, precision, division, signedness and FP rules explicit. Prevent accidental constant folding or dead-work elimination with runtime inputs and validated consumed outputs. A constant arithmetic expression is a smoke test, not a throughput benchmark.

**Loader/HotSpot suite:** application graphs with 1/10/100/1,000 modules or matched semantic components; deep and broad dependency graphs; hot/cold imports; repeated process launches; initialization effects; reflective/dynamic loads where equivalent; and realistic CLI/service workloads. A Java class count is not automatically equivalent to a Simple module count: record bytes, symbols, dependency edges, initialization work and the same externally useful milestone.

Hot reload has different language/runtime contracts. Compare equivalent supported behavior, and report Simple-specific state-preserving replacement separately when the chosen JVM workload has no matching operation.

### 16.4 Measurement discipline

1. Pin source, binary and backend/runtime identities. Use the self-hosted release binary for production evidence; a Rust seed result is a distinct bootstrap result.
2. Run correctness checks and validate actual-engine evidence before accepting timings.
3. Randomize or counterbalance paired engine order on the same controlled host; record scheduling, power mode, CPU affinity, background load, memory limits and storage.
4. Use monotonic clocks and retain raw samples. Report warm-up policy, independent process cohorts, duration and confidence method.
5. Start with a predeclared cohort size adequate for noise; a proposed routine gate uses at least 30 independent launches for startup and independent steady-state process cohorts. Extend only when a predeclared uncertainty criterion requires it, within a fixed run budget.
6. Report p50, p95, throughput, peak/steady RSS, code-cache bytes, compiler worker CPU, allocations and relevant page faults. Include PSS/private bytes for sharing claims.
7. Keep failures visible. Crashes, wrong output, unsupported tuples and timeouts are not removed from the denominator or turned into zero-duration wins.
8. Compare paired samples using an appropriate interval and retain per-workload ratios. Geometric means do not hide failed or regressed rows.
9. Separate instrumented diagnosis from the primary uninstrumented performance run. Measure the instrumentation overhead itself.
10. Stop after the evidence gate is decided. Do not repeatedly rerun already passing cases or select the best run after seeing the results.

### 16.5 Mandatory native evidence and negative controls

The benchmark receipt must identify requested/selected/actual executor, provider implementation, target/ABI, artifact and generation, compiled and published job counts, actual native entry count, interpretation within the timed scope, fallback reason, output digest and cache conditions. Correlate native entry witnesses with the published code range and target in a diagnostic run; a counter named `jit` alone is insufficient.

Negative controls include missing native provider, unsupported signature/relocation, compilation failure, stale cache, disabled executable memory and a deliberately incorrect expected checksum. Each must make the appropriate strict lane fail. Use real production-path assertions rather than test helpers that inject ready addresses or metadata.

### 16.6 Phase timing

Record non-overlapping monotonic spans for source/cache read, parse/type/HIR, MIR/analysis, optimization, codegen, graph/resolve/layout, relocation, mapping/sealing, publication, first native call and steady work. Separately report overlapping background work and CPU time; do not add overlapping windows as a total.

For a cache hit, the receipt should prove the absence of frontend/codegen work. For Tier 2, prove both Optimized publication and subsequent execution. For loader prewarming, include speculative work that did not pay off.

## 17. Performance and resource budgets

The following are **proposed acceptance objectives** to calibrate on the first qualified host cohort. They are not inferred from the noisy RC72 measurements.

| Area | Objective | Qualification method |
|---|---|---|
| JIT/Bun | Per-target suite geometric mean at most 0.90; each claimed row statistically faster | Matched native evidence and paired confidence intervals |
| Loader/HotSpot | Same useful-work startup at most 0.90 on the claimed comparison mode | Default and applicable archive/cache lanes, preparation disclosed |
| Counter overhead | At most 2% steady-state overhead on the required suite | Identical binary/workload with admitted counters off/on |
| Native dispatch | No text lookup, allocation, clock read or file access on ordinary hot calls | Code inspection plus dispatch/whole-workload measurement |
| Warm native cache | Zero parse/type/MIR/codegen jobs for a fully valid native closure | Executor/cache receipt and output parity |
| Planning | Amortized planning remains within the profiling/compilation budget | Native planner microbench plus application attribution |
| Background compilation | Bounded workers, queued IR bytes, compiler time and code bytes; initial policy favors one worker on small hosts | Resource receipts and foreground p95 interference |
| Memory | Explicit per-profile resident, code, metadata, scratch and retired-generation limits | Peak/steady RSS and owned-byte accounting |
| Embedded | No allocation in admitted interrupt/hot observation paths; compilation only in permitted windows | Allocation hooks, deadline/jitter and target execution tests |
| Disabled features | No required backend library/provider initialization when the composition omits it | Closure/size/startup evidence |

Avoid imposing one millisecond compile-time target on every machine and function size. Establish function-size and target buckets, then set measured per-bucket budgets. A fixed threshold can remain as a safe initial mechanism while the adaptive estimate matures.

Follow the repository's optimization rule for time/memory tradeoffs: measure both on the same fixture and identity. Seek improvements in both. If one regresses, calculate `candidate_p95 / baseline_p95 + candidate_peak_RSS / baseline_peak_RSS`; accept only when the sum is below 2 beyond noise and each independent hard budget still passes. This does not excuse failing the declared Bun/HotSpot performance claim or a correctness gate. [R36]

## 18. Correctness and formal verification

### 18.1 Test layers

| Layer | Required cases |
|---|---|
| Pure contracts | Version/width/identity validation, capability Unknown, canonical cache keys, overflow and malformed metadata |
| Profile/admission | Duplicate function IDs across modules, generation change, loss, clock units, saturation, source-only records, stale analysis |
| IR/passes | Differential semantics, integer/FP boundaries, alias/borrow, exceptional control flow and pass-analysis invalidation |
| ABI | Mixed arguments, register spills, aggregates, recursion, callbacks, closure environments, unwind, TLS and GC roots |
| Runtime link | Imports, recursion groups, weak/strong policy, GOT/PLT, veneers, endian/width, private symbols, relocation failures |
| Publication | Failed allocation/relocation/sealing, initializer failure/once semantics, unsupported migration, stale worker, atomic entry switch, rollback and resource ownership |
| Lifetime | Reader paused during lease acquisition, active frames, mutable-assumption invalidation, nested calls, exceptions, retained FFI pointer, callback, generation wrap/capacity, failed frees and unload |
| Cache | Restart reuse, source/ABI/runtime/provider/CPU change, partial writes, stale negative entries and dependency closure |
| Platform | Native executable-memory policy, instruction visibility, supported OS ABI, target boot/remote execution |
| Performance | Startup/warm-up/steady/cache/replacement suites with p95 and memory |

Keep existing tests and add focused failing tests for concrete defects. Test doubles remain useful for pure policy but never count as native execution evidence. Use actual emitted code for final ABI, relocation and publication gates.

### 18.2 Formal model targets

Use a small TLA+ state model for publication, generation switching, readers, invalidation, cancellation and reclamation. Desired invariants include:

- No published entry references an unsealed or incompletely relocated artifact.
- A live frame/export/dependency cannot reference a reclaimed mapping.
- Stale compilation cannot publish over a newer semantic generation.
- A failed candidate leaves the previous valid generation callable.
- A mapping/resource is freed at most once, including failed-free retry paths.
- Capacity exhaustion refuses or defers work without corrupting live state.

Model liveness under explicit assumptions such as eventual reader release and a fair single publication writer. A permanently retained export can legitimately prevent reclamation; the model must not assume it away.

Use Lean or equivalent checked arithmetic proofs selectively for relocation bounds/encoding and target-width conversions, plus deterministic executable goldens. Formal models do not establish ABI or OS behavior; native tests still qualify those boundaries.

### 18.3 Requirement traceability

| Requirements | Principal validation group |
|---|---|
| REQ-01, REQ-14 | CLI/API mode matrix, strict failure controls, recursion and differential execution |
| REQ-02 | J-COLD/J-FIRST/J-WARMUP/J-STEADY/J-PHASE against pinned Bun |
| REQ-03 | L-COLD/L-CACHE/L-LAZY/L-SHARE and equivalent application milestones against pinned HotSpot |
| REQ-04, REQ-09 | Shared policy consumer tests, profile identity/loss, unforgeable analysis admission |
| REQ-05 | Shared facade import graph, file/runtime relocation parity and engine receipts |
| REQ-06, REQ-07 | Per-tuple provider, ABI, linking, runtime and native-execution matrix |
| REQ-08 | Concurrent replacement/retirement suite and state-model invariants |
| REQ-10 | Restart cache reuse and semantic/ABI/provider invalidation |
| REQ-11 | Counter overhead, foreground interference, code/retired-memory bounds |
| REQ-12 | Phase 3/4 closure, startup and debug/release qualification |
| REQ-13 | Bare-metal/RTOS observation and maintenance/offline target lanes |

Executable specs belong under `test/01_unit`, `test/02_integration`, `test/03_system` and `test/05_perf` as appropriate, with generated manuals under mirrored `doc/06_spec` paths. Do not place executable specs in documentation or turn blocked native tests into trivial passes.

## 19. Implementation roadmap and review gates

### 19.1 Work packages

| Package | Work and primary owners | Dependencies | Exit evidence |
|---|---|---|---|
| P0-A | Execution request/result and strict routing: CLI/driver/session contracts | None | Every entry form identifies actual executor; no-provider strict test fails correctly |
| P0-B | Reproduce and fix recursion/runtime/ABI defects on RC72-equivalent and current identified binaries | P0-A evidence path | Arithmetic/recursion outputs correct; root cause documented; no guessed ABI fix |
| P0-C | Separate observation from analysis proof; fix `.sprof` and default registration together | Existing optimizer analysis owner | Source-only profile cannot enable a rewrite; validated compilation remains usable |
| P0-D | Connect executable mapping lifetime to generation pins; exact mapping-key retirement; age-only unmapping removed | Loader source audit | Active-frame/retained-pointer tests; failed free and later-generation cleanup |
| P1-A | Converge hybrid/tiered/native-lane authority behind a canonical session | P0-A | One native owner; no compiler-to-app binding for production JIT |
| P1-B | Extend common linker/artifact/publication contracts and runtime facade | P0-D, existing Link V1 contracts | AOT/runtime graph and relocation parity; dependency direction validated |
| P1-C | Typed native calls and complete demanded module/recursion closure | P1-A, P1-B | Cross-module, recursion, signature and runtime-helper native tests |
| P1-D | Shared profile fold/counters and common hotspot policy | P0-C | Identity/loss/time correctness; long-loop detection; overhead baseline |
| P2-A | Fast and Optimized publication with budgeted background jobs | P1-C, P1-D | Tier-2 code compiled, published and executed; stale/cancelled jobs safe |
| P2-B | Shared ObjectProvider, cache identity and persistent native reuse | P1-B | Valid cache hit starts no compiler; precise invalidation and bounded caches |
| P2-C | Loader hot layout, relocation indexing, lazy cold work and prewarming | P2-B | First-use and total-work improvements with complete semantics |
| P2-D | Bottleneck-driven MIR/runtime optimization against Bun suite | P1-C, measurement baseline | Retained per-workload time/RSS improvements and remaining blockers |
| P3-A | First complete 32-bit lanes: i686, ARM/Thumb and RV32 as actual targets permit | Common contracts and ABI/link work | Native/remote-functional receipts for each tuple, no width truncation |
| P3-B | OS breadth: Windows/macOS/Linux/BSD, SimpleOS and constrained/mobile profiles | Shared publication and per-OS adapters | Exact tuple/composition capability ledger and real runtime evidence |
| P3-C | Additional ISA providers and remote executors | Qualified extension contract | Separate emit/link/execute/perf states; test doubles excluded |
| P4-A | OSR, guarded specialization and advanced deoptimization | Proven baseline lifetime, stack maps and safepoints | One-call long-loop OSR and all exit-state correctness tests |
| P4-B | Interprocedural/advanced layout, page sharing and profile-trained startup | P2/P4 prerequisites | Measured net benefit including preparation, code growth and PSS |
| P5 | Target-specific release qualification and default cutovers | Relevant packages | All required correctness/resource/performance rows retained for that target |

P0 fixes block unsafe or misleading results; optimization exploration can proceed independently on qualified paths but cannot bypass them. CPU/OS ports can run in parallel after shared contracts stabilize. Do not wait for every optional architecture before landing a correct, scoped improvement; keep incomplete cells explicit until the entire declared release matrix qualifies.

### 19.2 Suggested implementation slices

Keep each slice reviewable and source-bound:

1. Add actual-executor result/receipt and strict rejection tests; preserve existing CLI behavior for non-strict auto mode.
2. Reproduce the recursion failure with a minimized case and native/interpreter distinction; fix the demonstrated owner.
3. Replace forged profile proof flags with compiler-owned admission and update the existing bridge tests.
4. Add exact-generation mapping descriptors and active-call retention; connect replacement and sweeper before performance work.
5. Wire an installed native provider through the canonical session; verify a first real native entry.
6. Add typed signatures, recursive groups and cross-module symbol closure.
7. Converge runtime linking on existing algorithms and remove duplicate ObjectProvider behavior.
8. Extract common policy, add inexpensive loop observation and complete real Optimized promotion.
9. Add restart cache reuse and loader profile/layout work.
10. Optimize measured bottlenecks and expand the target matrix with the same gates.

Each slice includes the minimal correctness/performance evidence required by its risk. Broad compiler/runtime changes follow the repository's affected core and MCP/LSP smoke gates; a document-only review does not claim those tests were run.

### 19.3 Team and dependency ownership

| Lane | Owner responsibility | Shared boundary |
|---|---|---|
| Execution | CLI/driver/session, receipts and typed entry | Execution contract |
| Optimization | MIR proofs, hotspot policy, tier transitions and profiles | Analysis/profile contract |
| Link/publication | Artifact graph, runtime link, loader lifetime and caches | Link/publication contract |
| Platform | ISA/ABI/OS providers and remote executors | Existing backend attestations plus qualified platform facts |
| Evidence | Harness, correctness, performance and requirement matrix | SDN receipts and immutable identities |

The primary architecture owner defines contract names and invariants before parallel implementation. Each lane owns only its files and preserves unrelated sessions' work. Merge owner: the integration maintainer for the requested branch. Final reviewer: the strongest available architecture/compiler review plus the relevant platform reviewer. Lower-model sidecar lanes: **N/A for this document**; future bounded fixture or inventory work may use them after interfaces and fail-fast assertions are fixed.

### 19.4 Effort and scheduling

The one-hour reference identifies the recent report; it is not an implementation estimate for this program. Before committing calendar dates, size the first complete host lane from actual routing/ABI/lifetime repairs. Then estimate each additional ABI/OS/provider from its missing qualification stages.

Use dependency gates rather than promise simultaneous universal completion. The critical path is: honest execution → correctness/lifetime → typed native closure → real tier promotion/reuse → measured optimization. Additional CPU/OS lanes consume platform engineering and hardware-runner capacity, not merely another target enum value.

## 20. Decisions, risks and completion checklist

### 20.1 Architecture decisions

| Decision | Benefit | Cost or limitation |
|---|---|---|
| Existing common contracts plus existing linker engines | Shares logic without a parallel compiler/linker stack | Requires careful facade and caller migration |
| Three semantic tiers with provider selection | Avoids coupling policy to one backend's CPU coverage | Capability and cost evidence must be maintained |
| Loader as publication/lifetime authority | One place to prevent stale-code execution and resource leaks | Lifetime API affects JIT, loader, FFI and observer consumers |
| Compiler-issued proof separate from profile hints | Makes optimizations explainable and safe | Some formerly accepted plans become ineligible until real analysis exists |
| Persistent native artifacts plus advisory profiles | Reduces repeated work and improves startup | Cache key/invalidation/schema work is substantial |
| Native target matrix | Honest broad portability and measured claims | Requires real host/device runners and explicit unsupported states |
| Preserve internal-linker opt-in until qualified | Keeps current supported hosted routes while reusing algorithms | Default cutover is a separate target-specific change |

Rejected designs include a new optimizer per executor, a raw-byte JIT mapper with no metadata, mandatory full Spy tracing, per-call source scanning, one backend hardcoded for every CPU, and cache reuse based only on function names or public ABI. These would undermine the requested sharing or correctness goals.

### 20.2 Material risks and mitigation

- **Native dispatch remains unreachable:** require an actual-entry witness before accepting a JIT performance row.
- **Lifetime protection covers bytes but not code:** bind every resource to one published generation and test active native execution during replacement.
- **Direct-call optimization bypasses retirement:** retain dependency edges or use stable entry cells with a validated rebind protocol.
- **32-bit support truncates values or addresses:** typed ABI, width checks and target-native edge cases are release gates.
- **Profiles become semantic authority:** make observations advisory and reject stale/forged analysis handles.
- **Compilation pays back too late:** measure total work and foreground interference, use budgets/backoff and cache reuse.
- **Cache wins disappear on invalidation or hide preparation cost:** publish miss/rebuild/preparation and repeated-run rows together.
- **Target declarations outrun implementation:** retain separate emitted/linked/executed/optimized/performance statuses.
- **Benchmark selection overstates progress:** preregister workloads, expose failures and per-target rows, and preserve immutable receipts.
- **Shared refactor pulls heavy code into small products:** enforce composition closure and startup/RSS checks; keep common contracts light.

### 20.3 Definition of completion

- [ ] Current self-hosted binary executes strict native JIT with accurate receipts on each claimed target.
- [ ] RC72-equivalent arithmetic/recursion regressions are resolved or precisely scoped with retained evidence.
- [ ] All shared optimizer decisions use validated IR/analysis and preserve behavior.
- [ ] Fast-to-Optimized promotion compiles, links, publishes and executes actual new code.
- [ ] Function and loop hotspots work without mandatory detailed tracing.
- [ ] `.sprof`/Spy identity, completeness and time semantics are correct.
- [ ] JIT and loader share the public Simple runtime-link facade and existing relocation owners.
- [ ] Published code, data and metadata remain valid through every active frame/export/dependency.
- [ ] Cache hits reuse native artifacts without initializing compilation; invalidation is precise.
- [ ] 32-bit and 64-bit ABIs are independently qualified; mock or emitted-only paths are not called native support.
- [ ] Each CPU/OS/profile cell has explicit capability and execution evidence.
- [ ] Bun and HotSpot comparison modes are matched, pinned and reproduced with correctness, p95 and memory.
- [ ] Claimed speed wins meet their declared confidence and workload scope; missing comparator targets remain explicit.
- [ ] Phase 3/4, debug/release and constrained profiles retain their resource/closure requirements.
- [ ] Target-specific default cutovers occur only after the corresponding implementation and evidence gates pass.

## 21. Evidence and references

Repository source links below are pinned to the review snapshot unless explicitly identified as the historical report merge. Historical design documents describe prior decisions and partial states; current source and retained execution evidence take precedence when status differs. This review inspected source and existing evidence; it did not build or execute Simple, Bun or HotSpot.

### Repository sources

- **R00:** [Reviewed release snapshot][R00].
- **R01:** [RC72 Simple/Bun performance report][R01].
- **R02:** [Report merge commit, PR #13268][R02].
- **R03:** [Existing interpreter/JIT/Bun/Python comparison harness][R03].
- **R04–R05:** [CLI source routing and receipts][R04]; [interpreter driver and cached SMF route][R05].
- **R06–R10:** [Static JIT lane][R06]; [Cranelift lane][R07]; [hybrid JIT interpreter][R08]; [execution manager binding][R09]; [soft execution service][R10].
- **R11–R14:** [Tiered manager][R11]; [`.sprof` bridge][R12]; [optimizer plugin registry][R13]; [optimizer identity/cache contract][R14].
- **R15–R16:** [MIR target context][R15]; [backend capability attestation][R16].
- **R17–R19:** [Observer contract][R17]; [profile fold][R18]; [bare-metal Spy emitter][R19].
- **R20–R24:** [Common linker contracts][R20]; [shared relocation formulas][R21]; [architecture relocation engine][R22]; [linker object provider][R23]; [loader object provider][R24].
- **R25–R30:** [Lazy loader services][R25]; [generic JIT instantiator][R26]; [hot-swap image pins][R27]; [module loader replacement][R28]; [mapping owner][R29]; [age sweeper][R30].
- **R31–R34:** [Linker selection/qualification guide][R31]; [JIT backend scaffolding][R32]; [hotspot planner][R33]; [accepted shared-linker design][R34].
- **R35–R40:** [Existing cache contracts][R35]; [optimization workflow][R36]; [relocation partitioner][R37]; [file-image publisher][R38]; [semantic cache/invalidation helpers][R39]; [generic target helper][R40].
- **R41–R44:** [Executable mapping transaction][R41]; [existing hotspot architecture][R42]; [hotspot detailed design][R43]; [profile-guided executable optimization architecture][R44].

### External primary references

- **E01:** [WebKit JavaScriptCore architecture][E01].
- **E02:** [JDK 25 Class Data Sharing][E02].
- **E03:** [JDK 25 changes, including AOT cache and method profiling][E03].
- **E04:** [LLVM ORC design and implementation][E04].
- **E05:** [Cranelift documented architecture coverage][E05].
- **E06–E07:** [Bun installation/platform documentation][E06]; [Bun 1.4 release/platform additions][E07].
- **E08:** [Microsoft executable-memory protection and cache coherency][E08].
- **E09:** [Apple silicon JIT porting guidance][E09].
- **E10:** [HotSpot performance enhancements and tiered compilation][E10].

[R00]: https://github.com/ormastes/simple/commit/ebfbdb137b53164332cf076e97df76fe6a82baf3
[R01]: https://github.com/ormastes/simple/blob/ebfbdb137b53164332cf076e97df76fe6a82baf3/doc/10_metrics/compiler/simple_jit_bun_performance_2026-12-01.md
[R02]: https://github.com/ormastes/simple/commit/513ea4216e2d4bb825c55f143d82b4dda1fb985e
[R03]: https://github.com/ormastes/simple/blob/ebfbdb137b53164332cf076e97df76fe6a82baf3/scripts/perf/interp_jit/profile-interpreter-jit-vs-bun-python.shs
[R04]: https://github.com/ormastes/simple/blob/ebfbdb137b53164332cf076e97df76fe6a82baf3/src/app/io/_CliCommands/run_commands.spl
[R05]: https://github.com/ormastes/simple/blob/ebfbdb137b53164332cf076e97df76fe6a82baf3/src/compiler/80.driver/driver_api_interpret.spl
[R06]: https://github.com/ormastes/simple/blob/ebfbdb137b53164332cf076e97df76fe6a82baf3/src/compiler/70.backend/backend/static_jit_lane.spl
[R07]: https://github.com/ormastes/simple/blob/ebfbdb137b53164332cf076e97df76fe6a82baf3/src/compiler/70.backend/backend/static_backend_cranelift_jit_lane.spl
[R08]: https://github.com/ormastes/simple/blob/ebfbdb137b53164332cf076e97df76fe6a82baf3/src/compiler/70.backend/backend/jit_interpreter.spl
[R09]: https://github.com/ormastes/simple/blob/ebfbdb137b53164332cf076e97df76fe6a82baf3/src/compiler/95.interp/execution/mod.spl
[R10]: https://github.com/ormastes/simple/blob/ebfbdb137b53164332cf076e97df76fe6a82baf3/src/app/io/jit_sffi.spl
[R11]: https://github.com/ormastes/simple/blob/ebfbdb137b53164332cf076e97df76fe6a82baf3/src/compiler/95.interp/execution/tiered_jit_manager.spl
[R12]: https://github.com/ormastes/simple/blob/ebfbdb137b53164332cf076e97df76fe6a82baf3/src/compiler/95.interp/execution/sprof_hotspot_bridge.spl
[R13]: https://github.com/ormastes/simple/blob/ebfbdb137b53164332cf076e97df76fe6a82baf3/src/compiler/60.mir_opt/optimizer_plugin.spl
[R14]: https://github.com/ormastes/simple/blob/ebfbdb137b53164332cf076e97df76fe6a82baf3/src/compiler/60.mir_opt/optimizer_kernel_contract.spl
[R15]: https://github.com/ormastes/simple/blob/ebfbdb137b53164332cf076e97df76fe6a82baf3/src/compiler/00.common/mir_target_context.spl
[R16]: https://github.com/ormastes/simple/blob/ebfbdb137b53164332cf076e97df76fe6a82baf3/src/compiler/00.common/backend_plugin/model.spl
[R17]: https://github.com/ormastes/simple/blob/ebfbdb137b53164332cf076e97df76fe6a82baf3/src/lib/common/trace/observer_contract_v1.spl
[R18]: https://github.com/ormastes/simple/blob/ebfbdb137b53164332cf076e97df76fe6a82baf3/src/lib/common/trace/observer_profile_v1.spl
[R19]: https://github.com/ormastes/simple/blob/ebfbdb137b53164332cf076e97df76fe6a82baf3/src/lib/nogc_async_mut_noalloc/spy/bm_spy_emitter.spl
[R20]: https://github.com/ormastes/simple/tree/ebfbdb137b53164332cf076e97df76fe6a82baf3/src/lib/common/linker
[R21]: https://github.com/ormastes/simple/blob/ebfbdb137b53164332cf076e97df76fe6a82baf3/src/compiler/70.backend/linker/gpu_smf/smf_reloc_formulas.spl
[R22]: https://github.com/ormastes/simple/blob/ebfbdb137b53164332cf076e97df76fe6a82baf3/src/compiler/70.backend/linker/reloc_engine.spl
[R23]: https://github.com/ormastes/simple/blob/ebfbdb137b53164332cf076e97df76fe6a82baf3/src/compiler/70.backend/linker/object_provider.spl
[R24]: https://github.com/ormastes/simple/blob/ebfbdb137b53164332cf076e97df76fe6a82baf3/src/compiler/99.loader/loader/object_provider.spl
[R25]: https://github.com/ormastes/simple/blob/ebfbdb137b53164332cf076e97df76fe6a82baf3/src/compiler/99.loader/loader/module_loader_services.spl
[R26]: https://github.com/ormastes/simple/blob/ebfbdb137b53164332cf076e97df76fe6a82baf3/src/compiler/99.loader/loader/jit_instantiator.spl
[R27]: https://github.com/ormastes/simple/blob/ebfbdb137b53164332cf076e97df76fe6a82baf3/src/compiler/99.loader/hot_swap_pin.spl
[R28]: https://github.com/ormastes/simple/blob/ebfbdb137b53164332cf076e97df76fe6a82baf3/src/compiler/99.loader/loader/module_loader.spl
[R29]: https://github.com/ormastes/simple/blob/ebfbdb137b53164332cf076e97df76fe6a82baf3/src/compiler/99.loader/loader/object_mapper.spl
[R30]: https://github.com/ormastes/simple/blob/ebfbdb137b53164332cf076e97df76fe6a82baf3/src/compiler/99.loader/loader/generation_sweeper.spl
[R31]: https://github.com/ormastes/simple/blob/ebfbdb137b53164332cf076e97df76fe6a82baf3/doc/07_guide/compiler/linker_selection.md
[R32]: https://github.com/ormastes/simple/blob/ebfbdb137b53164332cf076e97df76fe6a82baf3/src/lib/nogc_sync_mut/jit/jit_backend.spl
[R33]: https://github.com/ormastes/simple/blob/ebfbdb137b53164332cf076e97df76fe6a82baf3/src/compiler/95.interp/execution/tiered_jit.spl
[R34]: https://github.com/ormastes/simple/blob/ebfbdb137b53164332cf076e97df76fe6a82baf3/doc/05_design/compiler/linker/mold_mdsocpp_linker_design.md
[R35]: https://github.com/ormastes/simple/tree/ebfbdb137b53164332cf076e97df76fe6a82baf3/src/compiler/00.common/cache_contract
[R36]: https://github.com/ormastes/simple/blob/ebfbdb137b53164332cf076e97df76fe6a82baf3/.codex/skills/optimize/SKILL.md
[R37]: https://github.com/ormastes/simple/blob/ebfbdb137b53164332cf076e97df76fe6a82baf3/src/compiler/99.loader/loader/smf_reloc_partition.spl
[R38]: https://github.com/ormastes/simple/blob/ebfbdb137b53164332cf076e97df76fe6a82baf3/src/compiler/70.backend/linker/native_image_publish.spl
[R39]: https://github.com/ormastes/simple/blob/ebfbdb137b53164332cf076e97df76fe6a82baf3/src/compiler/99.loader/loader/module_loader_semantic.spl
[R40]: https://github.com/ormastes/simple/blob/ebfbdb137b53164332cf076e97df76fe6a82baf3/src/lib/common/target.spl
[R41]: https://github.com/ormastes/simple/blob/ebfbdb137b53164332cf076e97df76fe6a82baf3/src/compiler/99.loader/loader/exec_mapping.spl
[R42]: https://github.com/ormastes/simple/blob/ebfbdb137b53164332cf076e97df76fe6a82baf3/doc/04_architecture/compiler/optimization/optimization_plugin_jit_hotspot.md
[R43]: https://github.com/ormastes/simple/blob/ebfbdb137b53164332cf076e97df76fe6a82baf3/doc/05_design/runtime/optimization_plugin_jit_hotspot.md
[R44]: https://github.com/ormastes/simple/blob/ebfbdb137b53164332cf076e97df76fe6a82baf3/doc/04_architecture/app/compiler/pure_simple_profile_guided_executable_optimization_2026-06-01.md
[E01]: https://docs.webkit.org/Deep%20Dive/JSC/JavaScriptCore.html
[E02]: https://docs.oracle.com/en/java/javase/25/vm/class-data-sharing.html
[E03]: https://docs.oracle.com/en/java/javase/25/migrate/significant-changes-jdk-25.html
[E04]: https://llvm.org/docs/ORCv2.html
[E05]: https://cranelift.dev/
[E06]: https://bun.com/docs/installation
[E07]: https://bun.com/blog/bun-v1.4
[E08]: https://learn.microsoft.com/en-us/windows/win32/api/memoryapi/nf-memoryapi-virtualprotect
[E09]: https://developer.apple.com/documentation/Apple-Silicon/porting-just-in-time-compilers-to-apple-silicon
[E10]: https://docs.oracle.com/en/java/javase/25/vm/java-hotspot-virtual-machine-performance-enhancements.html


## 22. Astra release-branch review and implementation update · 2026-12-01

<!-- codex-design: Preserve the supplied combined plan in sections 1–21 and append the dated architecture and implementation review. -->
<!-- codex-architecture: MIR owns semantic legality. The loader owns executable publication and lifetime. -->

### Evidence boundaries

The supplied plan fixes its December 1 comparison at `ebfbdb137b53164332cf076e97df76fe6a82baf3`. This edition preserves the complete supplied document above. Astra reviewed release source at `ff25730c46f64d6198a15596eacd6f9ca413fb65`. The integration worktree returned `2cabf707dd7f6e6ed023117cf544e4c10ef5cfec` from `git rev-parse HEAD`. The two commits have identical content for the partitioner, ordinary loader, native group batch loader, JIT policy and tier manager reviewed here. [Fixed design baseline](https://github.com/ormastes/simple/tree/ebfbdb137b53164332cf076e97df76fe6a82baf3) · [Reviewed release source](https://github.com/ormastes/simple/tree/ff25730c46f64d6198a15596eacd6f9ca413fb65) · [Integration base](https://github.com/ormastes/simple/tree/2cabf707dd7f6e6ed023117cf544e4c10ef5cfec)

The RC72 report measured a Windows CLI built from `cfee5deb62f144289837451fbbd45c94454af84e`. Its arithmetic JIT requests used the interpreter. Its recursive `fib(20)` terminated with `0xC0000005` in both tested Simple modes. Native throughput, comparator ratios and corrected recursion on the release branch require fresh execution receipts. [Retained RC72 measurements](../../../10_metrics/compiler/simple_jit_bun_performance_2026-12-01.md)

### SMF relocation lookup

At the reviewed revision, the partitioner tests each relocation against every code symbol. The ordinary module loader and native group loader both construct function inventories. Native group validation also calculates a partition that the application pass rebuilds. [Partitioner](https://github.com/ormastes/simple/blob/ff25730c46f64d6198a15596eacd6f9ca413fb65/src/compiler/99.loader/loader/smf_reloc_partition.spl) · [Ordinary loader](https://github.com/ormastes/simple/blob/ff25730c46f64d6198a15596eacd6f9ca413fb65/src/compiler/99.loader/loader/module_loader.spl) · [Batch loader](https://github.com/ormastes/simple/blob/ff25730c46f64d6198a15596eacd6f9ca413fb65/src/compiler/99.loader/loader/smf_group_batch_load.spl)

**Reviewed implementation.** The patch recognizes an already ordered, disjoint inventory and uses upper-bound binary search. Relative to the baseline, it changes how the loader finds a candidate owner. Its eligibility and error rules are as follows.

1. Return an empty partition immediately for empty relocation input. Qualify the inventory once by checking named section-zero functions with nonnegative offsets, positive sizes and ascending, disjoint ranges. Compare differences of ordered starts to the preceding size to avoid overflowing an exclusive endpoint.
2. For qualified inventories find the last start at or below the patch offset. Require complete containment of the four- or eight-byte patch before rebasing. A gap or an overrun still reports the unclaimed relocation error.
3. Preserve exhaustive search for other inventories. Overlapping declarations can have exactly one full-width owner. Reject the same ambiguous or unowned patches as the baseline.
4. Preserve wire-type and offset-validation order, empty-name handling, first-error precedence, local rebasing, symbol index, relocation type, addend and per-owner input order.
5. Exercise adjacent functions, gaps, unordered or nested symbols, one or two full-width owners, signed-limit offsets, empty input and nonmonotonic patches within one bucket. [Original partition spec](https://github.com/ormastes/simple/blob/ff25730c46f64d6198a15596eacd6f9ca413fb65/test/01_unit/compiler/loader/smf_reloc_partition_spec.spl) · Local, unmerged regression candidate: `test/01_unit/compiler/loader/smf_reloc_lookup_order_spec.spl`

For S symbols and R relocations, the ordered path takes O(S + R log S) ownership comparisons with constant additional index storage. The exhaustive fallback retains O(R × S) comparisons. Dictionary and bucket costs are separate. These bounds describe the algorithm. Measuring elapsed time and memory still requires matched runs on identified binaries.

Reusing the native group validation partition is a separate opportunity. It requires identical immutable inputs across both passes and measurement of the retained-memory cost across a batch.

### JIT fact construction

The reviewed release manager declares Interpreted, Fast and Optimized and explicitly caps its implemented promotion accounting at Fast. Keep provider selection and tier accounting independent of actual native entry. [Tier policy](https://github.com/ormastes/simple/blob/ff25730c46f64d6198a15596eacd6f9ca413fb65/src/compiler/95.interp/execution/tiered_jit.spl) · [Tier manager](https://github.com/ormastes/simple/blob/ff25730c46f64d6198a15596eacd6f9ca413fb65/src/compiler/95.interp/execution/tiered_jit_manager.spl)

In the reviewed implementation, the policy appends variable-analysis facts directly to the consumer's accumulated facts. The existing list-returning API calls the same helper with an empty prefix. This removes the temporary variable-fact list and the second traversal in both the profile plan builder and the backend plugin fact builder. The five eligibility conditions, fact order, rejection reasons and admission checks stay the same. The new specs compare exact fact arrays for eligible and ineligible profiles. Local, unmerged JIT regression candidate: `test/01_unit/compiler/interpreter/tiered_jit_fact_append_spec.spl`

### Acceptance and ownership

The source review found no P0 or P1 issue in the two edited modules and their focused specs. This judgment covers source-level parity. It supplies no native entry, runtime test pass, timing, memory, cache-hit, comparator or release qualification. The completion gates in section 20 require individual evidence as designed.

Lower-model sidecars are N/A. The root task owner integrates the change. Astra is the final architecture reviewer.
