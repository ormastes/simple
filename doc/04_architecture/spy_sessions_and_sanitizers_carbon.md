# Architecture v1 — Spy Sessions & LLVM-Independent Sanitizers (Carbon)

**Date:** 2026-12-11 (KST)
**Audited & Synchronized Base:** `origin/release/1.0.0` at `b3e6a1b885d43faa73739e3d22269f8e115f39ee`
**Companion Review & Replan:** [spy_sessions_and_sanitizers_carbon_review_replan_2026-12-11.md](../03_plan/release/1.0.0/spy_sessions_and_sanitizers_carbon_review_replan_2026-12-11.md)
**Detail Design v1:** [spy_sessions_and_sanitizers_carbon_design_2026-12-11.md](../05_design/spy_sessions_and_sanitizers_carbon_design_2026-12-11.md)

---

## 1. MDSOC+ Five-Plane Ownership Model

```mermaid
flowchart TD
    S["Source & Profiles (@sanitize, strict_v1 SDN, CLI/SSpec)"] --> P1["Plane 1: Semantic & Origin (50.mir + std-rt-base)"]
    P1 -->|"SemanticOriginV1 + MirCheckOpDescV1"| P2["Plane 2: Build Manifest & Loader Admission (80.driver + 99.loader)"]
    P2 -->|"BuildCheckManifestV1 + JoinpointSlotTable + HotSwapSlot"| P3["Plane 3: Producers & Sanitizer Core (95.interp / Native / GPU + nogc_async_mut)"]
    P4["Plane 4: Spy Session Coordinator & Broker (std-diagnostics + app-dap + src/app/spy)"] -->|"SpyControlRequestV1 (map_epoch)"| P2
    P4 -->|"SpyInterpPlanSnapshotV1 / Activation"| P3
    P4 -.->|"Lazy Analysis Only (no runtime epoch)"| SK["SKLEE Worker Port (Report 2)"]
    P3 -->|"96B TraceEventV1 + <=4032B *.spy.evd + mem.snap"| P5["Plane 5: Evidence Join & 3D Verdict (Atomic *.spy.idx.sdn)"]
    P2 -->|"ManifestSnapshot"| P5
    SK -->|"SymbolicWitnessRef"| P5
    P5 -->|"SDN / JSON / TUI / Pure-Simple GUI"| U["CLI / Caret / CI Gate"]
```

### Plane Responsibilities (Non-Overlapping Authority)

1. **Plane 1 — Semantic & Origin (`50.mir` + `std-rt-base`):** Assigns `SemanticOriginV1` and `MirCheckOpDescV1` *before* lowering erases types, widths, bounds, or SIMD lane masks. Owns pure, allocation-free check predicates (`checked_ops_v1.spl`).
2. **Plane 2 — Build Manifest & Loader Admission (`80.driver` + `99.loader`):** Emits `BuildCheckManifestV1` (including `InlinedInto` / `ProvenSafeFolded` / `EliminatedDead` dispositions), enforces `XRAY_NEVER_MODULE_PREFIXES`, admits runtime providers fail-closed (`observer_resident_admission_v1.spl`), and switches native call targets via RW `JoinpointSlotTable` and 8-slot `HotSwapSlot`.
3. **Plane 3 — Producers & Sanitizer Core (`95.interp`, prepared AOT/JIT, SFFI/GPU adapters, `nogc_async_mut/sanitizer`):** Executes synchronous pre-effect memory/arithmetic checks inside `nogc_async_mut` bounded shadow tables under refcounted `TrackerConsumerLeaseV1`, retaining a sticky first finding and saturating loss counters outside optional trace buffers.
4. **Plane 4 — Spy Session Coordinator & Broker (`std-diagnostics` + `app-dap` + `app-test` `src/app/spy`):** Parses `strict_v1` extension profiles with zero provider-load side effects, serializes epoch-checked control transactions (`(request_id, request_digest)` idempotency), coordinates broker sessions over `<root>/<daemon>/<sid>/spy/`, and lazily dispatches analysis-only SKLEE sessions.
5. **Plane 5 — Evidence Join & Presentation:** Preserves legacy 96-byte `TraceEventV1` and `mem.snap` readers untouched, appends bounded binary findings to `*.spy.evd` (`rt_mem_trace_append_array`), publishes `*.spy.idx.sdn` atomically only after child streams close, and exposes the 3D verdict lattice (`finding x execution x coverage`) identically to CLI, TUI, GUI, Caret, and CI.

---

## 2. Semantic Library Unit & Carbon Pack DAG Alignment

To pass `check-lib-unit-graph.shs`, `check-compiler-app-unit-graph.shs`, and `build-carbon-libs.shs --check-versions` (`NFR-SPY-006`), all imports flow strictly inward/downward:

```mermaid
flowchart LR
    CORE["simple_common / std-core"] --> RTB["simple_common / std-rt-base (SemanticOriginV1, checked_ops_v1)"]
    CORE --> ENC["simple_common / std-encoding (sdn_parse_strict_v1)"]
    RTB --> DIAG["simple_common / std-diagnostics (Spy contracts, codecs, profiles)"]
    ENC --> DIAG
    RTB --> CMIR["compiler_mir / c-mir (MIR descriptors)"]
    RTB --> CLOD["compiler_driver / c-loader (JoinpointSlotTable, HotSwapSlot)"]
    DIAG --> NGA["simple_nogc_async_mut / diagnostics (Authoritative Shadow Core & Lease)"]
    NGA --> NGS["simple_nogc_sync_mut / diagnostics (Thin Facade + XraySpyV1)"]
    NGA --> GCA["simple_gc_async_mut / diagnostics (Thin Facade)"]
    NGS --> GCS["simple_gc_sync_mut / diagnostics (Thin Facade)"]
    CMIR --> CINT["compiler_interp / c-interp (Per-Entry Checked Dispatch)"]
    DIAG --> CINT
    DIAG --> ADAP["app-dap (DebugServiceBackendV1 Spy Endpoint)"]
    DIAG --> ASPY["app-test (src/app/spy CLI & Join Reader)"]
    ADAP -.->|"File/IPC via <sid>/spy/ (no direct import edge)"| ASPY
```

---

## 3. Three-Counter Concurrency, CAS & Fiber Pinning State Machine

Three independent monotonic counters prevent stale reads, torn switches, and misattributed epochs:
- `map_epoch`: controller configuration version (CAS precondition on `prepare` / `enable` / `disable`).
- `code_generation`: immutable native/JIT body version in `HotSwapSlot` (`0..7` modulo `HOT_SWAP_CAPACITY = 8`).
- `activation_epoch`: runtime-acknowledged observation interval ID recorded in `SpyActivationReceiptV1`.

```mermaid
stateDiagram-v2
    [*] --> Idle: "Launch or attach session"
    Idle --> Preparing: "Control CAS(expected_map_epoch)"
    Preparing --> Idle: "Prepare fails (staged resources freed; prior plan intact)"
    Preparing --> ActiveEpoch: "Commit receipt (map_epoch+1, activation_epoch+1)"
    ActiveEpoch --> FiberPinned: "Call enters body -> hot_swap_read_begin(code_gen)"
    FiberPinned --> ActiveEpoch: "Return / unwind / cancel -> hot_swap_read_end()"
    ActiveEpoch --> Draining: "request_stop() [idempotent]"
    Draining --> Draining: "drain() TimedOut (retains buffers & session)"
    Draining --> Drained: "drain() complete & old pins == 0"
    Drained --> [*]: "Publish *.spy.idx.sdn atomically; release lease"
```

- **Crash & Retry Recovery (`SPY-05`, `SPY-15`):** Each control transaction writes `(request_id, request_sha256)` to the target's receipt log at commit. Client restart + retry with identical `(request_id, request_sha256)` returns the committed receipt once; reusing `request_id` with a different `request_sha256` fails with `InvalidArgument`; a dead target with no committed receipt yields `Indeterminate`.
- **No Hook Deadlocks (`NFR-SPY-003`):** The single controller never waits for a safepoint while holding a producer ring lock, and hooks return `Busy` rather than calling `drain()` on themselves.

---

## 4. Three-Dimensional Verdict Lattice (`Finding x Execution x Coverage`)

Every Spy run/analysis outputs three orthogonal dimensions so terminal failures, trace transport loss, or test expectations never mask confirmed findings (`SPY-17`):

| Scenario (Report 0) | `finding_status` | `execution_status` | `coverage_status` | CI / SSpec Interpretation |
|---|---|---|---|---|
| 1. Valid concrete control; all required sites executed; 0 losses | `CleanZeroFindings` | `Completed` | `Complete(exercised_sites)` | Clean-run gate **PASS**; publishes concrete fixture ID. |
| 2. Confirmed stale handle followed by trace ring saturation | `ConfirmedDefect(count>=1)` | `Completed` | `PartialTraceRingLoss` (checker summary intact) | Clean-run gate **FAIL**; sticky finding preserved; trace marked partial. |
| 3. Optional backend absent on CI worker | `NoneObserved` | `NotRun` | `UnsupportedTargetOrProvider` | Required cross-target gate remains **OPEN / UNTESTED**. |
| 4. SKLEE worker exhausts solver budget with no witness | `NoneObserved` | `BudgetExhausted(frontier)` | `BoundedIncomplete` | Complete-domain gate **FAIL / INCOMPLETE** (0 findings insufficient). |
| 5. SKLEE witness replays differently in checked native build | `DivergentOutcomes(sym, interp, native)` | `Completed` | `CompletePerEngine` | Preserves all 3 linked build/site outcomes for triage. |
| 6. Negative test intentionally expects stale-handle finding | `ConfirmedDefect(expected)` | `Completed` | `Complete` + `ValidControlClean` | **SSpec scenario PASS** (oracle met), while **captured app outcome = Defect**. |

---

## 5. Track 2 (SKLEE) & Track 3 (Checked Native Codegen) Plug-In Ports

- **Track 2 Port (`SpySymbolicProviderPortV1`):** Lazy-loaded only when `simple spy sklee ...` or `simple.sklee/profile-v1` is invoked. Uses `SpySessionKindV1.SymbolicAnalysis` (`runtime_epoch: None`, never fabricated). Produces `SymbolicWitnessRefV1(witness_id, semantic_build_id, entry_origin, property_id, inputs_sdn, sha256)`; concrete `spy sklee replay` spawns a linked `ConcreteTarget` child run referencing `parent_analysis_id` and `witness_id`.
- **Track 3 Port (`PreparedNativeCheckVariantManifestV1` & `DeviceKernelCheckReceiptV1`):** Qualifies prepared AOT/JIT binaries on x86-64 SysV Linux first. Maps each `MirSiteIdV1` to a `JoinpointSlotTable` entry (`unadvised_target` vs `checked_target`). Device launches carry separate `host_scope` and `device_scope` receipts (`fence_seq`, `kernel_sha256`, `convergent_failure_policy`) and never promote host traces to GPU coverage (`SPY-09`, `S18`).


---

## 6. Track 2 (Dynloadable SKLEE) & Track 3 (Host-Default Static + Highly-Dynloadable Codegen) Architecture (Added 2026-12-11)

```mermaid
flowchart LR
    SPY["simple spy (app-test)"] -->|"profile / enable / status / findings / disable (0 SKLEE loads)"| MON["Sanitizer & Trace Path"]
    SPY -->|"on demand: simple spy sklee ..."| DYNK["SpySkleeDynLoaderV1 (simple_spy_analysis_plugin_v1)"]
    DYNK -->|"strict_v1 simple.spy/sklee-v1"| SKW["SkleeEngineV1 (Hash-Consed QF_BV + Atomic SKLW)"]
    CG["Driver Codegen Request (HostDefault vs Target)"] -->|"host default 'native' ELF/Mach-O/COFF"| NAT["Static Resident Native Binary Emitter"]
    CG -->|"cross-ISA / GPU / source / LLVM / Cranelift"| DYNC["DynamicBackendPluginLease (simple_backend_plugin_v1)"]
    NAT -->|"2-stage [start,end) PC Map + MachVerify"| PC["Spy Evidence Join & Replay"]
```

---

## 7. Production Checked Interpreter & End-to-End Wiring (Added 2026-12-15)

To avoid cyclic imports across `app-test`, `app-compile`, `c-interp`, `c-backend`, and `std-diagnostics` (`scripts/check/lib_unit_graph/compiler_app_unit_deps.txt`), the production interpreter pipeline routes cleanly through two layers:
1. **`app-compile` (`src/app/compile/spy_mir_interp_runner_v1.spl`):** Parses `.spl` source, validates `@sanitize` / `@no_sanitize` / `@sklee` attributes via `compiler.frontend.sanitize_attrs_v1`, lowers AST -> HIR -> MIR, applies `driver_xray_policy`, and executes `MirInterpreter.set_spy_plan_v1(...)` (`c-interp`) using only `std-rt-base` scalar/string contracts.
2. **`c-backend` (`src/compiler/70.backend/backend/spy_hir_interp_hook_v1.spl`):** Attaches `SpyHirInterpSessionV1` to `EvalContext` (`env.spl`) and `InterpreterBackendImpl` (`interpreter*.spl`) for HIR-interpreter checking with zero fast-path overhead when `None`.
3. **`app-test` (`src/app/spy/session_cli_v1.spl`):** Exposes `simple spy run` over both `mir_interpreter` and `hir_interpreter`, persists session state and evidence bundles (`*.spy.evd` / `*.spy.idx.sdn`), and links `sklee replay` runs to concrete interpreter executions.

- **Plane 6 — Dynloadable SKLEE (`std-diagnostics`):** Decouples `sklee_profile_strict_v1` & `sklee_engine_v1` from core compiler/Spy startup behind `SpySkleeDynLoaderV1`. Symbolic analysis never allocates runtime observation epochs (`runtime_epoch_opt: nil`), persists checksummed `SKLW` witnesses atomically, and feeds concrete witnesses into Track 1/3 replay.
- **Plane 7 — Host-Default Static vs Highly-Dynloadable Codegen (`std-rt-base`, `c-common`, `c-backend`):** Enforces a strict residency boundary where ONLY host-architecture default `native` binary emission is static-resident, while every other codegen provider/target routes through `DynamicBackendPluginLease` and V2 attestation, coupled with post-regalloc machine verification, two-stage ASLR-safe PC origin maps, masked CPU SIMD legalization, and staged-lease GPU kernel dispatch.
