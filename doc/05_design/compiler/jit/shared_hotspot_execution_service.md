# Shared Hotspot / JIT Execution Service

**Date:** 2026-12-01
**Target branch:** `release/1.0.0`
**Source snapshot for every `path:line` below:** `5cdbf19f94d` (`origin/release/1.0.0`)
**Status:** design + source inventory. Docs only. No compiler, JIT, browser or
benchmark was executed for this document, so it contains no measured numbers and
claims no working second tier, no deoptimizer and no IR entry.

**Parent design:** *Simple Web — Shared Execution, UTF-8 Text, and Secure GUI
Integration* (owner design, 2026-12-01; lands separately through the web
shared-execution doc lane). This document details its decisions D01, D02, D12
and D14 and its sections 4.3, 5.4 and 6.1–6.4 for one owner: the shared
hotspot/JIT execution service. Where the two disagree, the parent wins.
**Sibling:** `doc/05_design/ui/web/simple_page_script_shared_execution.md`
(PR #13335, SimpleScript on the shared compiler) is a consumer of this service.

All new type, function, extern and directory names below are design vocabulary
until an implementation PR links them to source.

## 1. Scope

One service gives Simple, SimpleScript (SS), JS and WASM the same answers to:
which function is this, how hot is it, is compiling it worth the cost, what code
version is current, and how does a caller reach it. It owns no language
semantics. A language provider hands it validated IR and typed metadata; it
never hands it source text to re-parse (D02).

Out of scope: JS object model, WASM decoding/validation, DOM, GC design, the
seed's sandbox mechanics (import allow-list, fuel, trap safety, type-check,
typed text/handle/callback marshalling — owned by the concurrent seed lane,
branch `work/seed-jit-sandbox-20261201`; see §8.5).

## 2. Inventory (source-verified at the snapshot)

### 2.1 Tiered manager and hotspot planner — owner `compiler/95.interp/execution`

| Piece | Location | State |
|---|---|---|
| Config, tiers | `src/compiler/95.interp/execution/tiered_jit.spl:26` `TieredJitConfig`, `:35` `JitTier {Interpreted, Fast, Optimized}` | Two call-count thresholds only. |
| Profile record | `tiered_jit.spl:40` `FunctionProfile` | Keyed by **function name only**. Carries `source: text`, `typed_mir: bool`, `safe_deopt: bool`, `hotspot_specialized_source: text`. |
| Plan | `tiered_jit.spl:58` `JitHotspotPlan`, `:153` `jit_hotspot_plan_from_profile`, `:889` `jit_hotspot_plan_invalidate`, `:900` `jit_hotspot_consume_plan` | Eligibility = hot count + two caller-supplied booleans. `invalidated` is a plan field, not a code-version state. |
| Backend / budget | `:73` `JitHotspotRebuildPlan`, `:81` `JitHotspotRebuildChoice`, `:279` `jit_hotspot_cost_rank`, `:287` `jit_hotspot_cost_allowed`, `:336` `..._with_cost_budget` | Budget is an ordinal cost class (`free/low/medium/high`), not time or bytes. |
| Pass reporting | `:90` `JitHotspotOptimizationPlan` (`passes`, `skipped_passes`, `plugin_recommendations`, `skipped_plugin_recommendations`), `:827` `jit_hotspot_optimization_plan` | Selected/skipped reporting exists. A selected pass is not proof it ran. |
| Provider | `:103` `JitHotspotSpecializationProvider`, `:926`–`:993` | Provides **specialized source text**. |
| Fact derivation | `:363`–`:408` `_jit_hotspot_source_scan` | Facts come from a byte scan of source. |
| Manager | `tiered_jit_manager.spl:65` `TieredJitManager`; lazy `_ensure_jit` (`:105`); `register_function*` (`:111`–`:144`); `record_call` (`:166`); `_compile_function` (`:212`) | Per-name dictionaries. `record_call` plans, then calls `rt_jit_compile_source` (`:14`, `:32`). Comment at `:194` states no Tier-2 compiler runs; `Fast` stays `Fast`. |
| Native calls | `tiered_jit_manager.spl:16`–`:22` | `rt_jit_call_i64(handle, name, arg)`, `rt_jit_call_void`, `rt_jit_has_function`: lookup by name string, `i64` only. |
| Profile import | `sprof_hotspot_bridge.spl:28` `SprofHotspot`, `:58` `sprof_hotspot_to_profile` | Offline counts into the same name-keyed profile. |
| Execution manager facade | `execution/mod.spl:31` trait `ExecutionManager` (`compile(mir_data: text)` at `:33`), `:60` `LocalExecutionManager` | Backed by `src/app/io/jit_sffi.spl`, a pure-Simple soft fallback with **no externs**; its `rt_exec_manager_compile_mir` (`:357`) rejects serialized MIR (`_looks_like_serialized_mir`, `:128`). |

Other tiered managers that exist and must converge on this owner rather than
gain a sibling:

- `src/lib/nogc_sync_mut/jit/tiered_jit.spl:86` — a thinner `TieredJitManager`
  over `rt_jit_compile_source` (call counts only). The rest of that directory
  (`jit_runner.spl:122`, `jit_layout.spl`, `jit_backend.spl:19`) is a
  bare-metal/remote flat-binary runner, not a hotspot JIT.
- `src/lib/common/js/engine/jit.spl:21` `JitCompiler` with its own `JitIR`,
  guard insertion (`jit_optimizing.spl:45`), guard-failure path (`jit.spl:159`,
  `jit_executor.spl:89`) and `deopt_count` (`jit_baseline.spl:18`). Whether this
  path ever enters native machine code was not established by this inventory.

### 2.2 Seed (Rust) boundary

| Piece | Location | State |
|---|---|---|
| Externs | `src/compiler_rust/compiler/src/interpreter_extern/jit_native.rs:65` `rt_jit_create`, `:81` `..._for_target`, `:115` `rt_jit_backend_name`, `:128` `rt_jit_compile_source`, `:163` `rt_jit_call_i64`, `:188` `rt_jit_call_void`, `:212` `rt_jit_call_i64_i64`, `:237` `rt_jit_has_function`, `:256` `rt_jit_cleanup` | Instances in a global `Mutex<HashMap<i64, LocalExecutionManager>>` (`:18`). |
| Source path | `jit_native.rs:128`–`:160` | parse → `hir::lower` → `lower_to_mir` → `em.compile_module(&mir_module)`. The IR entry is therefore the **last step of an existing path**, not a new backend. |
| Compile API | `codegen/execution_manager.rs:36` trait, `:38` `compile_module(&mut self, mir: &MirModule) -> Result<CodeInfo, String>`; `codegen/local_execution.rs:78`; `codegen/jit.rs:1` (Cranelift `JITModule`) | |
| MIR shape | `mir/inst_enum.rs:35` `MirInst`; `mir/blocks.rs:11` `Terminator {Return, Jump, Branch, Switch, Unreachable}`; `mir/function.rs:366` `MirModule` | `MirModule` derives only `Debug, Clone` — **no serialized form exists**. No explicit trap terminator. |

### 2.3 Code publication, W^X, versions (D12) — owner `compiler/99.loader`

| Piece | Location | State |
|---|---|---|
| Executable memory | `src/compiler/99.loader/smf_mmap_native.spl:202` `native_alloc_exec_memory`, `:213` `native_alloc_rw_memory`, `:241` `native_write_exec_memory`, `:263` `native_make_executable`, `:268` `native_flush_icache`, `:217` `native_free_exec_memory` | RW → RX transition and icache flush exist for loaded modules. |
| W^X refusal | `src/runtime/platform/unix_common.h:380` `rt_mmap_raw` (refuses W+X at `:383`), `:402` cache clear, `:411` `rt_mprotect`; `src/runtime/runtime_native.c:830` | |
| Stable entry cell | `99.loader/joinpoint_slots.spl:127` `RetiredTarget {slot_id, target, generation}`, `:277` `dispatch_target`, `:289` `patch_cell` | Slot-cell indirect-call table with retirement by generation and reader pins. The existing mechanism to publish through. |
| Version pin | `99.loader/hot_swap_pin.spl:51` `HotSwapSlot`, `:126` `hot_swap_try` (one CAS `observed → observed+1`), `:151` rollback, `:176` `hot_swap_read_begin`, `:199` `hot_swap_reclaim`; design `doc/05_design/compiler/hot_swap/hot_swap_identity_pin_2026-11-23.md` | Unit of swap is one SMF library unit. Segment mapping/unload are not yet wired to the slot (that doc's remaining work). |
| Retirement | `99.loader/loader/generation_sweeper.spl:41` | Epoch eviction of JIT symbols. |
| Seed-side memory | `src/compiler_rust/runtime/src/loader/memory/mod.rs:68` `ExecutableMemory`, `memory/posix.rs:23`/`:52` | |
| Pure-Simple linker | `src/compiler/70.backend/linker` | No code-version concept found (only a GPU handle generation at `gpu_smf/smf_link_profile.spl:225`). No `CodeVersion` type exists anywhere. |

### 2.4 Deopt / OSR / safepoints

No OSR, frame-state map, stack map or guard-exit mechanism exists for Simple or
seed-compiled code. `safe_deopt` is only a boolean
(`tiered_jit.spl:47`, `:126`; `tiered_jit_manager.spl:118`;
`sprof_hotspot_bridge.spl:74`). Safepoints exist for the runtime pool and GC
analysis only (`src/compiler_rust/compiler/src/mir/lower/lowering_stmt.rs:216`,
`src/compiler/55.borrow/gc_analysis/roots.spl:153`). A replay event named
`Deoptimize` exists (`src/lib/nogc_sync_mut/replay/adapters/jit_replay_event.spl:5`).

### 2.5 Profile records

`src/lib/common/trace/observer_profile_v1.spl:13` `TraceFunctionProfileV1`
(`function_id`, `calls`, `inclusive_ns`, `exclusive_ns`, `max_depth`), `:39`
`trace_profile_fold_v1`; sprof loaders `src/app/optimize/sprof_loader.spl:25`/`:43`;
XRay `src/lib/nogc_sync_mut/trace/xray_spy_v1.spl:146`,
`src/compiler/70.backend/backend/native/xray_sled_emit.spl:50`. No `ProfileKey`
type exists.

### 2.6 WASM

No typed, validated WASM IR struct was found in pure Simple. The browser path
is the JS-engine evaluator described in the parent design (§2.1 "Browser WASM
path"); `src/lib/nogc_sync_mut/js/engine/interpreter_native.spl:5897` checks
header/sections and sets a boolean. `src/compiler_rust/wasm-runtime` wraps
wasmer and `src/lib/scv/wasm_executor.spl` drives wasmtime for grammars; neither
is a shared-IR producer.

### 2.7 "TODO 584"

TODO 584 is not in the todo DB at the snapshot (highest id there is 526). It is
added by the open sibling PR #13335 (`doc/08_tracking/todo/todo_db.sdn` on
branch `work/web-simple-script-design-20261201`), which registers ids 581–589:

> 584, TODO, browser, P2, "BLOCKED: no JIT entry accepts HIR/MIR and MIR has no
> guard/deopt exit, so the JS engine cannot reach the shared native tier at all:
> it must not go through generated Simple source (consolidated design D02). Add
> an IR-based compile service with typed call descriptors and guard exits for
> the JS and WASM native tiers (design step 9, JS roadmap step 8)"

§8 below is the specification of that row. The same PR registers the seed
sandbox items this design consumes rather than respecifies: 581 (text/handle/
callback marshalling), 582 (import allow-list), 583 (fuel checks), 588
(recoverable traps and stack limit), 589 (type-check before admission).

## 3. What must change, in one table

| Today | Problem (parent ref) | Replacement |
|---|---|---|
| Profile keyed by name | Counts leak across modules, documents, versions (parent §6.2) | `ProfileKey` (§5.3) |
| `safe_deopt: bool` supplied by caller | A flag reconstructs nothing (parent §2.2) | Removed from eligibility. Speculative tiers require a `RecoveryCapability` that names an executable mechanism (§7) |
| Facts from a source byte scan | Source scan may suggest, never authorize (parent §6.1) | Scan output becomes `candidate hints`; authorizing facts come from checked IR |
| Provider returns specialized **source** | Source regeneration boundary (D02) | Provider returns an IR handle + typed descriptors (§8) |
| Call by name string, `i64` only, global mutex | No typed ABI, no stable entry | `EntryCell` + typed call descriptor (§6, §8.4) |
| Cost class ordinal | Not a time/bytes budget (parent §6.3) | `CompileBudget` with independent time, code-bytes, transient-bytes limits (§5.4) |
| "compiled" = `rt_jit_has_function` | Not proof of entry (D14) | Entered-code evidence (§9) |

## 4. Placement and dependency direction (MDSOC+)

```
src/lib/common/exec_contract/        pure values + pure policy, no I/O, no compiler/browser import
        ^                 ^
        |                 |
compiler/95.interp/execution      language providers (SS, JS, WASM adapters)
  (service facade, owns state)      (register FunctionUnits, own semantics)
        |
        v
compiler/99.loader (entry cells, exec memory, retirement)   seed externs (compile, call)
```

- `src/lib/common/exec_contract/` (≤ 10 files) holds `FunctionUnit`,
  `HostOperation`, `ProfileKey`, `CompileBudget`, `BenefitInput`, `CodeVersion`
  state enum and the pure functions over them. It imports only `std` common
  modules. It must compile and test without `compiler.*` or any browser module.
- `compiler/95.interp/execution` stays the single stateful owner.
  `TieredJitManager` keeps its public methods as a compatibility facade that
  constructs a `FunctionUnit` internally. The two other managers (§2.1) become
  clients; none is deleted in the first step.
- Publication goes through `99.loader` (`joinpoint_slots`, `hot_swap_pin`).
  The service does not allocate executable memory itself.
- State is per service instance and single-writer. Counters that generated code
  or other threads touch are plain atomic cells (CAS / fetch-add); no new lock.
  The seed's global `Mutex` (§2.2) is a seed-internal detail outside this rule
  and is not extended.

## 5. Common contracts

### 5.1 `FunctionUnit`

Immutable once registered. Identity is numeric; names are diagnostics only.

| Field | Meaning |
|---|---|
| `module_id: u64` | Content identity of the module (digest prefix), not a path |
| `language: ExecLanguage` | `Simple`, `SimpleScript`, `Js`, `Wasm` |
| `semantic_version: u32` | Language-semantics/IR-contract version of the producer |
| `function_index: u32`, `site_count: u32` | Numeric function and site identities inside the module |
| `ir: IrHandle` | Opaque handle to **validated** IR owned by the provider (§8.1). Never source text |
| `abi: AbiDescriptor` | Parameter and result value kinds, closure/environment kind, trap/exception behaviour |
| `gc: GcDescriptor` | `None` (no managed references), or the rooting/safepoint contract the unit needs |
| `required_features: u64` | Bit set: linear memory, float, SIMD, tail call, managed refs, host reentry … |
| `host_imports: [HostOperationId]` | Bound operation ids. Authority comes from the calling context, not the unit |
| `eligibility: TierEligibility` | Highest tier this unit may reach and why not higher (§7) |
| `dependencies: [DependencyId]` | Verified assumptions that invalidate the unit's code when broken |
| `budget_hint: CompileBudget` | Provider's upper bound; the service may only tighten it |
| `debug_name: text`, `source_map: SourceMapHandle` | Diagnostics only; never consulted on a hot path |

`AbiDescriptor` value kinds are a closed enum: `I32`, `I64`, `F32`, `F64`,
`Bool`, `TextRef`, `HandleRef`, `CallbackRef`, `Unit`. The last three are
defined by the seed lane's marshalling contract and are only named here. A
language adapter keeps its own `JsValue`/SS value/WASM primitive at the edge;
the common ABI does not widen every integer into a tagged union (parent §4.3).

### 5.2 `HostOperation`

| Field | Meaning |
|---|---|
| `op_id: u32` | Stable id resolved before any hot call |
| `params`, `result` | Exact `AbiDescriptor` kinds |
| `effects: u32` | Bit set: allocates, may trap, may reenter script, may suspend, mutates DOM, invalidates assumptions |
| `authority: CapabilityKind` | Requirement checked against the execution context at bind time |
| `thread_affinity` | `Any`, `Owner`, `Ui` |
| `ownership` | Who owns each reference argument/result and for how long |
| `sync_kind` | `Sync`, `AsyncCompletion`; cancellation token kind if async |
| `limits` | Max argument bytes, max duration class |

An IR host-call instruction carries `op_id` and a context slot. It never carries
a name to resolve at run time. `effects` is what the optimizer consults before
moving or removing a call (§5.3 of the parent).

### 5.3 `ProfileKey`

Counts are attached to a key with every axis below. Two keys that differ in any
axis never share counters, and a profile is a hint — never proof of an
assumption and never a grant of authority.

| Axis | Source |
|---|---|
| `module_id` | Module content identity |
| `function_index`, `site_index` | Site `0xFFFF_FFFF` = whole function |
| `language`, `semantic_version` | From the unit |
| `target_id` | Triple + CPU feature digest |
| `runtime_version` | Service/IR-contract version |
| `host_abi_id` | Digest of the bound `HostOperation` table |
| `instrumentation` | `Counter`, `Sampled`, `Traced` — different overhead, not comparable |
| `policy_id` | Execution-policy identity (e.g. no-JIT, fuel class) |
| `context_epoch` | Document/realm generation. A new document starts at zero |

Two domains are kept separate (parent §6.2): **guest hotness** (keys above) and
**engine hotness** (the engine's own helpers, reported through the existing
`TraceFunctionProfileV1`/sprof/XRay records). An engine helper becoming hot
never promotes a guest function.

Counter kinds per key: `calls`, `backedges`, `native_entries`, `guard_exits`,
`traps`. When no observer is attached the record path allocates nothing and
builds no text.

### 5.4 Benefit estimate and budgets (parent §6.3)

Promotion from tier *a* to tier *b* is admitted only when

```
remaining_calls_est * saved_ns_per_call_est  >  compile_ns_est + guard_ns_est + profile_ns_est
```

computed in saturating `i64` nanoseconds, **and** each independent budget
holds: `code_bytes_est ≤ code_bytes_budget`, `transient_bytes_est ≤
transient_budget`, `compile_ns_est ≤ foreground_slice_ns` (or a background slot
is available). Bytes are never added to the time inequality.

- `remaining_calls_est` starts as the observed count (a function that ran *n*
  times is assumed to run *n* more) and is capped by a context-lifetime hint.
- `saved_ns_per_call_est` and `compile_ns_est` come from a per-(language, tier,
  backend) table that is **seeded empty** and filled only from measured
  compilations of this service; until a row has data the existing call-count
  thresholds (`TieredJitConfig`) decide. No default constants are invented.
- Failure and instability suppress recompilation: bounded `FailureRecord`s keyed
  by `(ProfileKey, ir digest, tier, backend)`; a unit with a recorded failure or
  repeated guard exits above a limit is not re-planned for the same inputs.

The existing cost classes and pass tables stay as the backend/pass legality
filter; the estimate above decides *whether*, they decide *what*.

## 6. Service operations

| Operation | Contract | Existing code it adapts |
|---|---|---|
| `register(unit) -> UnitId` | Binds immutable validated IR + metadata. Rejects a unit whose IR handle is not marked validated or whose imports are unbound | `TieredJitManager.register_function*` |
| `record(key, kind, n)` | Adds to a counter; no allocation when unobserved | `record_call`, `hot_call_counts` |
| `plan(unit_id) -> CompilePlan` | Pure: selected tier/backend, selected + skipped passes with reasons, budgets, benefit inputs | `jit_hotspot_plan_*`, `jit_hotspot_rebuild_choice`, `jit_hotspot_optimization_plan` |
| `compile(plan) -> UnpublishedCode` | Produces a complete code object + metadata; not reachable by callers | `_compile_function` → seed |
| `publish(unpublished) -> CodeVersion` | One atomic admission into the unit's `EntryCell` | `joinpoint_slots.patch_cell`, `hot_swap_try` |
| `invalidate(dependency_id)` | Marks dependent versions unusable for **future entries** and requests recovery for active frames | `jit_hotspot_plan_invalidate` (plan-level today) |
| `recover(frame) / retire(version)` | Resume in a valid lower tier; reclaim when pins drain | `RetiredTarget`, `hot_swap_reclaim`, `generation_sweeper` |

### 6.1 Code version states

`Unpublished → Current → Superseded → Retired`, plus `Invalid` (reachable from
`Current`/`Superseded`). Rules:

1. A failed compile leaves the cell untouched and releases the failed object.
2. `publish` is one CAS on the cell generation; a lost race discards the new
   object (same rule as `hot_swap_try`).
3. A caller that already loaded a target keeps it until it returns or reaches a
   transition point; it pins the generation while inside.
4. `Retired` requires zero pins from frames, callbacks, continuations, profiler
   readers and recovery records.
5. `Invalid` code is never entered again. Keeping it mapped for active frames
   does not authorize continuing under the broken assumption; such frames must
   reach a guard/safepoint and recover. Until §7's recovery exists, no tier that
   can become `Invalid` while active is admitted.

### 6.2 `EntryCell`

One cell per `(UnitId)`: `{target: code address or interpreter trampoline,
version: u32, generation: i64, native_entries: i64}`. Callers hold the cell
index, never a name. The initial target is the interpreter (or AOT) entry, so
"not compiled" and "compiled" share one call path.

Interim seed binding: the seed currently resolves by name under a mutex. Until
the seed exposes entry addresses, the cell's `target` is a `(jit_handle,
function_index)` pair resolved once at publish, and the call goes through the
typed call extern (§8.4). That interim path is a baseline-tier mechanism only
and is labelled as such in evidence (§9).

## 7. Tiers and JS specialization prerequisites

| Tier | Admission | Exists today? |
|---|---|---|
| T0 interpreter / AOT entry | Always | Yes |
| T1 baseline native | Validated IR; no assumption that can be invalidated; traps and (if `gc ≠ None`) safepoint metadata exact | Source-fed form exists for Simple (`Fast`). IR-fed form: §8 |
| T2 optimizing, nonspeculative | T1 conditions + passes whose legality is proven from IR and `HostOperation.effects` | No compiler runs it today |
| T2 speculative | `RecoveryCapability = FrameState` (below) executable and tested | No |
| OSR | Separate gate: loop-entry frame/local reconstruction | No |

`TierEligibility` replaces `safe_deopt`. It is computed, not declared: a unit is
capped at the highest tier whose prerequisites the service can name in code.

JS order of work (parent §6.4), strictly:

1. **Baseline without assumptions.** JS semantic operations stay runtime calls.
2. **Guarded helper fast paths with a local slow path.** A guard failure
   branches to the generic helper inside the same frame; no frame is
   reconstructed, so no deoptimizer is needed. `guard_exits` counters feed
   suppression.
3. **Invalidation dependencies for future entries only** (shape/prototype
   epochs checked at function entry).
4. **Frame-level deoptimization**, admitted only when all of these are
   executable and tested: frame-state maps per guard (value location for every
   live interpreter slot), reconstruction of elided values/objects, exception
   continuation, GC root maps at each exit, exact continuation points, and the
   rule that a host mutation performed before the exit is never replayed.
5. **OSR**, separately.

The JS engine's existing `JitIR.Guard`/`deopt_count` code is input to step 2–4,
to be re-homed onto these contracts, not a parallel service.

## 8. Seed IR entry (the "TODO 584" item)

### 8.1 Principle

The producer validates for its own language; the seed **re-validates
structurally and by type** and trusts nothing. A module that fails validation
compiles nothing and reports a stable error code. This entry is the only way
JS and WASM code reaches the seed backend (D02). Page Simple (SS-web) may use
the sandboxed `rt_jit_compile_source` entry first (TODO 581-583; shared design
Appendix R.4 a; #13335) and moves to this entry once it exists. Otherwise
`rt_jit_compile_source` serves ordinary Simple source only.

### 8.2 Why not "serialize `MirModule`"

`MirModule` has no serialized form and ~125 instruction variants, most of which
encode Simple runtime semantics (collections, interpreter calls, units). Giving
web providers that whole surface would make every variant an attack surface
and would tie producers to seed internals. The entry instead accepts a small
versioned container, **JIR v1**, which the seed decodes and lowers to its own
MIR immediately before the existing `compile_module` call.

### 8.3 JIR v1 container (little-endian, length-prefixed sections)

| Section | Content |
|---|---|
| Header | Magic `SJIR`, `version = 1`, `language`, `semantic_version`, `target_id`, `host_abi_id`, section count, total length |
| Types | Function signatures over `I32/I64/F32/F64/Bool` (reference kinds are added only with the seed lane's marshalling contract) |
| Imports | `(op_id, signature index, effects)` — must match the allow-list bound to the handle |
| Memories | Optional: count 0 or 1; `(min_pages, max_pages)`; the base/length come from the call context, never from the module |
| Functions | `(signature, local types, block count, blocks)`; blocks hold typed register instructions and one terminator |
| Evidence | Optional per-function flag: emit entry-counter increment (§9) |

Instruction set, phase A (no memory): constants; integer add/sub/mul with
**wrapping** semantics; signed and unsigned div/rem that **trap** on zero and on
signed overflow; and/or/xor; shifts and rotates with masked counts; clz/ctz/
popcnt; signed/unsigned comparisons; int width conversions; float
add/sub/mul/div/compare and conversions with explicit trapping-or-saturating
kind; `select`; direct call by function index; host call by import index.
Terminators: `ret`, `jump`, `branch`, `switch`, `trap(code)`.
Phase B (linear memory): typed `load`/`store` with offset, bounds-checked
against the context's memory length, trapping with a fixed code; `memory.size`.
As implemented (item 665), on sandbox handles only: opcodes `0x80..=0x8D`
(loads), `0x90..=0x98` (stores) in WebAssembly order and `0xA0`
(`memory.size`); trap code 256. Each costs one fuel tick. The instance owns the bytes, zero-filled at
`min_pages` and charged to its memory budget. Generated code never holds the
base address: each access is a call to a bounds-checked helper in
`jit_sandbox_native.rs`. `f32` accesses answer `E-JIR-900`, and there is no
`memory.grow` opcode, so a memory keeps its initial length.

Seed validation, all mandatory: section bounds and lengths; every index in
range; every register defined before use on every path; operand and result
types exact; every block terminated; branch arity/types; call signatures;
imports ⊆ allow-list; declared limits (functions, blocks, instructions, locals)
within the handle's caps.

**Named seed gaps** (verified by reading the MIR definitions, not by running
anything): no explicit trap terminator (`Terminator::Unreachable` is a
placeholder, `mir/blocks.rs:36`); no evidence at the snapshot of wrapping vs
trapping integer variants, unsigned div/rem, rotates or bit counts as distinct
MIR operations; no bounds-checked linear-memory access against a
context-supplied length (`Load`/`Store` at `mir/inst_enum.rs:138`/`:141` take a
raw address). The implementation PR must either add these to the lowering
target or lower them to explicit compare-and-branch-to-trap sequences, and must
say which.

### 8.4 Externs (phase A, as implemented)

Source: `src/compiler_rust/compiler/src/interpreter_extern/jit_jir.rs`.
`handle` is an `rt_jit_create` handle. `module_id` is chosen by the caller and
is unique per handle; a function index is an index inside that module.

```
rt_jit_compile_ir(handle: i64, module_id: i64, module: [u8], limits: [u8]) -> text
    # "" on success; otherwise "E-JIR-<code>: <detail>". Nothing is compiled or
    # recorded on a refusal, and the module id stays free.
    # limits = [] for the hard caps, or four little-endian u32
    # (functions, blocks, instructions, registers), each no larger than its cap.
rt_jit_ir_function_count(handle: i64, module_id: i64) -> i64
    # function count, or -1 when the module is not compiled on this handle
rt_jit_call_desc(handle: i64, module_id: i64, function_index: i64,
                 desc: [u8], args: [i64]) -> [i64]
    # desc = parameter kind codes, then the result kind code.
    # Returns [status, value].
rt_jit_entry_count(handle: i64, module_id: i64, function_index: i64) -> i64
    # evidence, §9: 0 for a function compiled without the evidence flag,
    # -1 for an unknown module or function
```

`rt_jit_call_desc` status:

| Status | Meaning |
|---|---|
| 0 | returned; `value` is the result (0 for a unit result) |
| > 0 | trap; `value` is 0. JIR codes: 1 = integer divide by zero, 2 = integer overflow, 256 = out-of-bounds memory access, otherwise the producer's `trap(code)`. A sandbox handle also reports its own stops here: 1 step limit, 2 deadline, 3 memory limit, 4 divide by zero in a runtime call, 5 stack, 6 code fault, 7 denied import, 8 host error. Where the numbers meet (1, 2, or a producer code up to 8), `rt_jit_sandbox_error` decides: it reads `jir trap <code>` for a JIR code only |
| -1 | unknown module or function; no code entered |
| -2 | descriptor differs from the compiled signature; no code entered |
| -3 | more than two arguments: not supported by the interim call path (item 664) |
| -4 | argument count differs from the signature; no code entered |

An unknown handle or a malformed argument is a runtime error, not a status.

Caps bound what reaches `compile_module`, not only the JIR. `blocks` charges
the MIR blocks that lowering produces (a checked division lowers to several)
and, like `instructions` (instructions, switch cases and local registers), is a
total over the module. Hard caps: 1024 functions, 4096 lowered blocks, 65536
instruction units, 1024 registers per function. Measured on aarch64 release:
a module at the block cap (1364 `div_s`) compiles in about 0.1 s, 65535 `add`
in about 0.26 s. Past the caps compile time is still superlinear in the
Cranelift verifier's dominance walk (bug
`jit_verifier_dominance_walk_quadratic_long_chain_2026-12-02.md`); the cap is
what bounds it.

Lowering answers (the "lower them to explicit compare-and-branch" choice
above): `div_s`, `div_u`, `rem_s`, `rem_u` branch to trap 1 on a zero divisor;
`div_s` branches to trap 2 on `INT64_MIN / -1`; `rem_s` by -1 takes a branch
that stores 0, so `INT64_MIN % -1` never reaches an x86_64 `idiv`; shift counts
are masked with `& 63`; a `switch` with a negative case lowers to a compare
chain. A malformed or hostile container is refused by validation
(`E-JIR-0xx`) and never reaches codegen; `E-JIR-050` means a seed defect.

**Unfuelled gate.** JIR on a raw `rt_jit_create` handle has no fuel, so a module
that never returns holds the process-wide JIT lock. `rt_jit_compile_ir` refuses
such a handle with `E-JIR-060` unless the process sets
`SIMPLE_JIT_IR_UNFUELLED=1`; no guest path (item 661, §8.6) may set it. On a
sandbox handle (`rt_jit_sandbox_create`) JIR runs under the instance's step,
time, memory and stack budgets and needs no variable.

Differences from the first draft of this section: `module_id` is passed to
compile, call and evidence (the draft's compile call returned no id), and
`rt_jit_call_desc` takes `[i64]` arguments and returns `[status, value]`
instead of filling a result buffer. Item 664 owns the fixed-width slot form
that non-i64 kinds and more than two arguments need.

Typed call descriptors replace `rt_jit_call_i64`/`_void`/`_i64_i64` for IR-fed
code. A descriptor that does not match the compiled signature is rejected
before the call. Reference-kind arguments use the seed lane's typed
text/handle/callback marshalling and are out of this spec.

### 8.5 Coordination with the seed sandbox lane

At the time of writing, branch `work/seed-jit-sandbox-20261201` had no commits
beyond its base and no PR, so its API is **not yet readable**. This design
therefore names its features (import allow-list, fuel checks, trap safety,
type-check, typed marshalling — TODO 582, 583, 588, 589, 581 in PR #13335) as
required inputs and does not respecify them:

- `rt_jit_compile_ir` takes the allow-list and fuel configuration from the
  handle as that lane defines them; JIR imports are checked against it.
- JIR `trap(code)` and the div/memory traps map onto that lane's trap-safe
  return path; the trap code table is defined once, there.
- The IR-entry implementation PR rebases on the seed lane's PR. One PR per lane.

### 8.6 WASM as the first consumer

WASM needs none of §7 steps 2–5: after validation every operand type is known,
there is no speculation, no shape feedback and no frame reconstruction, and its
traps are a closed set. It therefore exercises `register → plan → compile →
publish → typed call → evidence` end to end with `RecoveryCapability = None`.

Mapping: WASM function → `FunctionUnit{language: Wasm, gc: None}`; function
type → `AbiDescriptor`; import → `HostOperation` (`op_id` bound at
instantiation); linear memory → context memory slot (phase B); `unreachable`,
divide-by-zero, integer overflow, out-of-bounds, indirect-call mismatch →
JIR trap codes; fuel → seed-lane fuel checks at loop headers and calls.

Prerequisite that does not exist yet (§2.6): a pure-Simple WASM
decoder/validator that produces typed validated functions **once per module**.
That belongs to the WASM provider lane. The first slice here needs only
phase A: numeric functions with locals and structured control flow lowered to
blocks (e.g. an integer loop), no memory, no tables, no imports.

Order: (1) phase-A JIR + seed entry + typed call + evidence, proven with a
hand-built JIR module in a spec; (2) WASM numeric functions through it;
(3) phase B memory; (4) imports via `HostOperation`; (5) SS-web through the
normal Simple frontend's IR; (6) JS baseline.

Fuel for JIR code exists on sandbox handles, so guest input goes there; the
unfuelled gate of §8.4 stays closed for it on raw handles. Step (3) is
implemented (item 665); step (2) is implemented over it (§8.7).

### 8.7 The WASM producer and its tier (TODO 584, 2026-12-31)

Code: `src/lib/nogc_sync_mut/js/wasm/wasm_jir_lower.spl` (producer) and
`wasm_jir_tier.spl` (tier). `WasmEngineStore.invoke` puts the tier in front of
`wasm_invoke` for calls from JS; it uses the JS tier's
`WebSharedJitCoordinator`, one per instance, because JIR memory belongs to a
compiled module.

**Validation.** `wasm_decode` checks stack heights, not operand types, so the
producer types every operand over reachable code. It refuses the function on a
mismatch, and refuses every function of a module that did not decode. The
decoder records what the flat code loses (`WasmModule.body_types`: declared
local types, and constants that are not i32/i64).

**A native call is a transaction.** The interpreter's memory and globals are
the state of record; native code works on the sandbox's copy. A normal return
within the step budget commits the written range, globals, result and step
count. Every other outcome discards the copy and runs the call again in the
interpreter, which then produces the exact trap text, step count and memory.
This is the guard exit of this tier: lowered code has no imports, so nothing it
does is visible before the commit. Three discarded calls close the tier.

**Memory.** JIR page 0 is a mailbox (steps, written range, globals); WASM
address `a` is JIR address `a + 65536`, added without wrapping. The size is
compiled in: `memory.grow` is refused, and the page count is compared on every
entry, so growth by other guest code or by JS closes the tier for the instance.

**Steps.** Each block adds the interpreter's own count for it, so a budget is
exceeded at the same step. Native fuel only bounds the discarded run.

**Refused by name** (`wasm-jir-...`): f32, references, multi-value, more than 5
parameters, `call_indirect`, imports, table and bulk operations, `memory.grow`,
`clz`/`ctz`/`popcnt`, unsigned i64 and saturating truncation, f64 unary
operations other than `abs`/`neg`, f64 `min`/`max`/`copysign`, and any caller of
a refused function. Limits: 1024 code slots, 256 blocks and 256 registers per
function; 4096 code slots and 4096 JIR instructions per module; 256
branch-table arms; 256 memory pages. The hot function and what it reaches are
lowered first, then the other exports that still fit.

**Compile budget.** A compiled host never frees what a compilation allocates,
so a page may spend 32768 units (code slots read, JIR instructions made, native
memory pages, 512 per module) and no more: `WasmCompileBudget`. The
`BrowserSession` owns it and hands it to each page's engine store, so neither a
new instance nor navigation refills it, and a rolled-back script gets nothing
back. Refused functions are charged too. Each unit also costs the running task
64 script steps, and no compilation starts in a task that could not pay for the
largest module. Past the budget, calls stay interpreted
(`wasm-jir-page-budget`). Measured 2027-01-01, seed as below: the worst module
found spends the budget in 8 compilations of at most 150 ms each.

**Interpreted hosts.** When the engine itself is interpreted
(`is_interpreter_runtime`), the tier is closed from the start
(`wasm-jir-interpreted-host`): compiling takes far longer there than it saves.
On the seed this is every browser page today, because the JS engine does not
compile under `run` and falls back to the interpreter.

**When it goes native.** Only when a call's measured interpreter time exceeds
twice the estimated crossings (one per call, one per 5 words in, one per word
out). Measured on the seed `/home/yoon/dev/impl-todo-target/bootstrap/simple`
(`run`, JIT host): fib(24) 290 ms -> 1.5 ms; 100,000 rounds of a 64 KiB load
plus a store into 256 bytes 103 ms -> 45 ms; first native call 27 to 70 ms. A
loop that rewrites 64 KiB stays in the interpreter: a crossing costs about
0.4 ms and the seed has no bulk copy for JIR memory.

**Seeds.** A seed without JIR memory opcodes refuses the module (`E-JIR-020`)
and every call stays in the interpreter, numeric functions included, because
every module declares the mailbox.

**Open.** Compiled code is not reused when the same module is instantiated
again: it contains the instance's memory.

## 9. Entered-code evidence (D14)

"Planned", "compiled" and "has symbol" are three different non-proofs of
execution. The service reports, per `CodeVersion`:

| Level | Evidence | Proves |
|---|---|---|
| E0 | plan selected a native tier | nothing about execution |
| E1 | compile returned success; symbol/entry present | code exists |
| E2 | `native_entries > 0`, counted at the call boundary by the component that performs the indirect call | a call was dispatched to the native entry |
| E3 | counter cell incremented **by generated code** in the function prologue (JIR evidence flag), read back through `rt_jit_entry_count` | generated instructions executed |

Acceptance tests and benchmark reports must state the level reached; a tier
claim requires E3 (E2 where the provider cannot emit a prologue counter, stated
explicitly). A result value alone is not evidence: the interpreter computes the
same value. E3 counters are opt-in per unit so production code pays nothing
when unobserved; their cost is to be measured (§10), not assumed.

## 10. Verification plan (nothing below has been run)

Red-first specs, in order:

1. `exec_contract` pure specs: `ProfileKey` axis inequality (each axis alone
   separates counters; a new `context_epoch` reads zero); benefit inequality
   including saturation, empty-table fallback to thresholds, and each budget
   refusing independently; `CodeVersion` transition table including every
   forbidden edge; failure suppression keyed by actual inputs.
2. Manager adaptation specs: existing `TieredJitManager` specs stay green;
   a unit registered without validated IR is refused; two modules with the same
   function name do not share counts; a failed compile leaves the cell on the
   interpreter target.
3. Seed IR entry specs: each validation rule has a rejecting fixture; a
   phase-A module computes the same results as an interpreter oracle over
   boundary inputs (wrapping, division traps, shift masking); descriptor
   mismatch is rejected; E3 counter equals the number of calls made.
4. Negative isolation: an import outside the allow-list fails compile; nothing
   is published after any failure.

Measurements to take with binary identity recorded (`readlink -f` + size/mtime),
alternating run order: `record` cost per call unobserved vs counter vs traced;
`register`/`plan` cost per unit; E3 counter overhead on a tight call loop;
IR-entry compile time vs `rt_jit_compile_source` for an equivalent function;
RSS before/after N registrations.

## 11. Work items

Ids are reserved for this lane (≥ 660) and are **not yet rows in the todo DB**;
the implementation PRs register them. Item 663 implements the IR-entry half of
existing TODO 584 (§2.7). Row 584 stays open for its guard-exit half until
§12 item 7 is decided; it is not closed by 663.

| Id | Item | Blocked on |
|---|---|---|
| 660 | `src/lib/common/exec_contract` contracts + pure policy + specs | this doc landing |
| 661 | `TieredJitManager` registers/plans/publishes through the contracts; `ProfileKey`-keyed counters; `safe_deopt` removed from eligibility | done 2027-01-02, see §14; replacing published code of the same name waits for 662 |
| 662 | `EntryCell` on `joinpoint_slots`/`hot_swap_pin`; version states and retirement | 661; hot-swap segment wiring (existing remaining work) |
| 663 | Seed JIR v1 decode + validate + lower + `rt_jit_compile_ir` (the "584" item), phase A | seed sandbox lane PR; `rotl`/`rotr`/`clz`/`ctz`/`popcnt` lowered in `jit_jir.rs` (2026-12-09), `OP_CONST_F32` lowered for f32 registers (2026-12-18); f32 signature parameters/results and phase-B linear memory remain `E-JIR-900` |
| 664 | Typed call descriptor extern + E2/E3 evidence | 663 |
| 665 | JIR phase B linear memory | 663, seed trap path |
| 666 | Converge `lib/nogc_sync_mut/jit/tiered_jit.spl` and JS `JitCompiler` profiling onto the service | 661 |

## 12. Owner decisions requested

1. **Home of the contracts:** `src/lib/common/exec_contract/` (proposed) vs an
   existing common owner.
2. **JIR v1 vs serializing `MirModule`:** this doc chooses a narrow validated
   container (§8.2). Confirm, or direct otherwise.
3. **Evidence bar:** require E3 for any "native tier" claim (proposed), with E2
   allowed only when stated.
4. **Benefit table seeded empty** (thresholds decide until measured rows exist)
   vs provisional constants.
5. **Who writes the WASM decoder/validator** that feeds §8.6 — this lane or the
   WASM provider lane.
6. **Interim entry cell** through the seed's handle+index call (§6.2) is
   acceptable for baseline, or publication must wait for real entry addresses.
7. **TODO 584 guard exits:** the row asks for guard exits in the same service.
   This design delivers the IR entry and typed descriptors first (WASM,
   nonspeculative) and gates guard/deopt exits behind §7 step 4. Confirm that
   split, or require guard exits in the first IR-entry PR.
8. **Entry cell on `joinpoint_slots`:** that table was built for aspect
   joinpoints. Reuse it for JIT entry cells (proposed) or give JIT cells their
   own table with the same retirement rules.

## 13. Evidence boundaries

Every `path:line` was printed and checked against the file at `5cdbf19f94d`
(part by a search subagent, then re-checked line by line). Statements of absence ("no
`CodeVersion`", "no OSR", "no serialized MIR", "no typed WASM IR") are grep
results over owned code at that snapshot, not proofs. Nothing was compiled or
run. The seed-lane API and the parent design's later parts (§6.5 onward) were
not available when this was written.

## 14. Outcome notes

### 2026-12-18 — TODO 663 remainder: `OP_CONST_F32` landed

The last frozen phase-A opcode, `OP_CONST_F32` (`0x03`), now decodes, validates
and lowers in `src/compiler_rust/compiler/src/interpreter_extern/jit_jir.rs`,
closing the row-663 phase-A slice together with the 2026-12-09 bitops PR #15775:

- Wire form: `dst u32` + 4 little-endian immediate bytes (the f32 bit pattern),
  mirroring `OP_CONST_F64`'s `dst u32` + 8 bytes.
- An f32 register is a real MIR `F32` local (`mir_type` maps `TYPE_F32`). The
  constant lowers as the exact `f64` widening (`ConstFloat`) narrowed back with
  one `Cast F64 -> F32`, the backend's documented narrowing pattern.
- Reject paths keep stable codes: a truncated operand is `E-JIR-001`
  (`E_TRUNCATED`, exactly as `OP_CONST_F64` behaves) and an f32 constant into
  a non-f32 register is `E-JIR-022` (`E_OPERAND_TYPE`).
- Deliberately still `E-JIR-900`: f32 **signature parameters/results** — the
  uniform-i64 call boundary (`build_mir_signature`) does not carry f32 yet, so
  `validate_lowerable` keeps signatures at i32/i64/f64/bool/unit while allowing
  f32 in function registers. Observability of an f32 register through the call
  boundary needs an f32 result or an f32->f64 conversion op, neither of which
  exists in phase A; that is a follow-up, not part of this row.
- Phase-B linear memory landed with row 665 (§8.3). The producer twin
  `src/lib/common/exec_contract/jir_v1.spl` still lists `JIR_OP_CONST_F32` as
  reserved and has no encoder arm for it; teaching the producer the 4-byte
  immediate is a follow-up for the contract lane.

Unit coverage lives in the existing `jit_jir_tests.rs` module
(`const_f32_decodes_validates_and_lowers_to_f32_mir`,
`const_f32_reject_paths_keep_stable_codes`, updated frozen-type fixtures).

### 2027-01-02 — TODO 661: one counter per `ProfileKey`, no `safe_deopt`

`TieredJitManager` (`compiler/95.interp/execution`) keeps no count and no tier of
its own. Both live in `HotspotService` slots; `profile_slots` maps a name to its
slot, and the slot holds the key.

- **Identity.** The module id of a function registered by name is the digest of
  its source. `register_function` with a changed source invalidates the native
  code, clears the cached failure and starts a new key at zero in the same slot
  (`replace_module`), so changing a source over and over takes no more slots. The
  same source again changes nothing and is compared before it is hashed. The advisory `register_function_with_*` forms still
  never replace a registered source. An exec unit is reached by its key only;
  its `debug_name` no longer redirects a name.
- **Proof of native code** belongs to one compile. A JIT handle keeps every symbol
  it ever defined, so a symbol that was there before the compile proves nothing:
  the result is `E-JIT-MISSING-SYMBOL`, also when another function's source
  defined the name. Registering a known key again closes its native entry.
- **Functions without source** get a slot through `observe_unit`: they are
  counted, and eligibility (`unit-ir-not-validated`) keeps them interpreted. The
  service holds 16384 units (was 1024), because the name-keyed counters that
  took the overflow are gone. Past that a function stays interpreted, uncounted.
- **Storage.** All named functions share two units (with and without source), and
  a key whose `function_index` is its slot is found by that index, without a tag.
- **Planning.** `plan_promotion` decides before anything is compiled. A refusal
  (JIT disabled, threshold, budget) is not cached: the next call asks again. Only
  a compile that failed is. Publication is
  `HotspotService.publish`; the name-level tier is read back from it, so
  invalidating a key also closes the native entry by name.
- **`safe_deopt`** is removed: the profile field, the plan fact and reason, the
  parameters, and the check in `jit_hotspot_analysis_has_semantic_proof`.

Nothing that is compiled now can need a deopt exit it does not have. The manager
compiles only the registered source (`tiered_jit_baseline_compile_source`) at the
baseline tier. A specialized source may still be registered as advice, but no
path compiles it, and no producer sets `typed_mir`, so plans that depend on
analysis stay refused. The code rests on no assumption that can break; its units
register with `NoRecovery` and no dependencies. A unit that does name a
dependency is refused under `NoRecovery` (`dependency-needs-recovery`), and no
unit passes the baseline tier, because no optimizing compiler exists.

Guest input has no path to the raw IR entry: the manager has no IR entry, the
library manager and the web coordinator compile JIR through
`SandboxedJitModule` (fuelled handles), and the seed answers `E-JIR-060` on a raw
handle. `SIMPLE_JIT_IR_UNFUELLED` remains a switch for seed tests.

**Remaining.** The seed refuses a second definition of a name on one handle, so
a function that was native and then changed, or was invalidated, fails its next
compile and stays interpreted. That is safe, not fast; the entry cell of item 662
is the fix. Name-level APIs cannot tell two modules apart; callers that have
both use the key-level ones. Item 666 still owns the library manager's per-name
list. NFR-OPJH-003 still asks for a `safe_deopt` fact, which nothing produces or
reads. Proposed text, for the owner to decide: "Runtime hotspot planning shall
require explicit analysis facts such as `typed_mir`; no provider may specialize
from hot-count data alone. A unit with dependencies shall reach a native tier
only if its `RecoveryCapability` gives it a way back."

**Evidence.** All tests and figures come from the Rust bootstrap seed. No
self-hosted binary has run this change.
