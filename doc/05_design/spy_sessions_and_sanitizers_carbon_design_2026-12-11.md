# Detail Design v1 — Spy Sessions & LLVM-Independent Sanitizers (Carbon)

**Date:** 2026-12-11 (KST)
**Audited & Synchronized Base:** `origin/release/1.0.0` at `b3e6a1b885d43faa73739e3d22269f8e115f39ee`
**Architecture v1:** [spy_sessions_and_sanitizers_carbon.md](../04_architecture/spy_sessions_and_sanitizers_carbon.md)
**Carbon Review & Replan:** [spy_sessions_and_sanitizers_carbon_review_replan_2026-12-11.md](../03_plan/release/1.0.0/spy_sessions_and_sanitizers_carbon_review_replan_2026-12-11.md)

---

## 1. Module Inventory

| File | Carbon Pack / Unit | Responsibility | Key Contracts & Error Codes |
|---|---|---|---|
| `src/lib/common/rt_base/semantic_origin_v1.spl` | `simple_common` / `std-rt-base` | Pure semantic build/module/site IDs, MIR check descriptors, folded site dispositions | `SemanticBuildIdV1`, `ModuleInstanceIdV1`, `MirSiteIdV1`, `SemanticOriginV1`, `MirCheckOpDescV1`, `BuildCheckManifestV1` |
| `src/lib/common/rt_base/checked_ops_v1.spl` | `simple_common` / `std-rt-base` | Allocation-free, side-effect-free pre-effect extent, generation, fixed-width arithmetic, shift & lane predicates | `CheckedOpVerdictV1`, `check_object_generation_v1`, `check_extent_bounds_v1`, `check_i64_div_v1`, `check_shift_range_v1`, `check_masked_lanes_v1` |
| `src/lib/common/trace/spy_session_contract_v1.spl` | `simple_common` / `std-diagnostics` | 3-counter session state, control request/receipt, finding record, 3D verdict lattice, Track 2/3 port traits | `SpySessionKindV1`, `SpyCountersV1`, `SpyControlRequestV1`, `SpyActivationReceiptV1`, `SpyFindingV1`, `SpyVerdictV1`, `SpySymbolicProviderPortV1` |
| `src/lib/common/trace/sanitizer_profile_v1.spl` | `simple_common` / `std-diagnostics` | `strict_v1` decoder for `simple.sanitizer/profile-v1` & `simple.sklee/profile-v1` (using `d.keys().len()`), suppression rules | `SanitizerProfileV1`, `SanitizerFamilyV1`, `SanitizerSuppressionRuleV1`, `ProfileDiagnosticV1`, `PROFILE_E_UNKNOWN_FIELD` |
| `src/lib/common/trace/spy_evidence_codec_v1.spl` | `simple_common` / `std-diagnostics` | Length-framed `*.spy.evd` binary frame encode/decode (`<= 4,032` B), overflow-safe prefix reader, `*.spy.idx.sdn` codec | `SPY_EVD_MAGIC`, `SpyEvdFrameHeaderV1`, `SpyRunIndexV1`, `IncompleteTail`, `SchemaIncompatible` |
| `src/lib/common/trace/observer_config_v1.spl` | `simple_common` / `std-diagnostics` | Fix `root.len()` -> `root.keys().len()` at line 138 preserving V1 `trace:` schema compatibility | `trace_config_parse_sdn_v1` |
| `src/lib/common/plugin/aspect_params.spl` | `simple_common` / `std-rt-base` | Register `ASPECT_SANITIZER_PROFILE_EXT_V1` and `ASPECT_SKLEE_PROFILE_EXT_V1` extension IDs | `ASPECT_SANITIZER_PROFILE_EXT_V1`, `ASPECT_SKLEE_PROFILE_EXT_V1` |
| `src/lib/nogc_async_mut/mem_tracker/{mod,types,lease}.spl` | `simple_nogc_async_mut` / `diagnostics` | Authoritative refcounted `TrackerConsumerLeaseV1` + allocation counters/checkpoints (replaces reverse edge) | `TrackerConsumerLeaseV1`, `mem_acquire_lease_v1`, `mem_release_lease_v1` |
| `src/lib/nogc_async_mut/sanitizer/core_engine_v1.spl` | `simple_nogc_async_mut` / `diagnostics` | Bounded generational `ObjectDirectoryV1`, sticky `SanitizerFindingStoreV1`, reentrancy guard, loss counters | `ObjectDirectoryV1`, `ObjectEntryV1`, `SanitizerFindingStoreV1`, `ShadowBudgetPolicyV1` |
| `src/lib/nogc_async_mut/sanitizer/{msan_two_plane_v1,tsan_fasttrack_v1,lsan_reachability_v1}.spl` | `simple_nogc_async_mut` / `diagnostics` | Lazy 4 KiB 2-bit-plane MSan leaves (`memmove` staging), task-keyed FastTrack clocks, checkpoint/root-scan LSan | `MsanTwoPlaneLeafV1`, `TsanFastTrackEngineV1`, `LsanReachabilityScannerV1`, `DowngradedIncomplete` |
| `src/lib/nogc_async_mut/sanitizer/{mod,asan,ubsan,msan,tsan,lsan}.spl` | `simple_nogc_async_mut` / `diagnostics` | Authoritative cooperative APIs over `core_engine_v1` + fixed UBSan/ASan/LSan semantics (`UBSAN_MIN_I64`, `I64_MIN/-1`, `shl`) | `san_enable_all`, `asan_check_bounds`, `ubsan_div_i64`, `ubsan_shl_i64` |
| `src/lib/{nogc_sync_mut,gc_async_mut,gc_sync_mut}/{sanitizer,mem_tracker}/*` | `simple_{nogc_sync_mut,gc_*}` / `diagnostics` | Strict inward forwarding facades to `nogc_async_mut` (zero duplicate mutable globals) | Preserved public module paths & signatures |
| `src/compiler/00.common/_Attributes/{decl_attrs,attribute_schema_v1}.spl` | `compiler_front` / `c-common` | `@sanitize` and `@no_sanitize(reason: ...)` in `AttrTagDomainKind.Closed` + `SPL-TAG-001` EasyFix | `SanitizeAttrV1`, `NoSanitizeAttrV1`, `E_UNKNOWN_TAG` |
| `src/compiler/80.driver/driver_xray_policy.spl` | `compiler_driver` / `c-driver` | Add `*.sanitizer.*` and `common.rt_base.checked_ops*` to `XRAY_NEVER_MODULE_PREFIXES`; check `simple.sanitizer/profile-v1` | `XRAY_NEVER_MODULE_PREFIXES` |
| `src/compiler/95.interp/{mir_interpreter,spy_checked_dispatch_v1}.spl` | `compiler_interp` / `c-interp` | Per-entry `SpyInterpPlanSnapshotV1` preserving `ExecIR` on unselected functions + Spy finding sink | `SpyInterpPlanSnapshotV1`, `InterpEngineKindV1` (`ExecIr` \| `CheckedTreeWalk`) |
| `src/compiler/99.loader/{joinpoint_slots,hot_swap_pin}.spl` | `compiler_driver` / `c-loader` | Connect `BuildCheckManifestV1` variants to `JoinpointSlotTable` and fiber-carried `HotSwapRead` pins | `SMF-E-HOTSWAP-FULL` |
| `src/app/cli_debug/spy_broker_endpoint_v1.spl` | `app-dap` | Broker control/evidence handler at `<root>/<daemon>/<sid>/spy/` with `(request_id, request_sha256)` ledger | `SpyBrokerEndpointV1`, `SpyIdempotencyEntryV1` |
| `src/app/spy/{main,control_v1,evidence_view_v1,sklee_cmd_v1}.spl` | `app-test` | Preserve `profile`; add `capabilities`, `enable`, `status`, `disable`, `findings`, `sklee run\|status\|cancel\|replay` | SDN default, `--format=json`, `--format=tui` |

---

## 2. Core Data Contracts & Predicates (`.spl`, `primitive_api`-Clean)

### 2.1 Semantic Origin & Pre-Effect Checked Predicates (`src/lib/common/rt_base/`)

```simple
# src/lib/common/rt_base/semantic_origin_v1.spl
pub struct SemanticBuildIdV1:
    digest: text

pub struct ModuleInstanceIdV1:
    value: u64

pub struct MirSiteIdV1:
    module_instance: ModuleInstanceIdV1
    site_id: u32

pub enum MirCheckOpKindV1:
    PoolHandleRead
    PoolHandleWrite
    BufferLoad
    BufferStore
    MemCopyOverlap
    CheckedDivI64
    CheckedAddI64
    CheckedSubI64
    CheckedMulI64
    CheckedShiftI64
    MaskedGather
    MaskedScatter
    FfiBoundaryCall

pub struct SemanticOriginV1:
    build_id: SemanticBuildIdV1
    module_name: text
    canonical_fn: text
    source_file: text
    line: u32
    column: u32
    inline_parent_sites: [u32]
    op_kind: MirCheckOpKindV1
    discriminator: u32
    synthetic: bool

pub enum FoldedSiteDispositionV1:
    Emitted
    InlinedInto(target_site: u32)
    ProvenSafeFolded
    EliminatedDead
    AbsentUninstrumented
```

```simple
# src/lib/common/rt_base/checked_ops_v1.spl
pub const CHECKED_I64_MIN: i64 = -9223372036854775807 - 1
pub const CHECKED_I64_MAX: i64 = 9223372036854775807

pub enum CheckedOpErrorKindV1:
    None_
    StaleGeneration
    FreedObject
    UnknownObject
    OutOfBounds
    NegativeOffsetOrWidth
    DivideByZero
    SignedMinDivNegOne
    SignedOverflow
    SignedUnderflow
    ShiftOutOfRange

pub struct CheckedI64OutcomeV1:
    ok: bool
    value: i64
    error: CheckedOpErrorKindV1

pub fn check_extent_bounds_v1(offset: i64, width: i64, extent: i64) -> CheckedOpErrorKindV1:
    if offset < 0 or width < 0 or extent < 0:
        return CheckedOpErrorKindV1.NegativeOffsetOrWidth
    if offset > extent or width > extent - offset:
        return CheckedOpErrorKindV1.OutOfBounds
    CheckedOpErrorKindV1.None_

pub fn check_i64_div_v1(lhs: i64, rhs: i64) -> CheckedI64OutcomeV1:
    if rhs == 0:
        return CheckedI64OutcomeV1(ok: false, value: 0, error: CheckedOpErrorKindV1.DivideByZero)
    if lhs == CHECKED_I64_MIN and rhs == -1:
        return CheckedI64OutcomeV1(ok: false, value: 0, error: CheckedOpErrorKindV1.SignedMinDivNegOne)
    CheckedI64OutcomeV1(ok: true, value: lhs / rhs, error: CheckedOpErrorKindV1.None_)

pub fn check_i64_shl_v1(lhs: i64, shift: i64) -> CheckedI64OutcomeV1:
    if shift < 0 or shift >= 64:
        return CheckedI64OutcomeV1(ok: false, value: 0, error: CheckedOpErrorKindV1.ShiftOutOfRange)
    CheckedI64OutcomeV1(ok: true, value: lhs << shift, error: CheckedOpErrorKindV1.None_)
```

### 2.2 Spy Session, Counters, Findings & 3D Verdict (`src/lib/common/trace/spy_session_contract_v1.spl`)

```simple
pub enum SpySessionKindV1:
    CompletedCapture
    ConcreteTarget
    SymbolicAnalysis

pub struct SpyCountersV1:
    map_epoch: u64
    code_generation: u64
    activation_epoch: u64

pub enum SpyCoverageStatusV1:
    Complete
    PartialPreAttachUnknown
    PartialTraceRingLoss
    PartialShadowExhausted
    PartialMissingProducer
    BoundedIncomplete
    UnsupportedCapability
    Indeterminate

pub enum SpyFindingStatusV1:
    CleanZeroFindings
    ConfirmedDefect
    UncertainCandidate
    DivergentOutcomes

pub enum SpyExecutionStatusV1:
    Running
    Draining
    Completed
    TimedOut
    Interrupted
    BudgetExhausted
    NotRun

pub struct SpyFindingV1:
    run_id: text
    producer_id: text
    producer_version: text
    producer_incarnation: u64
    producer_seq: u64
    clock_ticks: u64?
    property_id: text
    category: text
    severity: text
    origin: SemanticOriginV1
    actual_site: MirSiteIdV1?
    runtime_epoch: u64?
    context_id: u64
    expected_generation: u64?
    observed_generation: u64?
    failing_offset: i64?
    failing_width: i64?
    failing_lane: u32?
    witness_id: text?
    payload_exposed: bool

pub struct SpyVerdictV1:
    finding_status: SpyFindingStatusV1
    execution_status: SpyExecutionStatusV1
    coverage_status: SpyCoverageStatusV1
    confirmed_findings: u64
    trace_lost_events: u64
    finding_lost_records: u64
    shadow_exhausted: bool
    pre_attach_unknown_history: bool
    suppressed_count: u64
```

### 2.3 Bounded Shadow & Consumer Lease (`src/lib/nogc_async_mut/`)

- **`TrackerConsumerLeaseV1`:** Maintained in `nogc_async_mut/mem_tracker/lease.spl` via an atomic active-lease counter (`AtomicI64`). `mem_enable()` only flips underlying tracking on `0 -> 1`; `mem_disable()` only turns it off on `1 -> 0`. Thus `spy disable` or `lsan_disable()` never blinds an independent manual consumer (`S01`, `S09`, `S30`).
- **`ObjectDirectoryV1`:** Keyed by `(addr_space: u8, allocator_id: u32, slot: u64, generation: u64)`. `alloc` inserts `(Live, extent, alloc_origin)`. `free` atomically transitions `Live -> Retired` once; a second `free` reads the first `free_origin` and emits a double-free finding (`S03`). Slot counter rollover retires the slot (`SlotRetired`) and rekeys rather than wrapping (`S25`).
- **`MsanTwoPlaneLeafV1` (4 KiB payload = `64 x u64` words per plane):**
  - `defined_plane: [u64; 64]` (512 bytes) and `uninit_plane: [u64; 64]` (512 bytes).
  - Invariant: `(defined_plane[w] & uninit_plane[w]) == 0`. Bits with `0` in both planes are `UnknownHistory` (`S14`, `S26`).
  - Overlapping `memmove` across leaf boundaries copies the source bits into a small stack-bounded scratch bit-vector before writing destination planes, preserving both directions accurately (`S26`).
- **`TsanFastTrackEngineV1`:**
  - Per-task vector clock table indexed by `logical_task_gen: u64` (survives worker migration, `S15`).
  - Per-byte-run cell: `(start_off, len, write_epoch: TaskEpochV1, read_epoch: TaskEpochV1, shared_readers: [TaskEpochV1])`, splitting cleanly at unaligned endpoints (`S16`) and upgrading `read_epoch` -> `shared_readers` on concurrent unordered reads (`S27`).
  - Synchronization edges: explicit `release(token_id)` stores a snapshot of the releasing task's vector clock; `acquire(token_id)` merges that exact token's clock (`S15`, `S27`). Relaxed atomics emit no clock merge.
- **`SanitizerFindingStoreV1`:**
  - Thread-local reentrancy flag (`in_hook: bool`) drops nested hook re-entry safely without calling the program allocator (`S30`).
  - Separate sticky `first_finding: SpyFindingV1?`, ring `findings` capped at `max_findings`, `dropped_reports: u64` (saturating), and `lost_shadow_intervals: u64` (saturating) (`S08`).

---

## 3. Normalized `strict_v1` SDN Schemas

### 3.1 Sanitizer Profile Extension (`simple.sanitizer/profile-v1`)

```sdn
schema: "simple.sanitizer/profile-v1"
schema_version: 1
sanitizer:
  mode: "launch"
  provider: "mir_interpreter"
  module: "tests.pool_reuse"
  function: "stale_read"
  families: ["address"]
  tagged_functions: false
  required_coverage: "selected_operations"
  invalid_access: "stop_before_effect"
  shadow_bytes_limit: 8388608
  max_findings: 64
  quarantine_bytes: 1048576
  suppressions: []
```
*(Note: The pilot single-key `family: "address"` syntax from Report 1 is normalized at decode time into `families: ["address"]`, enforcing `d.keys().len()` and rejecting mixed `trace:` keys, unknown fields, duplicate extensions, or overflowed budgets before loading any provider.)*

### 3.2 Atomic Run Index (`*.spy.idx.sdn`, `simple.spy/run-index-v1`)

```sdn
schema: "simple.spy/run-index-v1"
schema_version: 1
run_id: "run-20261211-0042"
session_kind: "concrete_target"
semantic_build_id: "sha256:9f8e..."
parent_analysis_id: null
witness_id: null
execution_mode: "mir_interpreter"
terminal_state: "completed"
counters:
  map_epoch: 3
  code_generation: 0
  activation_epoch: 2
verdict:
  finding_status: "confirmed_defect"
  execution_status: "completed"
  coverage_status: "complete"
  confirmed_findings: 1
  trace_lost_events: 0
  finding_lost_records: 0
  shadow_exhausted: false
  pre_attach_unknown_history: false
artifacts:
  - role: "trace_v1"
    path: "trace.v1.bin"
    bytes: 1920
    sha256: "..."
  - role: "evidence_stream"
    path: "evidence.spy.evd"
    bytes: 512
    sha256: "..."
```

---

## 4. Length-Framed Binary Evidence Stream (`*.spy.evd`)

All writes use `rt_mem_trace_append_array(fd, bytes)` on an `O_EXCL | O_NOFOLLOW` descriptor, strictly respecting the C runtime's **4,096-byte** per-record ceiling:

| Region | Offset | Size | Fields (Little-Endian) |
|---|---|---|---|
| **Stream Header** | `0..64` | `64 B` | `magic="SPYE"` (`4 B`), `version=1` (`u16`), `endian=1` (`u16`), `flags` (`u32`), `reserved=0` (`u32`), `run_id_hash` (`u64`), `build_id_hash` (`u64`), `reserved_zero` (`32 B`) |
| **Frame Envelope** | `0..32` | `32 B` | `frame_magic=0x5350` (`u16`), `record_kind` (`u16`: `1=ManifestRef`, `2=Receipt`, `3=Finding`, `4=IntervalBoundary`, `5=LossSummary`, `6=TerminalSummary`), `flags` (`u32`), `payload_len` (`u32`, `<= 4000`), `producer_incarnation` (`u64`), `producer_seq` (`u64`), `payload_xxh3_64` (`u32` low / `u64` split) -> total `<= 4,032 B` |
| **Payload** | `32..32+payload_len` | `0..4000 B` | Canonical length-prefixed UTF-8/LE typed fields (`origin_id` table lookup keeps finding payloads compact `~160–320 B`). |

**Prefix Recovery Rules (`SPY-08`):**
1. Decode `payload_len` and validate `payload_len <= 4000` and `offset + 32 + payload_len <= file_len` (overflow-safe subtraction `file_len - offset - 32 >= payload_len`) *before* allocating.
2. Verify `payload_xxh3_64` and deduplicate `(producer_incarnation, producer_seq)` while retaining distinct dynamic occurrences at the same site (`SPY-16`).
3. If EOF occurs mid-frame or before `record_kind == TerminalSummary`, stop cleanly at the last valid frame, return all decoded prefix findings, and set `coverage_status = IncompleteTail` (cannot pass a clean-run gate).

---

## 5. CLI & Broker Protocol (`src/app/spy/` <-> `<session_dir>/spy/`)

| Command | Mode / Flags | Behavior |
|---|---|---|
| `simple spy profile <trace> [--mem <snap> [--run <id>]]` | Existing V1/V2 reader | Unchanged legacy contract and exit codes (`0`, `1`, `2`). |
| `simple spy capabilities [--session <sid>] [--format=sdn\|json]` | Live target or host | Returns admitted targets/providers, qualified check kinds, `InstrumentationAbsent` where unprepared. |
| `simple spy enable --session <sid> --profile <file.sdn> [--request-id <id>]` | Launch or live attach | Parses `strict_v1` profile with zero provider loads; sends `SpyControlRequestV1` to `<sid>/spy/control.sdn`; returns `SpyActivationReceiptV1` idempotently. |
| `simple spy status --session <sid> [--format=sdn\|json\|tui]` | Live or capture | Shows 3 counters (`map_epoch`, `code_gen`, `activation_epoch`), admitted scope, 8-slot pin count, unknown-history gaps, and 3D verdict. |
| `simple spy findings --session <sid> [--cursor <n> --limit <k>]` | Live or capture | Cursor-paginated findings joined with `SemanticOriginV1` + sticky loss/eviction indicators. |
| `simple spy disable --session <sid>` | Live | Idempotent quiescent stop/drain; retains buffers on `TimedOut`; releases consumer lease only on drain. |
| `simple spy sklee <run\|status\|cancel\|replay> ...` | Analysis or replay | Lazily loads Track 2 worker (`SymbolicAnalysis`, `runtime_epoch: null`); `replay` launches linked `ConcreteTarget`. |

---

## 6. Statistical Performance Gate (`SPY-12`, `S20`)

For prepared-idle qualification (`<= 2.0%` median throughput regression and `<= 5.0%` `.text` growth):
1. Run `N >= 30` alternating `(A=baseline_erased, B=prepared_idle)` pairs on a pinned CPU core/governor after warmup.
2. Compute paired percentage change $\delta_i = 100 \times (T_{B,i} - T_{A,i}) / T_{A,i}$ for $i = 1 \dots N$.
3. Resample $\{\delta_i\}$ with replacement (`10,000` bootstrap replicates) to obtain the 95% CI $[L_{95}, U_{95}]$ of the median:
   - **PASS:** $U_{95} \le 2.0\%$ AND $\Delta \text{text\_bytes} \le 5.0\%$.
   - **FAIL:** $L_{95} > 2.0\%$ OR $\Delta \text{text\_bytes} > 5.0\%$.
   - **INCONCLUSIVE:** $L_{95} \le 2.0\% < U_{95}$ (requires higher sample count / variance reduction; never promoted as PASS).


---

## 7. Track 2 (Dynloadable SKLEE) & Track 3 (Highly-Dynloadable Codegen) Detail Design

| File | Carbon Pack / Unit | Responsibility | Key Contracts |
|---|---|---|---|
| `src/lib/common/trace/sklee_profile_strict_v1.spl` | `simple_common` / `std-diagnostics` | Strict `simple.spy/sklee-v1` parser (canonical base-10 domains, disjoint `replay_required`/`replay_optional`, `@sklee` precedence) | `SkleeStrictProfileV1`, `sklee_profile_parse_strict_v1`, `sklee_resolve_profile_selection_v1` |
| `src/lib/common/trace/sklee_engine_v1.spl` | `simple_common` / `std-diagnostics` | Dynload analysis ABI (`simple_spy_analysis_plugin_v1`), hash-consed `SkleeExprArenaV1`, `QF_BV` SMT2 emitter, `bucket_boundary`, pools/bytes/SIMD models, `SKLW` codec & replay classifier | `SpyAnalysisPluginDescriptorV1`, `sklee_analyze_bucket_boundary_v1`, `sklee_witness_encode_v1`, `sklee_replay_witness_v1` |
| `src/lib/nogc_sync_mut/trace/spy_sklee_dynloader_v1.spl` | `simple_nogc_sync_mut` / `std-diagnostics` | Lazy on-demand SKLEE DSO lease (`DynLib.load_checked` + double SHA-256), atomic `SKLW` writer, `z3` probe with `MissingSolver` fallback | `SpySkleeDynRegistryV1`, `spy_sklee_load_provider_on_demand_v1`, `sklee_write_witness_atomic_v1`, `sklee_probe_solver_z3_v1` |
| `src/lib/common/rt_base/codegen_contracts_v1.spl` | `simple_common` / `std-rt-base` | Host-default static vs dynload residency, epoch-invariant cache key, parallel move cycle breaker, SysV ABI classifier, 2-stage PC map, SIMD/GPU oracles | `CodegenLoadResidencyV1`, `resolve_parallel_edge_moves_v1`, `classify_x86_64_sysv_args_v1`, `resolve_native_pc_v1`, `execute_masked_u32_simd_oracle_v1`, `execute_gpu_odd_inc_u32_kernel_v1` |
| `src/compiler/00.common/backend_plugin/dynload_policy_v1.spl` | `compiler_front` / `c-common` | Bridges `BackendPluginRequestV1` / `BackendPluginDescriptorV1` to `CodegenLoadResidencyV1` fail-closed policy | `admit_highly_dynloadable_request_v1`, `DynloadAdmissionVerdictV1` |
| `src/compiler/70.backend/backend_plugin/highly_dynloadable_v1.spl` | `compiler_codegen` / `c-backend` | Enforces ELF/Mach-O/COFF magic checks and rejects `compile_native_stub` empty objects before artifact publication | `validate_native_object_bytes_v1`, `admit_or_reject_codegen_provider_v1` |
| `src/compiler/70.backend/backend/native/checked_native_pilot_v1.spl` | `compiler_codegen` / `c-backend` | Post-regalloc `MachFunction` verifier + x86-64 two-stage `[start, end)` PC origin map generator over real `encode_module` | `verify_mach_function_post_regalloc_v1`, `encode_x86_64_with_origin_map_v1` |

### 7.1 Fast-or-Equal Throughput & Zero-Leak Resource Contracts (Codegen + SKLEE)

- **Zero Hot-Path Overhead (`NFR-CGN-002`):** Unprepared host-default `native` compilation (`compile_native_x86_64`, `isel_module`, `regalloc_module`, `encode_module`, `emit_elf_x86_64`) performs zero extra IR/Mach passes and zero per-instruction checks; residency classification runs `O(1)` at session open only, and all new verifier/map builders use `O(N)` in-place `.push(...)`.
- **Deterministic Teardown & Zero Memory Leaks (`NFR-CGN-003`):** Both `DynamicBackendPluginLease` / `DynloadAdmissionVerdictV1` and `SpySkleeDynLeaseV1` release `DynLib`, zero `entry_symbol_address`, remove private staging directories, and retire `GpuStagedLeaseV1` pins on every error, cancellation, and normal `close()` path, verified via `1,000`-cycle leak-soak suites and live `/proc/self/status` `VmRSS` plateau checks.

---

## 8. Production Checked Interpreter & Remaining Module Wiring (Added 2026-12-15)

- **`SpyInterpPlanSnapshotV1` (`class`, `95.interp/spy_checked_dispatch_v1.spl`):** Mutable reference semantics preserve `first_finding`, `findings`, `dropped_reports`, `exercised_sites`, `checked_fn_runs`, `execir_fn_runs`, and `@no_sanitize` suppression tracking across `MirInterpreter` dispatch.
- **`MirInterpreter` Pre-Effect Hooks (`95.interp/mir_interpreter.spl`):** Enforces pre-effect `check_i64_{add,sub,mul,div,shl}_v1` + `Shr` range checks (`Undefined`), uninitialized local `Copy`/`Move` (`Memory`), non-suppressible required array/GEP bounds checks (`Address`), masked SIMD gather, and cooperative `__spy_pool_{acquire,release,read}_v1` intrinsics without altering `ExecIrFastPath` on unselected functions.
- **`SpyHirInterpSessionV1` (`70.backend/backend/spy_hir_interp_hook_v1.spl`):** Provides symmetric pre-effect integer, bounds, and pool checking inside `InterpreterBackendImpl` (`hir_interpreter`).
- **`simple spy run` (`app/spy/session_cli_v1.spl` + `app/compile/spy_mir_interp_runner_v1.spl`):** Parses source, validates `@sanitize`/`@no_sanitize` (`sanitize_attrs_v1`), executes the selected interpreter engine, writes `*.spy.evd` + `*.spy.idx.sdn`, and powers concrete `sklee replay --file` and `demo-joint`.
- **Previously Spec-Only Owners Wired:** `spy_broker_endpoint_v1` in `debug_broker_adapter_v1.spl`, `checked_native_pilot_v1` in `native/mod.spl`, `spy_variant_switch_v1` in `99.loader/hot_swap_pin.spl`, `lsan_reachability_v1` in `sanitizer/lsan/mod.spl` + all 3 facades, and `sanitize_attrs_v1` in `spy_mir_interp_runner_v1.spl` + `decorator_check.spl`.
- **TSan Native Array Isolation (`tsan_fasttrack_v1.spl`):** `_clone_clock_entries_v1` and `_clone_epoch_pairs_v1` ensure release token snapshots and split byte-run cells never alias live arrays in Cranelift/LLVM native builds.
