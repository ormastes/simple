# Feature Requirements — Spy Sessions & LLVM-Independent Sanitizers (Carbon)

**Date:** 2026-12-11 (KST)
**Status:** Finalized Requirement Baseline (Mapped 1:1 from Reports 0 & 1 Acceptance Criteria)
**Audited & Synchronized Base:** `origin/release/1.0.0` at `b3e6a1b885d43faa73739e3d22269f8e115f39ee`
**Source Specifications:** [Report 0 (Spy Contract)](../../03_plan/release/1.0.0/simple_00_spy_contract.md) · [Report 1 (Sanitizers)](../../03_plan/release/1.0.0/simple_01_spy_sanitizers.md)

---

## 1. Track 0 — Shared Spy Session, Protocol & Evidence Requirements (`REQ-SPY-001`–`REQ-SPY-017`)

| Req ID | Scenario Label | Requirement Summary & Acceptance Criterion |
|---|---|---|
| `REQ-SPY-001` | `SPY-01` | **V1 Compatibility:** Decode archived 96-byte `TraceEventV1` streams and profiles with and without `--mem` snapshots (including loss, malformed, and truncated records) preserving identical baseline fields, loss semantics, and wire bytes alongside additive companion evidence outputs. |
| `REQ-SPY-002` | `SPY-02` | **Erased Build Zero-Overhead:** Compiling a deterministic fixture twice under erased mode produces matching normalized output (and byte identity on deterministic routes) with zero probes, zero checker/solver/LLVM dependencies, and returns `InstrumentationAbsent` if access tracing is requested. |
| `REQ-SPY-003` | `SPY-03` | **Physical & Inlined Identity:** Distinguish multiple loaded modules sharing a local site ID and multiple inlined copies of the same source line; refuse stale manifests on module reload while retaining full source provenance in reports. |
| `REQ-SPY-004` | `SPY-04` | **Launch & Partial Attach:** Support both launch-time full-scope checking and mid-run attachment with suspended frames; receipt states both old and active frame generations, observed operation subsets, and explicit unknown pre-attach history. |
| `REQ-SPY-005` | `SPY-05` | **Transactional Config CAS:** Serialize configuration transitions with `expected_map_epoch`; exactly one concurrent writer wins, retrying a lost response returns the same committed receipt, and a failed `prepare` leaves the prior active plan intact. |
| `REQ-SPY-006` | `SPY-06` | **8-Slot Lifetime & Pinning:** Pin suspended frames across the 8-generation `HotSwapSlot` capacity; surface explicit backpressure (`SMF-E-HOTSWAP-FULL`) under capacity exhaustion while keeping old code and symbol maps readable until all pins release. |
| `REQ-SPY-007` | `SPY-07` | **Bounded Maps & Sticky Findings:** Enforce the 4,096-site V1 map limit (`ResourceExhausted`, zero silent truncation), saturate trace rings cleanly, preserve the sticky first confirmed checker finding outside the trace buffer, and invalidate clean-run completeness claims on loss. |
| `REQ-SPY-008` | `SPY-08` | **Idempotent Stop & Crash Recovery:** Handle double `request_stop` without double-free, retain `Draining` session/buffers on `TimedOut` drain until finalization, and report `IncompleteTail` without a clean verdict when opening a mid-record truncated evidence file. |
| `REQ-SPY-009` | `SPY-09` | **Scope Honesty (Host / FFI / GPU):** Report distinct capability outcomes for cooperative allocator calls, unobserved FFI accesses, and GPU launches without a device provider; never let host traces satisfy FFI or device access claims. |
| `REQ-SPY-010` | `SPY-10` | **Pre-Activation History Disclosure:** When history-dependent checkers (race or uninitialized memory) activate mid-run, visibly disclose unknown pre-activation history even when zero defects are observed post-attach. |
| `REQ-SPY-011` | `SPY-11` | **Code Generation Provenance:** Preserve legacy native trace paths; observe or prove elimination with provenance for every claimed site across direct calls, inlining, and recursion; map late events from retired modules back to their original build. |
| `REQ-SPY-012` | `SPY-12` | **LLVM-Free Deployment & Cost Disclosure:** Run on an LLVM/Clang/`compiler-rt`-free host; publish dependency manifest, loader trace, raw timing samples, code size, p50/p95, target features, peak RSS, and loss counts across erased, prepared-idle, and active modes. |
| `REQ-SPY-013` | `SPY-13` | **Shared Profile & Tag Intake:** Accept identical typed selection and evidence contracts through CLI (`simple spy ...`) and structured APIs for both sanitizer and SKLEE sessions using profile-only or tag discovery, without fabricating runtime epochs for analysis-only sessions. |
| `REQ-SPY-014` | `SPY-14` | **Strict Schema Evolution:** Validate schema versions, extension majors, field types, and duplicate extensions before resolving or loading any provider; reject mixed/invalid configs with source span, field name, and expected type. |
| `REQ-SPY-015` | `SPY-15` | **Commit Retry & Indeterminate Recovery:** Recover committed `(epoch, scope)` once after client restart via `(request_id, request_digest)`, refuse reusing a `request_id` with a modified profile, and mark unrecoverable dead targets indeterminate. |
| `REQ-SPY-016` | `SPY-16` | **Evidence Provenance & Clock Discipline:** Join witness replays across processes by `semantic_origin` and `witness_id`; never infer causal happens-before from reordered producer-local timestamps; reject mismatched build symbol maps. |
| `REQ-SPY-017` | `SPY-17` | **Three-Dimensional Verdict Consistency:** Render identical `finding`, `execution`, and `coverage` statuses across CLI, TUI, structured API, and CI for all six canonical verdict combinations, ensuring trace loss or terminal states never hide a confirmed defect. |

---

## 2. Track 1 — LLVM-Independent Sanitizer Requirements (`REQ-SAN-001`–`REQ-SAN-030`)

| Req ID | Scenario Label | Requirement Summary & Acceptance Criterion |
|---|---|---|
| `REQ-SAN-001` | `S01` | **Unified Facade & Lease Ownership:** Reconcile `san_enable_all`/`san_disable_all` with LSan and populate re-exports across all four stdlib tiers while preserving manual APIs and refcounted `mem_tracker` consumer leases across disable orderings. |
| `REQ-SAN-002` | `S02` | **Pool Generation Mismatch Before Read:** Detect stale-handle pool access after slot recycle before executing the physical read; succeed on the new-generation handle at the same slot address; attach source site, object, and expected/observed generations. |
| `REQ-SAN-003` | `S03` | **Exact Extent & Zero-Length Oracles:** Check adjacent allocations, last-byte, one-past, huge width/offset, negative legacy inputs, zero-length contracts, allocation failure, and double-free against an exact-integer oracle without check arithmetic overflow. |
| `REQ-SAN-004` | `S04` | **Arena, Realloc & Unknown History:** Track arena resets, failed-vs-successful `realloc` extent updates, unknown-object frees on full-history runs, and unknown pre-attach objects on late-attach runs. |
| `REQ-SAN-005` | `S05` | **Exact Fixed-Width Arithmetic:** Detect `I64_MIN / -1`, divide-by-zero, negative/over-wide shifts, and signed overflow/underflow before unsafe host execution while matching Simple semantics (`a << shift`, defined wrap/saturation) on valid paths. |
| `REQ-SAN-006` | `S06` | **Multi-Epoch Re-Enable Isolation:** Support enable/disable/re-enable cycles in long-lived processes with live pools, issuing distinct activation epochs and never misattributing old events to new epochs. |
| `REQ-SAN-007` | `S07` | **Masked SIMD Gather/Scatter:** Skip address calculation, reads, and reports for inactive mask lanes while diagnosing active invalid lanes (including short tails) with exact source site and byte range. |
| `REQ-SAN-008` | `S08` | **Separate Report vs Shadow Exhaustion:** Disclose lost report records independently from lost shadow-state intervals; invalidate completeness on shadow loss while preserving confirmed prior findings. |
| `REQ-SAN-009` | `S09` | **Manual & Automatic Coexistence:** Maintain one authoritative allocation lifetime and deduplicated reporting when manual cooperative sanitizer APIs and automatic Spy checks run concurrently, surviving reset of one consumer. |
| `REQ-SAN-010` | `S10` | **Interpreter vs Prepared Native Parity:** Match observable behavior and normalized `(kind, semantic_origin)` between checked interpreter and optimized/inlined/cloned prepared native builds while recording actual executed backends. |
| `REQ-SAN-011` | `S11` | **Concurrent Live-Frame Variant Switch:** Route new calls to the acknowledged checked native variant while active frames on the prior variant finish/unwind safely; preserve prior mode on failed variant build. |
| `REQ-SAN-012` | `S12` | **FFI Summaries & Plain AOT Disclosure:** Mark only returned byte counts as initialized on annotated foreign short-reads, mark opaque FFI gaps explicitly, and distinguish prepared AOT from plain AOT boundary-only hook coverage. |
| `REQ-SAN-013` | `S13` | **Unused-Result Side-Effect Preservation:** Preserve required failing check diagnostics and locations even when an optimizer eliminates an unused operation result, while keeping valid controls identical. |
| `REQ-SAN-014` | `S14` | **Two-Plane MSan Propagation & Masking:** Track partial 4-byte initialization, copies, and undefined branch consumption with origin provenance; permit masked-off undefined bits and language padding without false positives. |
| `REQ-SAN-015` | `S15` | **FastTrack Task Races & Migration:** Detect unordered overlapping task accesses with both source sites; pass mutex/join/channel/release-acquire controls; treat relaxed atomic flags as non-ordering for plain stores; preserve task identity across OS worker migration. |
| `REQ-SAN-016` | `S16` | **Memory Model Precision & Late Attach:** Handle read-read, disjoint/partial byte overlap, and mixed atomic/plain rules; surface partial-history uncertainty on late attach or missing sync producers. |
| `REQ-SAN-017` | `S17` | **Checkpoint Deltas vs Qualified Reachability:** Label live cache checkpoint deltas accurately and distinguish precisely reachable, conservatively reachable (`interior_ptr`), and unreachable graphs on qualified root scans. |
| `REQ-SAN-018` | `S18` | **Multi-Stream GPU Fences & Convergence:** Correlate findings to individual streams/launches/fences, catch premature host buffer recycle, enforce active-lane/barrier convergence safety, and report missing device adapters as unsupported/partial. |
| `REQ-SAN-019` | `S19` | **No-LLVM Interpreter Pilot:** Execute `SIMPLE_STRICT_INTERP=1` pool checks and valid controls in an environment lacking LLVM, Clang, and `compiler-rt`, archiving the verified dependency closure. |
| `REQ-SAN-020` | `S20` | **Workload Cost & Dry-Run Baseline Matrix:** Measure release (no-Spy), Spy-capable/off, single-family, and combined modes across build time, runtime p50/p95, text bytes, peak RSS, shadow bytes, and findings against approved ceilings. |
| `REQ-SAN-021` | `S21` | **1,000-Session Churn & Module Reload:** Open/close 1,000 serial sessions, cancel active workers, recover from errors, reload modules, and verify steady-state shadow/lease bounds and clean legacy trace readability. |
| `REQ-SAN-022` | `S22` | **Tag vs External Profile Parity:** Resolve identical scope from `@sanitize(...)` and external SDN profiles while keeping erased arithmetic semantics and zero added erased-path dependencies. |
| `REQ-SAN-023` | `S23` | **Tag Validation & Suppression Bounds:** Diagnose unknown families, invalid placements, and conflicting equal-priority directives; record reviewed `@no_sanitize` / profile suppressions visibly while keeping mandatory bounds checks active. |
| `REQ-SAN-024` | `S24` | **Unified SSpec/SHS Launch & Attach:** Run launch and attach through identical SSpec/SHS profiles with truthful history disclosure and `InstrumentationAbsent` / partial results when requested families are absent from prepared artifacts. |
| `REQ-SAN-025` | `S25` | **Generation Rollover & Reader Pin Quiescence:** Retire/rekey pool slots on generation-counter rollover, keep valid pinned readers safe across retirement, and reclaim metadata only after quiescence. |
| `REQ-SAN-026` | `S26` | **Overlapping `memmove` & Negative FFI Guard:** Copy 6-byte overlapping buffers in both directions across 4 KiB MSan leaf boundaries matching snapshot oracles; never convert negative FFI error returns into unsigned initialized byte counts. |
| `REQ-SAN-027` | `S27` | **Three-Task Reader Vectors & Channel Tokens:** Validate FastTrack reader-epoch -> reader-vector upgrades across 3 concurrent tasks against an explicit vector-clock oracle, ensuring wrong-task joins or wrong message tokens never supply spurious happens-before edges. |
| `REQ-SAN-028` | `S28` | **Per-Function `ExecIR` Isolation:** Report executing engine per function (`ExecIR` vs checked tree-walk) and ensure live scope changes or checked manifest claims never bypass checks via `ExecIR`. |
| `REQ-SAN-029` | `S29` | **Reachability Downgrade on Incomplete Roots:** Suppress definitive unreachable verdicts whenever the mark queue fills, a thread omits roots, or a foreign/device owner holds a buffer, while matching rooted/cyclic-unrooted oracles on complete runs. |
| `REQ-SAN-030` | `S30` | **Reentrancy, Drain Timeout & Lease Survival:** Prevent recursive allocation/deadlock inside allocation hooks, pin timed-out callback state as incomplete until final quiescence, and preserve peer consumer accounting when one lease releases. |

---

## 3. Joint Cross-Track Release Requirements (`REQ-JNT-001`–`REQ-JNT-002`)

| Req ID | Fixture | Requirement Summary & Acceptance Criterion |
|---|---|---|
| `REQ-JNT-001` | **Single-Slot Pool Reuse** | Fixed 1-slot pool (`old gen=1, payload=17` -> release -> `new gen=2, payload=41`). Boolean symbolic input (`use_old: bool`). Valid control (`false`) returns `41` with `0` findings and `1` physical read; failing case (`true`) catches `expected_gen=1, observed_gen=2` **before** exposing `41` across Track 1 (checked interp), Track 2 (SKLEE witness + replay), Track 3 (x86-64 native), and Track 0 (joined root index). |
| `REQ-JNT-002` | **Masked 4-Lane Vector Gather** | Four-element buffer, indices `[0, 1, 2, 4]`, all `16` 4-bit masks (`bit 0` = lane 0). Exactly `8` masks activate lane 3 (out-of-bounds) and emit a lane-3 finding; the other `8` masks load only valid active lanes and preserve passthrough values in inactive lanes across scalar reference, SIMD native, and qualified device kernels. |


---

## 4. Track 2 — Dynloadable SKLEE Bounded Symbolic Requirements (`REQ-SKL-001`–`REQ-SKL-008`)

| Req ID | Scenario Labels | Requirement Summary & Acceptance Criterion |
|---|---|---|
| `REQ-SKL-001` | `SK-01`, `SK-17`, `SK-18`, `SK-20` | **Lazy Dynloadable Provider & `simple.spy/sklee-v1` Intake:** Ordinary builds and non-SKLEE Spy commands load `0` symbolic engines or solvers; `simple spy sklee ...` admits `simple_spy_analysis_plugin_v1` on demand, validates canonical base-10 inclusive domains and disjoint replay arrays in `sklee_profile_parse_strict_v1`, honors `@sklee` tag precedence, and discloses missing solvers (`MissingSolver`) without breaking saved-witness replay. |
| `REQ-SKL-002` | `SK-02`, `SK-03`, `SK-22` | **Scalar & `bucket_boundary` Equivalence:** Match concrete 256-value `u8` branch/witness sets and 8/16/32/64-bit signed/unsigned/checked/wrapping/shift/div-by-zero semantics against concrete evaluation; reproduce `bucket_boundary` unique witness `0x09 -> 11` (`post.ret_le_10`) and zero-finding completion for `<= 11`. |
| `REQ-SKL-003` | `SK-04`, `SK-05`, `SK-14`, `SK-19`, `SK-21` | **Contracts, Budgets & Honest Partial Outcomes:** Separate `EmptyDomain` from solver `Unknown`/timeout/cancel, distinguish entry `in:` from callee preconditions, block `CompleteWithinDomain` when `admit`/`trusted` hides obligations, enforce independent loop/recursion/memory/live-state budgets, and preserve confirmed findings alongside timed-out branches. |
| `REQ-SKL-004` | `SK-06`, `SK-07`, `SK-08`, `SK-16` | **Pool Generations, Byte Memory, COW Forks & Masked SIMD:** Catch symbolic stale-handle reuse invariant to allocator address relocation, check unaligned 2-byte crossings/partial-init/non-aliasing distinct objects, isolate COW branch memory, follow active gather lanes (`SK-16`), and report unmodeled GPU launches as unsupported. |
| `REQ-SKL-005` | `SK-09`, `SK-11`, `SK-23` | **Hash-Consed Arena, Incremental Solver & Environment Discipline:** Guard hash collisions structurally (`force_hash_collision` never merges distinct formulas), support constraint-spine `push`/`pop`, revalidate cached SAT models against predicates, ignore stale canceled worker replies, model deterministic FFI summaries, and mark unknown FFI `UnsupportedPath`. |
| `REQ-SKL-006` | `SK-10`, `SK-12`, `SK-13`, `SK-15`, `SK-24` | **Atomic Witness Persistence & Replay Classification:** Write checksummed `SKLW` witnesses via atomic temp+rename (zero partial files on crash), reject mismatched `build_id`/`mir_digest`/`profile_digest`, correlate Spy trace loss without losing solver verdicts, classify `InterpreterReproduced`, `NativeReproduced`, `ReplayMismatch`, and `BackendUnavailable` cleanly, and preserve optional KLEE differential isolation. |

---

## 5. Track 3 — Host-Default Static + Highly-Dynloadable Codegen Requirements (`REQ-CGN-001`–`REQ-CGN-008`)

| Req ID | Scenario Labels | Requirement Summary & Acceptance Criterion |
|---|---|---|
| `REQ-CGN-001` | `CG01`, `CG02`, `CG09`, `CG15` | **Host-Default Static Binary Gen & Highly-Dynloadable Providers:** Keep only the host architecture's default `native` scalar binary generator static-resident; require fail-closed `DynamicBackendPluginLease` + V2 attestation (`simple_backend_plugin_v1`) for cross-ISA, GPU, source emitters, and heavy IR backends, rejecting `compile_native_stub` empty ELFs without corrupting prior good artifacts. |
| `REQ-CGN-002` | `CG03`, `CG04`, `CG17`, `CG18` | **6-Step Lowering, Parallel Edge Cycles & SysV ABI Verifier:** Break critical-edge 2-register swaps and 3-register cycles across `0..8` loop iterations; enforce 8-arg + hidden `sret` x86-64 SysV ABI and 16B stack alignment; verify post-regalloc `MachFunction` for zero lingering vregs, zero `CMP..Jcc` flag clobbers, XMM/YMM aliasing, and caller-saved spills across `CALL`. |
| `REQ-CGN-003` | `CG05`, `CG06`, `CG24` | **Deterministic Object Relocation & Epoch-Invariant Cache Keys:** Validate ELF64 header/`.text` bytes and relocations; key build artifacts on MIR/deps/ISA/ABI/features/driver/check-profile while remaining invariant to `session_activation_epoch` and enabling clean default rollback with live old maps. |
| `REQ-CGN-004` | `CG07`, `CG08`, `CG14`, `CG19`, `CG20` | **Two-Stage PC Provenance Maps & Prepared Switch:** Resolve `[image_base + rel_start, image_base + rel_end)` across ASLR bases and 2 inlined call sites without binding `rel_end` to adjacent instructions; refuse retired generations; preserve unprepared trace-off byte identity (`CG08`); never arm checks from tags alone (`CG20`). |
| `REQ-CGN-005` | `CG10`, `CG11`, `CG21` | **CPU SIMD Masked `u32` Legalization (AVX2/NEON/SVE/RVV):** Execute lengths `0, 1, V-1, V, V+1, 2V+3` without faulting on protected pages adjacent to short tails, restore RISC-V V `vl`/`vtype` across helper clobbers, preserve prefix visible stores, and report the earliest logical failing active lane. |
| `REQ-CGN-006` | `CG12`, `CG13`, `CG16`, `CG22`, `CG23` | **Odd+1 Masked `u32` GPU Kernel, Residency & Cancel Leases:** Compute `(src[i]+1) mod 2^32` for odd `src[i]` (`[0,1,4294967295,4,5]` + `99` -> `[99,2,0,99,6]`) and `131,073`-element `513`-group dispatch; track cold vs warm resident zero-byte transfers; reject barrier divergence/length mismatch pre-enqueue; pin cancellation leases to `(object_id, generation)` across host slot reuse; enforce CG16 paired CI budgets. |
