# Simple — Native, interpreter, JIT and loader performance optimization
**Consolidated research, architecture, design, implementation and acceptance plan**  
Date: 2026-12-05 (KST) | Target: ormastes/simple, release/1.0.0 | Status: engineering proposal

> **2026-12-07 Revision:** Superseded for next-step delivery and four-axis qualification by [simple_performance_and_resource_qualification_plan_2026-12-07.md](simple_performance_and_resource_qualification_plan_2026-12-07.md), [simple_performance_and_resource_qualification_carbon_review_replan_2026-12-07.md](simple_performance_and_resource_qualification_carbon_review_replan_2026-12-07.md), [simple_performance_and_resource_qualification_carbon_architecture_v1.md](../../../05_design/compiler/perf/simple_performance_and_resource_qualification_carbon_architecture_v1.md), and [simple_performance_and_resource_qualification_carbon.md](../../agent_tasks/simple_performance_and_resource_qualification_carbon.md). Historical §§1–17 below are preserved intact.

## 1. Objective and evidence boundary

Reach C/Rust-class scalar and dense-collection performance, outperform Go on equivalent native workloads, match or beat Bun on script execution, and compete with warmed Java HotSpot on sustained workloads. Reduce executable deployment size, startup latency, and private resident memory independently. Preserve Simple's checked semantics, GC/nogc profiles, value semantics, container/pointer profile selection, instrumentation and cross-platform operation.

The numbers below are repository-reported results, not new runs. Distinguish historical RC71/72, seed Rust compiler/runtime, retained P1, P3B, Capsule, and admitted current Phase 3/4. Never transfer a speed claim across those producer identities without rerunning. No source modifications or release qualification were performed for the initial baseline sections (§§1–13); Carbon weak-point audit updates and measured Wave 2026-12-05 findings are recorded explicitly in §14+.

## 2. Baselines

### 2.1 December 5 Windows script optimization (PR #14231)

Bun 1.1.29; five measured fresh processes, one warmup for the official suite. Times in ms.

| Workload | Interpreter | Cranelift JIT | Bun |
|---|---:|---:|---:|
| Noop | 18.01 | 27.83 | 57.40 |
| Hello | 18.04 | 28.15 | 59.08 |
| Integer loop | 41.07 | 36.55 | 82.15 |
| Fib28 | 53.11 | 26.05 | 58.89 |
| Array sum | 23.77 | 26.70 | 58.98 |
| Dict/struct | 28.59 | 29.41 | 56.48 |
| String build | 37.45 | 26.11 | 54.08 |
| Hot calls | 16.49 | 25.42 | 59.01 |

Scaled stress cases, three samples after one warmup:

| Workload | JIT ms | Bun ms | Simple/Bun time |
|---|---:|---:|---:|
| Integer 100M | 526.3 | 1295.3 | 0.41 |
| Fib38 | 195.6 | 252.0 | 0.78 |
| Array 5M | 91.7 | 83.6 | 1.10 |
| Dict 500K | 116.9 | 91.1 | 1.28 |
| String 1M | 45.0 | 72.1 | 0.62 |
| Typed closures 10M | 40.6 | 102.4 | 0.40 |

Interpreter peak RSS 17.5–25.0 MiB; JIT 20.9–25.6 MiB; Bun 96.1–110.1 MiB. Small-process advantage includes startup. Larger workloads need persistent in-process timing and current Bun version reruns. RC72 Windows December 1 JIT requests fell back and recursion failed; preserve this as historical failure evidence, not a JIT benchmark.

### 2.2 December 3 native mixed kernel

Prime sieve, 20M recurrence iterations and array processing; fresh process, common checksum.

| Runtime | ARM64 Linux ms | Windows x86-64 ms |
|---|---:|---:|
| Clang O3 | 63.48 | 32.08 |
| Rust O3 (ARM thin LTO) | 58.42 | 37.97 |
| Go default | 57.74 | 63.59 |
| Simple LLVM O3 (P3B / RC71) | 117.78 | 91.06 |
| Simple LLVM Capsule | 134.10 | unavailable |
| Simple Cranelift O2 Capsule | 154.01 | unavailable |
| Java 21 cold | 132.01 | 267.74 |
| Java 21 C2 warm kernel | 28.99 | 22.61 |
| C warm kernel | 34.43 | 23.07 |

The last two rows have a different timing boundary. Simple's corresponding warm kernel has not been established. Windows host contention and ARM frequency ramp matter. Java warm JIT performance is competitive with C on this fixture.

### 2.3 SMF loader

ARM64 December 3, 250 interleaved rounds: original seed SMF 71.69 ms median; huge pages disabled 17.26 ms; Java 21 88.57 ms; Java 8 138.90 ms. Paired median speedups with huge pages off: 4.53x and 7.25x respectively. The measured seed loader and pure-Simple mmap loader are separate implementation paths. Require current admitted loader measurements, including startup, first call, relocation, hot calls and reload.

### 2.4 December 5 diagnostics

| Workload | Simple ms | C ms | Rust ms | Simple/C |
|---|---:|---:|---:|---:|
| Recurrence 10M | 1.9476 | 1.9546 | — | 1.00 |
| Fibonacci 32 | 9.0599 | 9.0152 | 8.9471 | 1.005 |
| Array reduction 2,097,152 | 27.4967 | 1.5371 | 1.4609 | 17.89 |
| Heapsort 100K random | 98.466 | 11.608 | 11.275 | 8.48 |
| BFS 100K degree 8 | 36.5939 | 4.1119 | 4.5482 | 8.90 |
| UTF-8 1M fragments | 135.4406 | 10.1993 | 12.3321 | 13.28 |
| Byte build 1M fragments | 137.0143 | 16.7530 | 18.7230 | 8.18 |
| FP64 dot 524K | 19.1302 | 0.7411 | 0.5767 | 25.81 |
| Adler-32 8MiB prepared | 87.5572 | 30.6944 | 30.7888 | 2.85 |
| Binary search 1M keys/10K queries | 5.2273 | 2.2645 | 2.2768 | 2.31 |

Retained P1 LLVM objects linked into diagnostic drivers. A01 optimized Linux recurrence is near parity, whereas historical Windows RC71 emitted a stack-based loop ~18x C. A15 Fibonacci compiler transformations may change call structure; verify generated assembly before extrapolating raw recursion overhead.

Packed FP64 companion: 19.5134 -> 12.3598 ms, C 0.8544, Rust 0.6942, same comparison. Storage helps by 36.7%, but runtime calls and loop checks remain. All three emitted scalar FP instructions. BFS capacity companion degree 1: 11.6778 -> 7.9951 ms, C 0.5691. UTF-8 separately timed corpus construction 124.7212 ms of a 135.4406 ms task (independent samples, not additive attribution). Packed byte task 112.876 ms. These are evidence for controlled follow-up, not universal speed forecasts.

## 3. Per-algorithm diagnosis and implementation actions

November 30 ARM64 suite P50 milliseconds. Ratios use Simple/C and Simple/Rust. Source differences are verified from fixtures; specific causal cost shares require profiles.

| Workload | Simple / C / Rust ms | Ratio C / Rust | Mechanism and corrective experiment |
|---|---|---|---|
| N-body | 3081.825 / 9.146 / 26.160 | 337 / 118 | Five bodies, repeated float array updates; fixed raw arrays in peers. Simple RSS ~715 MiB. Count float boxes/live allocations per step, distinguish retention from allocator caches, use packed stores, fixed arrays and register promotion. |
| Binary trees | 1447.158 / 9.151 / 10.164 | 158 / 142 | Class plus optional children vs C pointer nodes and Rust Option<Box<Node>>; peers release trees. Measure node layout, option allocations, traversal, destruction and live nodes. Test nullable pointer niche where valid, arena/index/pool mode separately. |
| Matmul | 274.522 / 2.485 / 1.865 | 110 / 147 | Same i,k,j ordering; dense peer arrays vs generic growth/access and repeated FP overwrite. Direct typed load/store, no boxing, alias proof, bulk zero, loop blocking and vectorization after scalar parity. |
| JSON | 23.301 / 1.748 / 1.881 | 13.3 / 12.4 | General DOM parser/serializer vs hand-coded known-schema peers. Compare DOM-to-DOM and schema-to-schema, profile UTF-8 scan, token allocation, object lookup, numeric conversion and serialization. |
| Sieve | 31.656 / 3.007 / 3.717 | 10.5 / 8.5 | Simple i64 flags vs C byte flags and memset. Match packed flags, bulk reset and prepared marking. Separate bitset variant. |
| SHA256 | 20.171 / 2.480 / 3.836 | 8.1 / 5.3 | i64 bytes and schedule with masks vs u8/u32/fixed schedule. Match widths, direct block loads, rotate intrinsic, fixed stack storage. Separate scalar and accelerated library comparisons. |
| Fannkuch | 88.292 / 11.631 / 18.977 | 7.6 / 4.7 | Three arrays of nine values vs fixed local arrays. Stack placement, direct swaps, bounds proof. |
| Spectral norm | 21.377 / 3.680 / 2.175 | 5.8 / 9.8 | FP vector access and eval_a helper/division. Inline where profitable, isolate division and loads, preserve FP semantics. |
| TCP echo | 43.042 / 8.308 / 9.768 | 5.2 / 4.4 | Line/text API vs fixed-size byte buffer. Match framing, reuse buffers, profile syscall counts, copies and thread handoff. |
| Queens | 30.641 / 6.172 / 8.904 | 5.0 / 3.4 | Recursive flag array tests/stores vs dense bytes. Typed borrowed arrays, check elimination across calls. Separate bitmask solver. |
| ANSI terminal | 13.982 / 3.406 / 2.642 | 4.1 / 5.3 | 5000 formatted lines and checksum. Inline append formatting to reserved buffer, avoid intermediate text; time formatting, materialization and scan. |
| Sort int64 | 8.778 / 3.296 / 2.672 | 2.7 / 3.3 | Simple quick_sort vs C qsort and Rust sort_unstable; setup differs. Matched heapsort shows larger gap. Profile copies, comparator, swaps and accesses. |
| Word frequency | 4.988 / 2.124 / 2.464 | 2.35 / 2.02 | Simple lookup plus update and keys then lookup again, peers use one slot/entry update. Single-probe entry update, reserve, direct values iteration, hash reuse. |
| Async file I/O | 3.137 / 1.698 / 2.286 | 1.85 / 1.37 | Four threads, different text preparation/write sizes. Match payload, writes, checksumming; isolate thread creation and I/O. |
| File mmap/read | 36.016 / 24.515 / 19.335 | 1.47 / 1.86 | Simple requests text and byte_at, C scans mapped/read buffers. Measure mapping vs copy/validation vs scan. Borrowed byte views with lifetime proof. |
| Dijkstra | 2.594 / 2.359 / 2.874 | 1.10 / 0.90 | Small graph, growable arrays vs preallocated storage. Separate graph build, heap operations, traversal; expand graph sizes. |
| Native loader fixture | 2.417 / 2.344 / 2.844 | 1.03 / 0.85 | Short scalar recurrence and startup; retain as control. |

Node/Python on the same report (ms): Dijkstra 31.070/29.458, word frequency 30.493/31.166, sort 28.869/18.034, JSON 23.524/14.516, matrix 20.186/162.716, N-body 30.973/1314.534, binary trees 36.558/46.898. Go/Bun unavailable in that cohort; rerun before ranking.

## 4. Array and dict JIT design

PR #14231 already introduces tagged-int and typed push inlining, closure devirtualization/inlining, string builder pattern lowering, sharded heap metadata reads, capacity masking and unwatched dictionary registry lock avoidance. Avoid duplicating these in the self-hosted path; inventory and port missing equivalent semantics.

Standard array fixture generates an LCG value, pushes into an empty array, then sums. Split into: arithmetic-only, reserved append, growing append, prepared read/reduction, random read, overwrite, copy and destruction. Stress case metadata must name actual distinct elements, construction timing and engine tier. Standard dict fixture has 2,000 updates and 250 distinct formatted keys, then lookups with temporary KvPair. Bun uses Object.create(null); add both JS Map and object lanes, integer and string keys, prepared and fresh keys, distinct and repeated keys, hit/miss, delete/reinsert, load-factor sweeps, iteration, pre-reserved/growth, concurrent readers and writers where allowed.

Design:
- Preserve generic tagged arrays for heterogeneous or representation-observable values. Support dense u8/i8/u16/i16/u32/i32/u64/i64/f32/f64/bool and fixed arrays under explicit representation contracts. Packed bool bitsets remain an explicitly distinct choice.
- Place length, capacity, stride and layout facts in MIR. Propagate through typed calls, aliases, returns and monomorphized generic code. A function call or mutation invalidates facts unless effects prove otherwise.
- Hoist receiver/type/length and bounds guards to loop preheader only if dominance, nontrapping execution, lifetime, effects and range prove legality. Zero-trip loops must preserve original exceptions and evaluation order. Guarded fast path plus checked original loop when proof is incomplete. Never disable checks globally.
- Reserve capacity when count is proved; use typed push and bulk initialized storage. Raw uninitialized reservation must not expose unread/uninitialized slots. Handle overflow, length limits, allocation failure and negative repeat behavior.
- Inline direct typed loads/stores; remove repeated boxing, array header calls, safepoint queries and length calls only under valid proofs. Preserve worker safepoint obligations and mutation snapshot semantics.
- Dict entry/update: compute hash and locate slot once, with lifetime-bounded entry semantics; do not retain slot pointers across resize, reentrant callback or concurrent mutation. Optimize fused update only when evaluation order and effects permit. Borrow immutable text keys and cache hashes only with valid identity/content lifetime.
- Benchmark existing table against grouped control-byte probing, open addressing, Robin Hood and Swiss-style alternatives with measured memory/probe distributions. Select per existing container profile rather than imposing a global implementation. Preserve equality/hash contracts and iteration semantics, adversarial collision handling, and deterministic modes.

## 5. Runtime representation and memory ownership

Separate raw scalar values, dense typed arrays, tagged dynamic values, and reference/value aggregates. Ensure ABI descriptors explicitly encode widths, signedness, layout, ownership and version. Reuse existing pointer/container profiles (embedded, array/index, pool/group-ID, hash-backed) and do not introduce an incompatible pointer model. Generation-tagged handles remain checked where stale handles are possible.

For locally confined value aggregates: scalar replacement, stack promotion, last-use move, borrow of unchanged values, and small fixed arrays. Escape analysis must cover calls, closures, return, storage into containers, async suspension, FFI, dynamic dispatch and instrumentation. For trees: compare reference class GC mode, deterministic ownership where permitted, pool/index and arena lifetime. Preserve identity and alias semantics, and never free shared nodes prematurely. Audit Option/Result representation and tag/niche eligibility. Apply recent native struct, generic-copy and array-drop fixes consistently to pure-Simple, seed and all backend modes; MIR-level tests alone do not qualify runtime lifetimes.

Track allocation count, bytes allocated/freed, retained capacity, peak live bytes, allocator reserved bytes, object types, large allocations and per-batch residual live bytes. Long-run tests must exercise returns, exceptions, cancellation, hot replacement and GC/nogc modes. Explicitly test float overwrite and nested aggregate destruction.

## 6. Native binary size, startup and resident memory

Dec 3 ARM64 stripped Clang O3 lld 6.4 KB, Simple P3B O3 lld 33.6 KB (5.25x C), Rust O3 no-LTO lld 309.1 KB (Simple ~11% of Rust). RSS respectively 2908, 5376 and 3696 KiB (Simple 1.85x C, 1.45x Rust). Simple dev/O3 debug without XRay 49.6 KB vs 398.0 KB with XRay, identical 5376 KiB measured RSS. GNU ld output ~66 KB vs lld ~34 KB; section/segment layout matters. Windows Clang 13 KiB/5648 KiB RSS; Simple 62 KiB/8260 KiB; Rust 263 KiB/5812 KiB. These mixed-workload peak measurements do not attribute byte-level causes.

### Binary audit
- Compare empty main, hello, argv-print, arithmetic-only, array-only, dict-only, text/file, tiny TUI/GUI builds at identical optimization, target and link model. Report file size, loadable segment bytes, dynamic dependency closure and static code size separately.
- llvm-size/llvm-readobj/linker map: attribute code, rodata, data, BSS, TLS, unwind, relocations, metadata, padding and retained runtime symbols. Compare Spy off/on and debug off/on factorially. Inspect why symbols are rooted before removal.
- Measure section GC, archive granularity, function/data sections, identical code folding when semantics permit, ThinLTO, static core plus lazy shared providers, platform-specific alignment. Preserve required unwind/ABI metadata and instrumentation behavior. Release uses target-native capable linker; for LLVM ThinLTO verify actual lld/native support. Dev/debug can use verified Simple linker per existing policy.

### RSS audit
- Direct launch controller samples at entry, before allocation, after initialization/touch, after kernel, after release and after idle. Record allocator live/reserved, stack, heap, code cache, shared/file-backed/private dirty and peak.
- Linux smaps/smaps_rollup PSS/private bytes plus rusage peak; Windows working set/private committed and mapping inventory; macOS physical footprint and resident mapping data; BSD available equivalent; SimpleOS/embedded image bytes, high-water heap/stack and mapped pages. Do not compare unavailable counters as zero.
- Measure 1/10/100 idle workers and active workers, shared dynlib/code mappings, allocator arenas, thread/fiber stack reservation vs committed bytes, lazy initialization and huge pages policy.
- Identify largest retained runtime feature owners before pruning. Lazy initialization of optional registries, thread pools, GC, tracing and libraries must preserve first-use latency and correctness. Compare aggregate memory and cold/warm latency; avoid moving cost invisibly into the first user request.

## 7. Shared compiler architecture

```mermaid
flowchart TD
    F[Frontend typed HIR] --> M[Shared MIR facts and passes]
    R[Runtime layout and ABI contracts] --> M
    M --> A[LLVM AOT]
    M --> J[Cranelift JIT]
    M --> I[Interpreter and ExecIR]
    M --> L[SMF loader]
    J --> H[Hotness and promotion policy]
    L --> H
    H --> O[Optimizing tier]
    O --> L
    O --> J
```

Reuse existing shared HIR/MIR, ExecIR, backend plugin, hotspot, loader and runtime owners. Implement optimization facts centrally, backend-specific instruction selection in its backend. No separate benchmark-aware lowering. The frontend remains backend-independent; perform expensive analyses only in selected build/JIT optimization tiers. Track phase time and compile memory.

Suggested pass sequence: normalize typed aggregates -> representation inference -> alias/effect and escape facts -> scalar replacement -> bounds/range proofs -> loop versioning/hoisting -> runtime intrinsic selection -> inlining/SSA -> vectorization/cost model -> backend validation. Use the same semantic contract for Rust seed and pure-Simple runtime twins. When proof is uncertain, preserve existing checked operations.

Runtime helper specialization must use admitted ABI/artifact identity with final link validation; a cache hash alone is insufficient. Include layout/ABI version, target CPU, backend, profile and proof dependencies in cache keys. Invalidate on incompatible reload or runtime swap.

### Hotspot and Java comparison
Reuse current counters, tier promotion and cache infrastructure. Fast interpreter -> Cranelift baseline -> optional LLVM optimizing tier, shared by JIT and SMF. Measure compilation budget, code cache footprint, profiling overhead, guard failures, first-call and steady throughput. Start with static type/locality specialization. Introduce speculative devirtualization, OSR and deoptimization only with verified state reconstruction, safe points and version ownership. Keep dynamic code replacement atomic and existing Spy/debug compatibility. Benchmark against warmed Java 21 C2 and current Java LTS, warmed Bun and native C/Rust/Go in the same persistent process timing boundary. Include cold process and warmup curves separately.

## 8. Additional benchmark registry

| ID proposal | Workload family | Cases / dimensions |
|---|---|---|
| PERF-ARRAY | typed arrays | allocation, reserve, repeat, push, grow, shrink, read/write, scan, random access, slice, copy, drop; all widths and cache-size regimes |
| PERF-ABI | call boundary | typed/generic/any, function pointers, closure captures, interface and module calls, FFI, return tuple, multi-module inline |
| PERF-MAP | hash maps | int/text/fixed struct keys, hits/misses, upserts, entry, iteration, duplicates, skew, resize, delete, collision distribution |
| PERF-LIFE | lifetime | nested value/class arrays, Option/Result, generic returns, float overwrite, escape/non-escape, tree destruction, GC/nogc |
| PERF-TREE | locality | pointer tree, embedded, array/index, group-ID, pool, hash-backed, traversals, insert/remove, stale-handle coverage |
| PERF-TEXT | text | ASCII/Korean/UTF-8, validation, Unicode scalar/grapheme boundaries, formatting, substring, search, parse numbers, bytes vs text, ropes vs builder |
| PERF-NUM | compute | integer recurrence, branch mix, division/modulo, strict FP32/64, dot, matrix, stencil, reductions, random gathers, SIMD scalar fallback |
| PERF-SYNC | concurrency | atomics, locks, channels, task/fiber spawn, queue, work stealing, worker pool, false sharing, contention |
| PERF-IO | I/O | file/map/read/write, batching, read line vs fixed bytes, TCP and local sockets, async completion, zero-copy where supported |
| PERF-APP | application | compiler HIR/MIR traversal, SSD-style indexed queues/pools, DOM create/update/query, JS/SS/WASM bridge, GUI 2D CPU/SIMD, DB scan/index/query |
| PERF-BOOT | footprint | empty/hello/args; tiny CLI/TUI/GUI; static/shared; startup pages, 1/10/100 workers, baremetal/SimpleOS |
| PERF-HOT | runtime | cold parse/load, first JIT, hot call, warmup, 10 min steady, mixed types, code replacement, deopt/OSR, code cache |

These IDs are proposed labels; allocate canonical identifiers using the existing traceability registry rather than inventing parallel requirement numbering. Include random/sorted/reversed/duplicate cases, L1/L2/LLC/DRAM sizes, empty/single/max-bound cases and 1/2/many threads.

## 9. Measurement procedure and regression enforcement

1. Resolve current release commit, actual compiler binary digest, stage admission, runtime ABI/artifact identity and backend/profile/tool invocations. Verify optimization level via emitted code and remarks.
2. Reproduce old and current same-host baselines. Pin CPU where supported, record frequency/governor, host load, tool versions, input seed, cache state, NUMA and memory limits.
3. Separate process startup, setup, kernel, teardown and complete task. Use direct process timer and in-process monotonic timer; no shell startup in kernel measurements.
4. Compare same algorithm, widths, overflow, float mode, encoding, ownership and output. Maintain distinct idiomatic-library comparisons if implementations differ. Verify checksums independently, use runtime inputs and extra seeds to prevent dead-code elimination. Keep failures/unavailable/fallback explicit.
5. Use randomized/interleaved paired runs, >=30 independent process blocks for qualification where practical, multiple sessions, report median, p95, confidence intervals and raw series. For JIT log in-process warmup/tier changes; for memory include release and idle time.
6. Collect CPU instructions, cycles, branch misses, cache misses, allocator calls, bytes copied, runtime-call counts, syscalls, IR/disassembly and optimization remarks. Linux perf, Windows ETW, macOS Instruments or platform equivalent. Profile separately from primary timing to avoid measurement distortion.
7. Change one mechanism at a time, A/B against same artifact lineage, verify correctness and retain both before/after receipts. Combine winners and rerun full tests to detect interactions. Record negative experiments as well.
8. Use existing SDN peer receipt gates, budget files and performance suites. CI fast lane runs correctness and stable microbench/structural checks; dedicated performance hosts run full peer matrix; SCV checks new evidence coverage incrementally without burdening normal build. Gate on statistically meaningful recurrent regressions, not noisy single samples.

Receipt fields: commit, compiler/runtime digests, admission, target, profile, backend, actual tier/fallback, optimization flags, linker, feature profile, seed, input size, boundary, checksum/oracle, raw samples, process RSS/PSS, live bytes, compilation phases, code size, CPU/environment, pass remarks and linked test/requirement IDs.

## 10. Implementation phases

| Phase | Work | Exit evidence |
|---|---|---|
| 0 | Current baselines and benchmark gap audit; size/RSS attribution; instrument allocations | Reproducible receipts and ranked measured hotspots; all existing rows classified |
| 1 | Dense typed layout parity, fixed arrays, direct access and checked loop proofs | Scalar parity retained; A02/A13/UTF-8/Adler improve; semantics tests pass |
| 2 | Ownership/float lifetime, struct/Option/Result and tree allocation | Bounded live bytes; no leaks/UAF/double frees; N-body/trees rerun; profile coverage |
| 3 | Dict entry, capacity, hash/probe and string formatting paths | Bun array/dict stress matched or beaten on qualified cohorts; map semantics preserved |
| 4 | AOT optimizer parity, ThinLTO, SIMD, code-size and startup trimming | Native suite plus small binaries; no build-speed or memory regression outside budgets |
| 5 | Shared JIT/loader promotion, persistent cache, long-run hotspot qualification | Warm Bun and Java C2 comparisons; tier receipts; safe reload and cache invalidation |
| 6 | Cross-platform and application qualification | x86-64/ARM64 Linux/Windows/macOS, BSD, SimpleOS/baremetal where supported; RISC-V/QEMU correctness, physical performance where available |

Use actual existing owners: src/compiler/50.mir, 70.backend, 80.driver; src/compiler_rust/compiler/src/codegen and interpreter*, src/compiler_rust/runtime/src/value; runtime_native.c and pure-Simple twins; existing test/05_perf/cross_language_suite, scripts/perf/interp_jit, peer-receipt SDN and startup budgets. Verify exact current paths/owners during implementation. Dependencies: runtime ABI before lowering specialization, proof before check elimination, ownership before long-run qualification, true linker/LTO activation before size claims.

## 11. SSpec acceptance and correctness

Illustrative scenario prose; adapt to repository SSpec grammar and registered IDs.

- Given identical typed arrays with signed extrema, zero length and mixed aliases, when optimized and reference paths run, then values, errors and mutation order match; packed storage is verified only when eligible.
- Given a loop whose array length can change through a callback, when optimized, then the compiler declines unsafe guard hoisting or invalidates facts; compare against interpreter.
- Given a zero-trip loop with a potentially trapping receiver, the optimized program observes the original evaluation semantics.
- Given a dictionary upsert with an effectful RHS, resizing or collision, then evaluation order and equality semantics match the existing path and no stale slot is reused.
- Given repeated creation/drop of float, nested struct, generic array, optional tree and closure values, then live allocations stabilize after each batch and no invalid access occurs.
- Given Spy-off stripped binaries, verify actual instrumentation-section inventory and same observable behavior; report executable+dependency size and memory separately.
- Given a hot function and compatible/incompatible module replacement, verify promotion, fallback, invalidation and existing frame lifetime.
- Given a correct benchmark with engine fallback, failed checksum or unsupported target, the result is explicitly invalid for its claimed lane and CI cannot convert it into a passing numeric row.

Add unit branch/range coverage for layout and arithmetic proof cases, integration across public container APIs, differential interpreter/JIT/AOT/SMF tests, sanitizer/allocator checks, property-based alias/lifetime tests and acceptance performance receipts. Verify with existing Lean/TLA+ workflow where appropriate: bounds and range proof soundness, generation/lifetime invariants, cache/version state machine. Generated assertions must retain traceability to the specification. Aim for >=95% branch coverage in changed proof/lowering helpers and >=85% in applicable integration targets, with supported exceptions documented. No false precision for physical target performance under emulation.

## 12. Proposed targets and non-regression

All are engineering targets, not achieved measurements. Ratchet from verified current baseline in stages rather than asserting all must pass immediately.

| Metric | Intermediate target | Final target |
|---|---|---|
| Scalar native vs C/Rust | <=1.10x time | <=1.05x |
| Prepared dense array/FP vs matched C/Rust | <=2x | <=1.15x |
| General native suite vs matched C/Rust | <=2x geometric mean; track worst rows | <=1.25x geometric mean; individually explain exceptions |
| Native vs Go | <=1.25x | <=1.0x |
| Warm JIT vs Bun | <=1.15x each matched stress family | <=1.0x geometric mean, no unexplained >1.15x |
| Warm hotspot vs Java C2 | <=1.5x | <=1.15x |
| SMF fresh process vs Java | <=0.5x | <=0.33x |
| Minimal stripped binary | cut attributed excess bytes | near C for equivalent closure; smaller than Go |
| Peak/private memory | eliminate demonstrated retention and unnecessary runtime initialization | near C/Rust for same storage/lifetime and target |
| Build throughput / startup | no statistically significant regression without approved tradeoff | preserve existing fast dev path and cache behavior |

Keep valid evidence even when an optimization hurts another architecture or memory mode. Choose target/profile-specific defaults using causal evidence. Never reduce checks, observable work, iteration counts or supported semantics to pass a budget.

## 13. Sources and next implementation scope

- Script PR #14231 (merged 2026-12-05): https://github.com/ormastes/simple/pull/14231
- Script harness: https://github.com/ormastes/simple/blob/release/1.0.0/scripts/perf/interp_jit/profile-interpreter-jit-vs-bun-python.shs
- Historical RC72 Bun report: https://github.com/ormastes/simple/blob/release/1.0.0/doc/10_metrics/compiler/simple_jit_bun_performance_2026-12-01.md
- ARM64 native matrix: https://github.com/ormastes/simple/blob/release/1.0.0/doc/01_research/local/arm64_compiler_linker_perf_matrix_2026-12-03.md
- Windows matrix: https://github.com/ormastes/simple/blob/release/1.0.0/doc/01_research/local/windows_x86_64_compiler_linker_agent_perf_matrix_2026-12-03.md
- Full stack baseline and loader: https://github.com/ormastes/simple/blob/release/1.0.0/doc/09_report/release_1_0_0_perf_benchmark_2026-11-30.md
- Native diagnostics §§8.7–8.14: https://github.com/ormastes/simple/blob/release/1.0.0/doc/03_plan/compiler/startup_performance/minimal_binaries_startup_runtime_performance_2026-12-01.md
- Individual fixture source: https://github.com/ormastes/simple/tree/release/1.0.0/test/05_perf/cross_language_suite/workloads
- LLVM vectorization and alias checks: https://llvm.org/docs/Vectorizers.html
- Linux mapping accounting: https://www.man7.org/linux/man-pages/man5/proc_pid_smaps.5.html
- Java tiered compilation: https://docs.oracle.com/en/java/javase/11/jrockit-hotspot/compilation-optimization.html

First implementation wave: instrument and reproduce A02, A13, dict stress and N-body; implement shared dense storage/access proofs and ownership fixes in named owners; run independent peer comparisons and retain evidence. Current exact release-head numbers, granular RSS attribution, Go/Bun across the full native suite, and Simple warmed Java-matched results remain open measurements.


---

## 14. Carbon DOD Weak-Point Audit (2026-12-05, `release/1.0.0` @ `9279068b525`)

Deep source-level audit across all four execution domains identified **66 code-verified performance, memory, and storage bugs** (zero speculation; every row verified against live `release/1.0.0` source). All remediations are body-only / ABI-preserving so Carbon library pack public interfaces (`config/build/carbon_lib_packs.sdn`) and checked semantics remain 100% intact.

### 14.1 C & Rust Core Runtime Weak Points (`src/runtime/runtime_native.c`, `src/compiler_rust/runtime/src/value/`)
| ID | Owner | Root Cause | Axis | Carbon DOD / Algorithmic Fix |
|---|---|---|---|---|
| RT-01 | `runtime_native.c:8843-8898` (`rt_sort`, `rt_array_sort`) | O(N²) insertion sort on generic & packed `f64` arrays + full temp `buf` copy | Perf + Mem | Stable O(N log N) bottom-up merge sort directly on `data` (typed `double` for packed `f64`) |
| RT-02 | `runtime_native.c:8999-9031, 15411-15421` (`rt_array_sorted`, `rt_core_dict_array_hash`) | Heap-boxes every `double` of packed `[f64]` via `rt_value_float` just to sort or hash | Perf + Mem | Sort raw `double*` directly; hash folded IEEE-754 `uint64_t` bits with 0 allocations |
| RT-03 | `runtime_native.c:12548-12631, 13295-13319` (`rt_array_push`, `rt_push`, `rt_core_array_reserve`) | Double heap-registry lookup on every push even when `len < cap`; OOM `realloc` wipes `len`/`cap` & corrupts aux accounting | Perf + Mem | `rt_core_array_ptr_hot` + `if (len >= cap)` grow helper; preserve state on `realloc` OOM |
| RT-04 | `runtime_native.c:7031-7059, 10762-10786, 12604-12612, 12811-12820, 15881-15924` (`rt_slice`, `rt_core_zero_array_alloc`, `rt_range`, `rt_array_concat`, `rt_dict_keys`/`values`/`entries`) | Per-element `rt_array_push` loops instead of `memcpy`/direct fill; O(N) length-count loop in `rt_slice` | Perf | Bulk `memcpy` for matching-layout concat & `step==1` slice; direct slot fill for `range`, `zero_array_alloc` (O(1) for `i64` `calloc`), and dict views |
| RT-05 | `runtime_native.c:15481-15652` (`rt_dict_new`, `rt_core_dict_resize`, `core_dict_put_seq`, `rt_dict_get_i64_raw`) | `rt_dict_new` ignores `cap_hint`; resize re-hashes & re-canonicalizes every key; `rt_dict_get_i64_raw` probes twice; update at 70% load resizes before checking existing key | Perf + Mem | Honor bounded power-of-2 `cap_hint`; direct placement via cached `e->hash` on resize; single-probe `rt_dict_get_i64_raw`; check existing key before resize |
| RT-06 | `runtime_native.c:5360-5380` (`rt_string_new`) | Global spinlock on every 0/1-byte short-string cache hit | Perf + Contention | Lock-free `_Atomic(RtCoreString*)` acquire/release fast path |
| RT-07 | `runtime_native.c:7066-7118` & `collections.rs:8008-8016` (`rt_slice` non-ASCII) | Double UTF-8 prefix scan from byte 0 for `start` and `end` | Perf | Scan `end - start` codepoints starting from `start_byte` |
| RT-08 | `runtime_native.c:5687-5712` (`rt_string_builder_push`) & `string_builder.rs:44-166` | C misses raw `.rodata` literals; Rust validates UTF-8 per push (`String` UB on non-UTF-8), double-probes registry, fails to zero `magic` on free | Perf + Safety | C uses `rt_string_bytes_fast`; Rust switches to `Vec<u8>`, single `get_typed_ptr`, and zeroes `magic` |
| RT-09 | `collections.rs:1951, 5126, 5168, 7941, 8135, 8179, 8265, 8299, 8709` & `dict.rs:285` | Rust twin parity: 4× lookups in `rt_string_concat`, 2× in `rt_interp_cstr` & `rt_dict_get_i64_raw`, per-element push loops, boxed packed sort | Perf + Mem | Single-lookup `get_typed_ptr`, single-probe `rt_dict_get_i64_raw`, bulk `copy_nonoverlapping`, in-place typed slice sort |

### 14.2 Stdlib / Libs Carbon DOD Weak Points (`src/lib/`)
| ID | Owner | Root Cause | Axis | Carbon DOD / Algorithmic Fix |
|---|---|---|---|---|
| LIB-01 | `nogc_{sync,async}_mut/io/buffer.spl` (`_bytes_to_text`, `BufferedWriter.write`, `read_exact`, `read_line`) | O(N²) byte-by-byte string concat (`result = result + char_from_code(b)`) and O(B²/k) `self.buf = self.buf + data` | Perf + Mem | Pre-sized `[u8]` + single `rt_bytes_to_text`; fixed reusable staging buffer / O(N) chunk flatten |
| LIB-02 | `common/json/serializer.spl` & `common/json/value.spl` | Per-node `[text]` array + intermediate `join()`; 6–8 string passes in `json_value_escape_string`; O(K²) duplicate-key scan & array copies in `_json_value_object_at`/`from` | Perf + Mem | Single shared flat `out: [text]` buffer (Carbon DOD); single-pass byte-span escaper; O(K) `Dict` index when `K > 16` |
| LIB-03 | `common/text_advanced.spl` (`levenshtein_distance`, `cut`, `split_n`, `escape_json`) | O(N·M²) 2D DP with per-cell row copies and 2 single-char slices/cell; full `split`+`join` in `cut`/`split_n`; eager `chars()` in `escape_json` | Perf + Mem | 1D rolling `[i64]` row + upfront byte/codepoint array (O(min(N,M)) space); `index_of`+`slice` in `cut`/`split_n`; byte-span fast path |
| LIB-04 | `common/math/statistics.spl` (`_sorted_asc_internal`, `mode_single`) | O(N²) allocating insertion sort (N array copies); O(N²) nested frequency scan | Perf + Mem | Single-copy in-place O(N log N) Hoare quicksort; O(N) frequency pass preserving first-seen tie-break |
| LIB-05 | `common/algorithm_utils.spl` (`remove_duplicates`, `sorted<T>`, `sort_desc<T>`, `find_sublist`, `_copy_i64_array`, `is_sorted`) | O(N²) `remove_duplicates`; O(N²) insertion `sorted<T>`; missing `break` in `find_sublist`; unhoisted `.len()` | Perf + Mem | O(N) open-addressed set / dict dedup; O(N log N) stable merge sort + in-place reverse; add `break` & hoist `.len()` |
| LIB-06 | `common/crypto/sha256.spl`, `crypto/types.spl`, `common/text_bytes.spl` | Full-input 2× `padded` copy + per-64B-block `[i64; 64]` heap alloc in `sha256_bytes`; O(N²) `crypto_bytes_to_text`; double full-buffer copy in `text_to_bytes` | Perf + Mem | Stream 64B blocks + 128B tail buffer + hoisted `w: [i64; 64]`; O(N) byte buffer conversion; direct `rt_text_to_bytes` |
| LIB-07 | `nogc_sync_mut/src/collections/hashmap.spl` & `hashset.spl` | `HashMap.with_capacity` not rounded to power-of-2 (64-bit `%` forever); `_rebuild` re-hashes every key instead of `s >> 2`; `HashSet.union`/`map` zero cap hint | Perf + Mem | Round capacity to power-of-2; recover hash `s >> 2` in `_rebuild`; pre-size blank arrays & `HashSet` ops |
| LIB-08 | `common/encoding/{utf8,toml,ini,base58}.spl`, `base_encoding/base64.spl`, `sdn/encode.spl`, `regex_engine/char_utils.spl` | Per-codepoint `[i64]` allocs & O(N) tail scan in `utf8`; O(N²) concats in `toml`/`ini`/`base58`; redundant full copy in `base64`; per-byte `substring`+66-char `contains` in `sdn/encode`; 98-branch string ladder in `char_utils` | Perf + Mem | Inline byte decode/encode & O(1) backward scan; flat `parts: [text]` join; direct ASCII `base_encoding_bytes_to_text`; `byte_at(i)` ASCII checks |
| LIB-09 | `nogc_sync_mut/src/collections/btree.spl`, `nogc_async_mut/array.spl`, `nogc_{sync,async}_mut/buffer/utilities.spl`, `common/encoding/{cbor,msgpack}.spl`, `common/crypto/{pbkdf2,xxh3}.spl` | O(N) shift `BTreeMap`; 3-array-per-recursion `array_sort_by`; dead `char_at` + 16-branch hex decode; per-iteration HMAC allocs in `pbkdf2_sha256`; double-copy `cbor`/`msgpack` | Perf + Mem | Tracked in Wave 2 Carbon DOD backlog; highest-ROI hot paths fixed in Wave 1 |

### 14.3 Interpreter, ExecIR & SMF Loader Weak Points (`10.frontend/core/interpreter`, `95.interp`, `99.loader`)
| ID | Owner | Root Cause | Axis | Carbon DOD / Algorithmic Fix |
|---|---|---|---|---|
| INT-01 | `core/interpreter/eval.spl:1038`, `eval_stmts.spl:551, 643` | Permanent COW refcount leak (`val_copy_if_value_struct` never `val_free`d) forcing O(N²) array cloning on every `for` loop | Perf + Mem | `val_array_read_lease` + `val_free(lease)` on every exit path |
| INT-02 | `core/interpreter/eval.spl:869-921` (`eval_run_scope_defers`) | Scans entire defer/errdefer stack to index 0 on every block/call exit | Perf | O(1) empty/top-depth fast exit + `break` when `depths[i] < my_depth` |
| INT-03 | `core/interpreter/_EvalOps/access_literal_assign_eval.spl:429`, `eval_access.spl:41` | Allocates `type_name + "__" + field_name` + 2 hash probes on every `obj.field` access including locals | Perf + Mem | Skip enum/static lookup when local (`expr_owner_int >= 0`) or lowercase first byte |
| INT-04 | `core/interpreter/eval_tables.spl:870-1058` (`must_use_scan_source`) & `eval.spl:587` (`eval_cast_expr`) | Per-character heap string allocation storm during module load; O(E) enum scan in cast | Perf + Mem | Byte-offset scan with `byte_at` + fast-skip non-annotation lines; O(1) `index_of("::")` |
| INT-05 | `95.interp/execution/tiered_jit_manager.spl:83-313` (`record_call`) | 7 parallel `Dict<text, ...>` maps causing 8 string-hash probes per call | Perf + Mem | Carbon SoA flat arrays indexed by slot + 1-entry MRU `(last_name, last_slot)` cache |
| INT-06 | `95.interp/mir_interpreter.spl:1316-1348`, `95.interp/execir.spl:1384`, `95.interp/interpreter/pattern.spl:158` | Pooled frames zero high-water-mark `4096` slots per call; `execir_depth_cap()` polled inside loop; duplicate unreachable pushes in `analyze_match` | Perf + Mem | Track `active_len` / `.clear()`; hoist `cap = execir_depth_cap()`; track `arm_unreachable` bool |
| LDR-01 | `99.loader/loader/smf_cache.spl:501-510` (`smf_semantic_text_hash`) | O(N²) `char_code_at` loop mixing `byte_len()` with codepoint index (UTF-8 overrun bug) | Perf + Correctness | O(N) `input.byte_at(len)` |
| LDR-02 | `99.loader/loader/module_loader.spl:1031`, `smf_cache.spl:272`, `smf_mmap_native.spl:217`, `segment_mapper.spl:319` | O(S×G) & O(N²) full dict rebuilds on unload/clear/munmap | Perf + Mem | Batch dead-set filter in a single O(G+S) pass; single-pass `SmfCache.clear` |
| LDR-03 | `99.loader/loader/smf_reloc_partition.spl:24-78` (`smf_partition_code_relocations_v1`) | O(R²) dict-value array push copy + O(R×F) unsorted fallback | Perf + Mem | Flat SoA bucket accumulation materialized once at end |
| LDR-04 | `99.loader/smf_mmap_native.spl:194` & `loader/smf_group_batch_load.spl:420-432` | Uncached `platform_name_raw()` FFI per exec alloc; per-symbol `loader.modules[path]` overwrite + `current_time()` syscall + missing `break` | Perf + Syscalls | Memoize `_cached_map_anon_flag`; hoist module update & timestamp after loop; add `break` |

### 14.4 Compiler MIR Opt, Driver Cache & Linker Weak Points (`60.mir_opt`, `80.driver/cache`, `70.backend/linker`)
| ID | Owner | Root Cause | Axis | Carbon DOD / Algorithmic Fix |
|---|---|---|---|---|
| CMP-01 | `80.driver/cache/shared_generation_store.spl:339, 454-460` | 128-byte lease read limit rejects every real ≥160B lease (breaks cache GC/delete -> unbounded storage!); GC hashes full 256MB `.generation` under exclusive lock | Storage + Perf + Mem | Raise lease read bound `128 -> 1024`; read bounded 256-byte header for `ordinal` in GC |
| CMP-02 | `80.driver/cache/package_module_index.spl:140, 157, 578, 643, 734, 807, 864` | O(P³·M) package scheduling; O(L²) `frame_read_v1` tail copy; O(K²) `list_encode_v1`; O(D²) `invalidate_v1`; 2× validate & 3× full-file SHA-256 | Compile Perf + Mem + IO | Kahn's O(M+E) wave scheduler; `byte_at` `:` scan; `parts.join("")`; `Dict` visited set; single validate/hash |
| CMP-03 | `60.mir_opt/mir_opt/dce.spl:214` | Text-vs-int key bug (`visited.has("{block_id.id}")` vs `visited[block_id.id] = true`) causes O(2^depth) CFG worklist blowup on diamond chains | Compile Perf + Mem | Fix key lookup to `visited.has(block_id.id)` |
| CMP-04 | `60.mir_opt/mir_opt/_Inline/{driver,policy}.spl` | O(L+G) `next_inline_local_id` scan per callsite; dead `size <= threshold * 4` cap in `should_inline`; O(B·(L+G)) local cloning | Compile Perf + Code Size | Running `next_local_id` counter; enforce size cap on `_is_crypto_primitive` |
| CMP-05 | `60.mir_opt/mir_opt/{collection_opt_core,string_builder_opt}.spl` | O(I²) uncached `array_local_has_only_ignored_writes` + missing local-alloc guard (latent param-write elision); `string_builder_opt` stops after 1st accumulator per loop | Compile + Runtime Perf | Single-pass O(I) alloc/use maps + `alloc_locals.has(id)` guard; transform all safe accumulators |
| CMP-06 | `80.driver/cache/persistent_code_cache.spl:101, 206` | Double `.split(",")`, per-digit substring allocs, and native pointer `< "0"` comparison hazard | Compile Perf + Correctness | Single-pass `byte_at` integer parser |
| CMP-07 | `70.backend/linker/elf/elf_static_link.spl:404, 823, 1651` & `crt_discovery.spl:142` | O(S²) ARM EXIDX insertion sort + linear lookup; linear `libs` scans ignoring `export_owner`; `crt_discovery` bypasses cache on `verbose == true` | Link Perf + Mem | Merge sort + indexed EXIDX map; reuse `export_owner`; cache verbose CRT hits |

---

## 15. 96-Item Cross-Domain Benchmark & Comparison Matrix (90+ Items)

Tracks **96 concrete comparison benchmarks** (24 per domain across Interpreter, Compiler/Native/JIT, Loader/SMF/Startup, and Stdlib/Libs/Carbon) measuring **Wall Time (p50/p95)**, **Peak Memory (RSS/Allocations)**, and **Storage/Artifact Footprint** against matched peer runtimes (`C gcc -O3`, `Rust rustc -O`, `Go`, `Java 21` / `-Xint`, `Python 3`, `Bun`/`Node`).

### 15.1 Axis 1 — Interpreter & ExecIR Comparisons (`CMP-INT-01` .. `CMP-INT-24`)
| ID | Benchmark Item | Peer Comparators | Primary Axes | Weak-Point Link / Owner |
|---|---|---|---|---|
| CMP-INT-01 | Empty script startup (`noop`) | Python3, Java `-Xint`, Bun | Cold time, RSS | `driver_api_interpret.spl` |
| CMP-INT-02 | Hello print (`hello`) | Python3, Java `-Xint`, Bun | Cold time, RSS | CLI fast-path |
| CMP-INT-03 | Integer loop 1M (`int_loop`) | Python3, Java `-Xint`, Bun | Wall time, RSS | `eval.spl`, `execir.spl` |
| CMP-INT-04 | Recursive `fib(28)` | Python3, Java `-Xint`, Bun | Wall time, RSS | `eval_calls.spl`, `call_ic_*` |
| CMP-INT-05 | `for x in arr` iterate + append (COW lease) | Python3, Bun | Wall time, Alloc/RSS | **INT-01** (`eval.spl`, `eval_stmts.spl`) |
| CMP-INT-06 | Nested `for` read-only array scan | Python3, Bun | Wall time, Alloc/RSS | **INT-01** COW refcount leak |
| CMP-INT-07 | Hot function calls 100K (direct, 0 mut params) | Python3, Bun | Wall time, Allocs | `eval_calls.spl` / `call_method_eval.spl` |
| CMP-INT-08 | Hot method calls 100K (`arr.len()`, `s.byte_at()`) | Python3, Bun | Wall time, Allocs | `call_method_eval.spl` |
| CMP-INT-09 | Struct field read loop 500K (`self.x`) | Python3, Bun | Wall time, Allocs | **INT-03** (`access_literal_assign_eval.spl`) |
| CMP-INT-10 | Struct construction loop 100K | Python3, Bun | Wall time, RSS | `_shape_intern` caching |
| CMP-INT-11 | `match` multi-arm literal/enum dispatch 200K | Python3, Bun | Wall time, Allocs | `eval_match_expr` scope push |
| CMP-INT-12 | Block/call exit with active outer `defer` | Python3, Go | Wall time | **INT-02** (`eval_run_scope_defers`) |
| CMP-INT-13 | Enum cast `as i64` loop 100K | Python3 | Wall time, Allocs | **INT-04** (`eval_cast_expr`) |
| CMP-INT-14 | Module load `@must_use` source scan (10K lines) | Python3 parse | Cold load time, Allocs | **INT-04** (`must_use_scan_source`) |
| CMP-INT-15 | `TieredJitManager.record_call` 100K calls | Java tier counter | Wall time, Hash probes | **INT-05** (SoA + MRU cache) |
| CMP-INT-16 | ExecIR hot function dispatch 100K | Python3, Java `-Xint` | Wall time, Mem | **INT-06** (`execir.spl`) |
| CMP-INT-17 | MIR interpreter nested calls after large frame | Python3 | Wall time, Mem | **INT-06** (`mir_interpreter.spl`) |
| CMP-INT-18 | MIR interpreter `rt_array_push` 10K growth | Python3 | Wall time, Allocs | `mir_interpreter.spl` |
| CMP-INT-19 | Pattern exhaustiveness analysis (50-arm match) | Rustc match check | Compile/Interp time | **INT-06** (`pattern.spl`) |
| CMP-INT-20 | String build 50K fragments (interpreter) | Python3, Bun | Wall time, RSS | `StringBuilder` / `rt_string_builder` |
| CMP-INT-21 | Dict 20K upserts + 50K lookups (interpreter) | Python3, Bun | Wall time, RSS | **RT-05** / `dict.rs` |
| CMP-INT-22 | Typed closures 100K calls (interpreter/JIT) | Python3, Bun | Wall time, RSS | `eval_calls.spl` / PR #14231 |
| CMP-INT-23 | JSON parse+serialize 20 rounds (interpreter) | Python3 `json`, Bun | Wall time, RSS | **LIB-02** (`json/{serializer,value}.spl`) |
| CMP-INT-24 | Interpreter persistent RSS & scratch storage | Python3, Bun | Peak RSS, Disk bytes | **INT-01**, **INT-06** |

### 15.2 Axis 2 — Compiler, Native & JIT Comparisons (`CMP-CMP-01` .. `CMP-CMP-24`)
| ID | Benchmark Item | Peer Comparators | Primary Axes | Weak-Point Link / Owner |
|---|---|---|---|---|
| CMP-CMP-01 | A01 Integer recurrence 10M (native) | C `-O3`, Rust `-O`, Go | Wall time, RSS | Native LLVM/Cranelift scalar |
| CMP-CMP-02 | A15 Fibonacci 32 (native) | C `-O3`, Rust `-O`, Go, Java C2 | Wall time, RSS | Native call ABI |
| CMP-CMP-03 | A02 Dense array reduction 2M | C `-O3`, Rust `-O`, Go | Wall time, RSS | Packed layout + loop hoist |
| CMP-CMP-04 | A04 Heapsort 100K random | C `-O3`, Rust `-O`, Go | Wall time, RSS | Dense typed access |
| CMP-CMP-05 | Native `rt_array_sort` 20K i64 (random/rev) | C `qsort`, Rust `sort_unstable`, Go | Wall time, Allocs | **RT-01** (O(N²) -> O(N log N)) |
| CMP-CMP-06 | Native `rt_array_sort` / `sorted` 20K packed `f64` | C `qsort`, Rust `sort_by`, Go | Wall time, Float boxes | **RT-01**, **RT-02** (0 float boxes) |
| CMP-CMP-07 | Native `rt_array_push` 1M elements | C `realloc`, Rust `Vec::push`, Go `append` | Wall time, RSS | **RT-03** (single hot lookup) |
| CMP-CMP-08 | Native `rt_range(0, 1M)` & `rt_i64_array_alloc(1M)` | C `calloc`/loop, Rust `vec![0; N]` | Wall time, RSS | **RT-04** (bulk fill / O(1) zero) |
| CMP-CMP-09 | Native `rt_slice` (`step=1`) & `rt_array_concat` 500K | C `memcpy`, Rust `extend_from_slice` | Wall time, RSS | **RT-04** (bulk `memcpy`) |
| CMP-CMP-10 | Native `rt_dict_new(cap)` + 50K inserts + resize | C hash, Rust `HashMap`, Go `map` | Wall time, RSS | **RT-05** (`cap_hint` + hash reuse) |
| CMP-CMP-11 | Native `rt_dict_get_i64_raw` 500K lookups | C hash, Rust `HashMap`, Go `map` | Wall time | **RT-05** (single probe) |
| CMP-CMP-12 | Native `rt_core_dict_array_hash` packed `[f64]` keys | Rust `Hash` | Wall time, Float boxes | **RT-02** (0 float boxes) |
| CMP-CMP-13 | Native `rt_string_new` 1-byte cache 1M calls (1T/4T) | C static table, Rust `OnceLock` | Wall time, Contention | **RT-06** (lock-free atomic fast path) |
| CMP-CMP-14 | Native `rt_slice` non-ASCII UTF-8 text 50K slices | Rust `chars().skip()` | Wall time | **RT-07** (single prefix scan) |
| CMP-CMP-15 | Native `rt_string_builder_push` 500K + `.rodata` | Rust `String::push_str`, Go `Builder` | Wall time, Safety | **RT-08** (`rt_string_bytes_fast` / `Vec<u8>`) |
| CMP-CMP-16 | A13 FP64 dot product 524K | C `-O3`, Rust `-O`, Go | Wall time, RSS | Packed `[f64]` + direct access |
| CMP-CMP-17 | A14 Blocked FP64 matmul (17/32/128) | C `-O3`, Rust `-O`, Go | Wall time, RSS | Packed `[f64]` + loop proofs |
| CMP-CMP-18 | N-body 5 bodies (float overwrite & RSS) | C `-O3`, Rust `-O`, Go, Java C2 | Wall time, Peak RSS | Packed `[f64]` + ownership |
| CMP-CMP-19 | Binary trees depth 16 (alloc/free lifecycle) | C `-O3`, Rust `-O`, Go, Java C2 | Wall time, Peak RSS | Arena/niche/deterministic drop |
| CMP-CMP-20 | A11 CSR BFS 100K deg-8 & A09 Binary search 1M | C `-O3`, Rust `-O`, Go | Wall time, RSS | Dense `[u32]`/`[i32]` access |
| CMP-CMP-21 | MIR `dce` diamond CFG reachability (depth 30) | LLVM/rustc MIR DCE | Compile time, Mem | **CMP-03** (`visited.has(block_id.id)`) |
| CMP-CMP-22 | MIR `inline` + `collection_opt` + `string_builder_opt` | LLVM/rustc MIR opt | Compile time, Code size | **CMP-04**, **CMP-05** |
| CMP-CMP-23 | Package index schedule/decode/invalidate (500 pkgs) | Cargo/Go pkg graph | Build time, Mem, IO | **CMP-02** (`package_module_index.spl`) |
| CMP-CMP-24 | Shared generation store GC & stripped binary size | Clang/Rust/Go binary size & cache | Storage bytes, Lock time | **CMP-01** (`shared_generation_store.spl`) |

### 15.3 Axis 3 — Loader, SMF & Startup Comparisons (`CMP-LDR-01` .. `CMP-LDR-24`)
| ID | Benchmark Item | Peer Comparators | Primary Axes | Weak-Point Link / Owner |
|---|---|---|---|---|
| CMP-LDR-01 | SMF cold process startup vs Java 21 / Java 8 | Java 21, Java 8 `-Xint`, Python3 | Cold wall time, RSS | `smf_cache.spl`, `module_loader.spl` |
| CMP-LDR-02 | SMF `smf_semantic_text_hash` (16 KiB–64 KiB metadata) | C FNV-1a, Rust hash | Wall time, Correctness | **LDR-01** (O(N²) `char_code_at` -> `byte_at`) |
| CMP-LDR-03 | SMF `SmfCache.clear()` with 500 cached modules | Go/Java classloader unload | Wall time, Allocs | **LDR-02** (O(F²) -> O(F)) |
| CMP-LDR-04 | `moduleloader_try_unload_v1` (500 owned / 5K global syms) | dlclose / JVM unload | Wall time, Allocs | **LDR-02** (O(S×G) -> O(S+G)) |
| CMP-LDR-05 | `native_free_exec_memory` 1K exec slabs | `munmap` direct | Wall time, Allocs | **LDR-02** (O(M²) -> O(M)) |
| CMP-LDR-06 | `SegmentMapper` owner unmap & clear (500 symbols) | `munmap` per section | Wall time, Syscalls | **LDR-02** (`segment_mapper.spl`) |
| CMP-LDR-07 | `smf_partition_code_relocations_v1` (5K relocs / 100 fns) | `lld` / `mold` reloc split | Wall time, Allocs | **LDR-03** (O(R²) -> O(R)) |
| CMP-LDR-08 | `smf_partition_code_relocations_v1` unsorted symbols | `lld` / `mold` | Wall time | **LDR-03** (O(R×F) -> O(R log F)) |
| CMP-LDR-09 | `native_map_anonymous_flag` 10K exec allocs | C `MAP_ANONYMOUS` | Wall time, FFI calls | **LDR-04** (memoized host flag) |
| CMP-LDR-10 | `moduleloader_load_native_batch_v1` 200 symbols | dlopen batch | Wall time, Syscalls | **LDR-04** (hoisted module update + `break`) |
| CMP-LDR-11 | `MappedSmf.open` `stat` syscall count & zero-copy | `dlopen` / `mmap` | Syscalls, Copies | `smf_cache.spl`, `smf_mmap_native.spl` |
| CMP-LDR-12 | `read_semantic_fingerprint` 64 KiB section decode | C `memchr` | Wall time, Copies | `smf_mmap_native.spl` |
| CMP-LDR-13 | `persistent_code_cache` load & word decode (50K words) | C binary read | Load time, Allocs | **CMP-06** (`persistent_code_cache.spl`) |
| CMP-LDR-14 | `package_module_index` lockless read + decode (1K mods) | Cargo dep-info | Load time, Hash count | **CMP-02** (3× SHA-256 -> 1×) |
| CMP-LDR-15 | `package_module_index` `frame_read_v1` (64 KiB frame) | C framing scan | Load time, Copies | **CMP-02** (O(L²) -> O(L)) |
| CMP-LDR-16 | ELF linker `elf_arm_exidx_layout` (2K functions) | `lld`, `mold` | Link time | **CMP-07** (`elf_static_link.spl`) |
| CMP-LDR-17 | ELF linker `elf_needed_libs` / `elf_lib_export_size` | `lld`, `mold` | Link time | **CMP-07** (`export_owner` reuse) |
| CMP-LDR-18 | `crt_discovery` cached verbose lookup | `clang`/`gcc` driver | Startup time, Spawns | **CMP-07** (`crt_discovery.spl`) |
| CMP-LDR-19 | CLI `--version` / `--help` startup latency | `clang`, `rustc`, `go`, Python3 | Cold time, RSS | CLI fast-path |
| CMP-LDR-20 | Script `.shs` / `std.cli` startup fast-path | Dash, Python3, Bun | Cold time, RSS | `startup_argparse_mmap_perf_spec.spl` |
| CMP-LDR-21 | Compiler/loader failed `statx+readlink` probes | `rustc`, `go` | Failed syscalls | `check-compiler-loader-perf.shs` |
| CMP-LDR-22 | SMF file storage footprint (code + metadata bytes) | `.class`/`.jar`, `.o` | Disk bytes | `smf_cache.spl` |
| CMP-LDR-23 | Shared generation cache disk reclamation (`gc_v1`) | Cargo/ccache GC | Disk bytes reclaimed | **CMP-01** (`shared_generation_store.spl`) |
| CMP-LDR-24 | SMF hot-reload & generation swap RSS stability | JVM class redefinition | Steady RSS, Latency | `module_loader.spl`, `segment_mapper.spl` |

### 15.4 Axis 4 — Stdlib / Libs & Carbon DOD Comparisons (`CMP-LIB-01` .. `CMP-LIB-24`)
| ID | Benchmark Item | Peer Comparators | Primary Axes | Weak-Point Link / Owner |
|---|---|---|---|---|
| CMP-LIB-01 | `BufferedReader._bytes_to_text` (64 KiB ASCII/mixed) | C `memcpy`, Python `decode`, Go | Wall time, Allocs/RSS | **LIB-01** (O(N²) -> O(N)) |
| CMP-LIB-02 | `BufferedWriter.write` (8K × 1B small writes) | C `fwrite`, Rust `BufWriter`, Go `bufio` | Wall time, Allocs/RSS | **LIB-01** (O(B²/k) -> O(B)) |
| CMP-LIB-03 | `AsyncBufferedWriter.write` & `_bytes_to_text` | Tokio `BufWriter`, Go `bufio` | Wall time, Allocs/RSS | **LIB-01** (`nogc_async_mut/io/buffer.spl`) |
| CMP-LIB-04 | `json_serialize` nested 100-object array × 20 rounds | Python `json.dumps`, Go `encoding/json`, Rust `serde_json` | Wall time, Allocs/RSS | **LIB-02** (single flat `parts` buffer) |
| CMP-LIB-05 | `json_value_serialize` & `json_value_escape_string` | Python `json.dumps`, Rust `serde_json` | Wall time, Allocs | **LIB-02** (single-pass escape + flat buffer) |
| CMP-LIB-06 | `json_value_object_from` & `_json_value_object_at` (500 keys) | Python `dict`, Go `map`, Rust `Map` | Wall time, Allocs | **LIB-02** (O(K²) -> O(K)) |
| CMP-LIB-07 | `levenshtein_distance` (200×200 strings) | C DP, Rust DP, Python | Wall time, Peak Mem | **LIB-03** (O(N·M²) -> O(N·M), O(min(N,M)) mem) |
| CMP-LIB-08 | `text_advanced.cut` / `split_n` / `escape_json` (10K ops) | Python `split(1)`, Go `strings.Cut`, Rust `split_once` | Wall time, Allocs | **LIB-03** (`index_of`+`slice`, byte-span) |
| CMP-LIB-09 | `statistics.median` / `percentile_inc` (5K f64s) | Python `statistics`, NumPy, Rust | Wall time, Allocs/RSS | **LIB-04** (O(N²) alloc sort -> O(N log N)) |
| CMP-LIB-10 | `statistics.mode_single` (5K f64s) | Python `statistics.mode`, Go | Wall time | **LIB-04** (O(N²) -> O(N)) |
| CMP-LIB-11 | `algorithm_utils.remove_duplicates` (5K i64s) | Python `dict.fromkeys`, Rust `HashSet` | Wall time, Allocs | **LIB-05** (O(N²) -> O(N)) |
| CMP-LIB-12 | `algorithm_utils.sorted<T>` & `sort_desc<T>` (5K items) | Python `sorted`, Rust `sort`, Go `slices.Sort` | Wall time, Allocs | **LIB-05** (O(N²) insertion -> O(N log N) merge) |
| CMP-LIB-13 | `algorithm_utils.find_sublist` (10K haystack, mismatch) | C `memmem`, Python, Rust | Wall time | **LIB-05** (missing `break`) |
| CMP-LIB-14 | `sha256_bytes` (256 KiB payload) | C OpenSSL/scalar, Rust `sha2`, Go `crypto/sha256` | Wall time, Peak RSS | **LIB-06** (O(1) tail buffer + hoisted `w`) |
| CMP-LIB-15 | `text_bytes.text_to_bytes` & `crypto_bytes_to_text` (64 KiB) | Rust `as_bytes`, Go `[]byte(s)` | Wall time, Copies | **LIB-06** (eliminate double copy & O(N²)) |
| CMP-LIB-16 | `HashMap.with_capacity(1000)` + 10K inserts/lookups | Rust `HashMap`, Go `map`, Python `dict` | Wall time, Modulos | **LIB-07** (power-of-2 + `s >> 2` rebuild) |
| CMP-LIB-17 | `HashSet.union` / `map` (2K elements) | Rust `HashSet`, Python `set` | Wall time, Rehashes | **LIB-07** (capacity hint) |
| CMP-LIB-18 | `utf8_decode_all` / `text_truncate_bytes` (64 KiB) | Rust `str::chars`, Go `utf8`, Python | Wall time, Allocs | **LIB-08** (0 per-cp allocs + O(1) tail scan) |
| CMP-LIB-19 | `base64_encode` / `base64url_decode_strict` (64 KiB) | Rust `base64`, Go `encoding/base64`, Python | Wall time, Copies | **LIB-08** (zero redundant copy + pre-size) |
| CMP-LIB-20 | `sdn_encode` nested 200-key document | Go/Rust/Python serializer | Wall time, Allocs | **LIB-08** (`byte_at` + flat `parts` buffer) |
| CMP-LIB-21 | `toml_encode` & `ini_encode` (500 keys / 50 sections) | Python `tomli_w`/`configparser`, Rust `toml` | Wall time, Allocs | **LIB-08** (O(N²) -> O(N)) |
| CMP-LIB-22 | `regex_engine/char_utils.char_code` & `is_word_char` (50K chars) | Rust `char`, Go `unicode`, Python | Wall time, Branches | **LIB-08** (98-branch ladder -> O(1) `byte_at`) |
| CMP-LIB-23 | `base58_encode` / `base58_decode` (1K × 32B keys) | Rust `bs58`, Go `base58` | Wall time, Allocs | **LIB-08** (`first_nonzero` + pre-sized `[u8]`) |
| CMP-LIB-24 | `nogc_sync_mut/buffer/utilities` hex & string-to-bytes (32 KiB) | Rust `hex`, Go `encoding/hex`, Python | Wall time, Allocs | **LIB-09** (dead `char_at` + O(1) nibble) |

---

## 16. Wave 2026-12-05 Measured Evidence (ARM64 Linux `thor`, `release/1.0.0`)

**Host & Provenance:** Linux `thor` (`aarch64`, 14 cores, 122 GiB RAM), base `origin/release/1.0.0` (`9279068b525`).
**Producer separation (strictly maintained):**
- **C Core Runtime (`SimpleRT`):** `src/runtime/runtime_native.c` compiled with `gcc -O3 -std=gnu11` (representing native LLVM/Cranelift calls into the shared C runtime).
- **Pure-Simple Interpreter (`bin/local/simple` seed):** paired runs with `SIMPLE_LIB` pointed at unmodified `origin/release/1.0.0` vs patched worktree (`work/perf-carbon-90-matrix-20261205`), identical checksums verified on every workload.
- **Peer Languages (same host, same checksums):** `gcc -O3`, `rustc -O`, `go build`, `java` (Java 21), `python3` (3.12).

### 16.1 C Core Runtime Before vs After (`gcc -O3`, ARM64 `thor`)

| Workload | Before (ms) | After (ms) | Speedup | Notes |
|---|---:|---:|---:|---|
| `rt_array_sort_i64_10k_rev` | 125.727 | 0.221 | **568.9×** | Branchless tagged-int merge sort; beats C `qsort` (`0.270 ms`) |
| `rt_array_sort_f64_10k_rev` | 38.557 | 0.177 | **217.8×** | Direct `double*` merge sort, 0 float boxes; beats C `qsort` (`0.242 ms`) |
| `rt_array_sorted_f64_10k_rev` | 2.587 | 0.274 | **9.44×** | Zero float boxes |
| `rt_i64_array_alloc(1M)` | 7.450 | 0.086 | **86.6×** | O(1) `calloc` zero-page reuse |
| `rt_slice(step=1, 500K)` | 1.566 | 0.209 | **7.49×** | O(1) count arithmetic + bulk `memcpy` |
| `rt_range(0, 1M)` | 9.044 | 1.214 | **7.45×** | Direct contiguous slot fill |
| `rt_dict_f64_array_keys_2k` | 4.146 | 0.425 | **9.76×** | Folded IEEE-754 bit hash, 0 float boxes |
| `rt_dict_keys + rt_dict_values (32K)` | 4.525 | 1.103 | **4.10×** | Direct slot fill vs per-element push |
| `rt_string_new_1b_2M` | 21.201 | 7.971 | **2.66×** | Lock-free `_Atomic` acquire/release fast path |
| `rt_dict_32k_ins (presized)` | 4.951 | 2.241 | **2.21×** | Bounded power-of-2 `cap_hint` |
| `rt_dict_get_200k` | 14.714 | 6.886 | **2.14×** | Single-probe `rt_dict_get_i64_raw` |
| `rt_dict_32k_ins (grow)` | 4.890 | 3.019 | **1.62×** | Cached `e->hash` direct placement on resize |
| `rt_array_concat(500K)` | 1.448 | 0.926 | **1.56×** | Bulk `memcpy` |
| `rt_array_push_1M` | 9.448 | 6.347 | **1.49×** | Inline `rt_core_array_ptr_hot` + OOM-safe reserve |
| `rt_slice_utf8_2k` | 18.043 | 14.206 | **1.27×** | Single-prefix-scan UTF-8 `end_byte` |
| `rt_string_builder_push(.rodata)` | `raw_ok=0` (drop bug) | `raw_ok=1, len=12` | **Fixed** | `rt_text_view_abi` fallback |

### 16.2 ARM64 Peer Comparison (`thor`, matched checksums)

| Workload | SimpleRT (`runtime_native.c`) | C (`gcc -O3`) | Rust (`rustc -O`) | Go | Java 21 (cold / warm) | Python 3 |
|---|---:|---:|---:|---:|---:|---:|
| `sort_i64_100k_rev` (chk `150002`) | **2.453 ms** | 2.293 ms | 0.254 ms | 0.232 ms | 3.879 / 0.317 ms | 1.003 ms |
| `sort_f64_100k_rev` (chk `75001.0`) | **2.428 ms** | 2.285 ms | 0.188 ms | 0.294 ms | 4.339 / 0.692 ms | 0.987 ms |
| `array_push_sum_1m` (chk `1072988962055635`) | **13.567 ms** | 4.752 ms | 5.932 ms | 15.872 ms | 12.256 / 8.265 ms | 223.311 ms |
| `dict_32k_ins` (chk `22588348128`) | **4.771 ms** | — | 1.252 ms | 2.210 ms | 5.510 / 0.865 ms | 5.501 ms |
| `dict_get_200k` (chk `22588348128`) | **10.006 ms** | — | 6.008 ms | 10.326 ms | 11.377 / 13.150 ms | 25.243 ms |
| `startup_noop` (median of 7 runs) | **14.27 ms** (selfhost) / 15.91 ms (seed) | 1.07 ms | 1.19 ms | 1.50 ms | 69.89 ms | 30.37 ms |

### 16.3 Pure-Simple Interpreter Before vs After (`bin/local/simple`, identical checksums)

| Workload | Before (ms) | After (ms) | Speedup | Primary Fix |
|---|---:|---:|---:|---|
| `lib_algo_find_sublist` | 61.49 | 3.95 | **15.56×** | Missing short-circuit `break` |
| `lib_statistics_300` (`median`+`mode_single`) | 249.17 | 19.84 | **12.56×** | O(N log N) quicksort + O(N) `Dict` mode |
| `lib_algo_utils_400` (`dedup`+`sorted`) | 329.74 | 39.11 | **8.43×** | O(N) `Dict` dedup + O(N log N) merge sort |
| `lib_json_value_obj_200` | 223.35 | 29.95 | **7.46×** | O(K) `Dict` key index + flat `out: [text]` |
| `lib_utf8_4k` | 204.49 | 28.26 | **7.24×** | Inline ASCII/UTF-8 + O(1) backward scan |
| `lib_regex_char_utils_3k` | 620.58 | 155.83 | **3.98×** | O(1) `byte_at(0)` replacing 98-branch ladder |
| `lib_text_cut_escape_500` | 1687.88 | 822.79 | **2.05×** | Single-pass byte-span `escape_json` + `index_of` `cut` |
| `lib_base64_4k` | 138.94 | 68.06 | **2.04×** | Pre-sized `[0u8; out_len]` + direct text conversion |
| `lib_levenshtein_60x60` | 114.57 | 81.43 | **1.41×** | 1D rolling row O(min(N,M)) space + ASCII fast path |
| `lib_hashmap_800` | 286.14 | 220.32 | **1.30×** | Power-of-2 capacity + cached `(s >> 2)` rebuild |
| `int_tiered_jit_record_2k` | 145.26 | 129.37 | **1.12×** | Eliminated 4 redundant `.has()` double-probes |
| `lib_sha256_8k` | 2080.48 | 2065.42 | **1.01×** | Eliminated 2× full-input copy + 129 per-block allocs |

### 16.4 Verification Summary
- **C Runtime Selfchecks:** 8/8 PASS (`rt_carbon_perf_parity_selfcheck` 6/6 groups + 7 existing dict/f64/array/hardening selfchecks).
- **Rust Runtime Twin Tests:** 49/49 PASS (`simple-runtime --lib -- string_builder interp_cstr_tests dict`).
- **SPipe Regression Spec & Manual:** `test/05_perf/carbon_96_perf_regression_spec.spl` 10/10 PASS; `doc/06_spec/05_perf/carbon_96_perf_regression_spec.md` generated (0 stubs, `find doc/06_spec -name '*_spec.spl' | wc -l == 0`).
- **Existing Unit Specs:** 100% pass across touched modules (`algorithm_utils`, `json_serializer`, `text_json_escape`, `parsers_json_ops`, `tiered_jit_observation_admission`, `string_builder_opt`, `package_module_index`, `smf_reloc_partition`, `base64`, `sha256`, `buffer`, `buffer_utf8_line`, `async_buffer`, `utf8_validation`, `dce*`, `execir_slice*`, `execir_arena`, `mir_interp_execir_tier`); 0 regressions vs unmodified `origin/release/1.0.0`.
- **Full Evidence Report:** `doc/09_report/carbon_96_perf_audit_and_fixes_2026-12-05.md`.

---

## 17. Wave 2 (2026-12-06) Remaining Carbon DOD Fixes — Measured Evidence (`release/1.0.0`)

Body-only fixes across 23 owned files (0 public API/ABI changes; `build-carbon-libs.shs --check-versions` PASS: 16 packs, `version_bump_required: 0`):
- **Runtime (`RT-05`):** `core_dict_put_seq` pre-resize existing-key probe (no spurious resize/rehash on overwrites at 70% threshold) + `rt_carbon_perf_parity_selfcheck.c` Group 7 (**7/7 PASS**, tombstone churn & registry selfchecks PASS).
- **Stdlib Collections & Encoding (`LIB-07/08/09`):** `HashSet` capacity hints + `insert_known_new_no_resize` (`146.384 → 99.819 ms`, **1.47×**); `BTreeMap` sorted-append fast path, 1-cmp binary search & bulk slice copy (`72.213 → 51.829 ms`, **1.39×**); `HashMap.with_capacity` exact small-capacity parity (`compact_hamt_and_soa_maps_spec` **10/10 PASS**); `nogc_async_mut/array.spl` stable O(N log N) bottom-up merge sort `array_sort_by`; `base58.spl`, `nogc_{sync,async}_mut/buffer/utilities.spl`, `cbor.spl`, `msgpack.spl`, and `pbkdf2.spl` (PBKDF2 suite `85 s → 66 s`, **1.29×**, **113/113** encoding/crypto specs PASS).
- **Interpreter & Loader (`INT-03/04/06`, `LDR-02/04`):** `eval_access.spl` local/self/lowercase fast skip & byte-scanned interpolation; `eval_tables.spl` byte-indexed `must_use_scan_source` fast skip; `mir_interpreter.spl` O(1) bounded frame pool + in-place runtime array mutation; `segment_mapper.spl` O(N) single-pass rebuild filters; `smf_group_batch_load.spl` flat SoA reloc chains + O(1) `data_section_addrs` (**81/81** owned specs PASS).
- **Compiler Cache, Inliner & Linker (`CMP-01/02/04/07`):** `shared_generation_store.spl` `<= 256`-byte header prefix read in GC; `package_module_index.spl` eliminated 2×–3× duplicate SHA-256 & re-validation; `_Inline/{driver,policy}.spl` running `next_local_id` counter & enforced crypto `size <= threshold * 4` cap; `elf_static_link.spl` O(S log S) merge sort + O(1) EXIDX map & `export_owner` reuse; `crt_discovery.spl` cached verbose hits (**48/48** specs PASS).
