# GPU frontend and portable SIMD for the Simple toolchain

Design and implementation plan · 2026-12-07 KST · `ormastes/simple`, `release/1.0.0`  
Source snapshot [`079dd545636e`](https://github.com/ormastes/simple/commit/079dd545636e61d067d1d46acea43a9a205f9095). Measurements quoted below come from repository reports. This review inspected source and specifications. No compiler, GPU, or peer benchmarks were run for this document.

**Carbon Master Plan (incl. AMD Vulkan target):** [gpu_frontend_portable_simd_vulkan_carbon_plan_2026-12-07.md](../../../03_plan/compiler/frontend/gpu_frontend_portable_simd_vulkan_carbon_plan_2026-12-07.md) · **Shared CPU/GPU Parser Interface:** [gpu_parser_cpu_shared_interface_carbon_design_v1.md](gpu_parser_cpu_shared_interface_carbon_design_v1.md)

---

## 1. Engineering decision

Build a **hybrid parser frontend** first. Accelerate byte classification and structural indexing behind the existing parser contract. Keep the current grammar, CPU parser, diagnostics and stable HIR as the reference. A later resident GPU lane may produce local parsed HIR for independent declarations. Its value depends on how much work can stay on the device through the next stage. Measure time from available source bytes to usable HIR, then measure the entire build.

Make **prebuilt CPU SIMD providers** the first implementation for commonly used compiler and library operations. A caller can keep ordinary Simple code and the same public API. A library maintainer or application author can tag a scalar function with the existing SIMD preference. The compiler considers eligible changed bodies, reuses prepared library variants, and always retains a valid baseline for portable artifacts. A SIMD tag alone never consents to GPU execution.

Let the **build runner schedule shared GPU work** through an optional SOSIX service. A direct compiler can use the same service, own a local session for a sufficiently large job, or stay on CPU. The default small edit should reach a valid cache hit or prebuilt library before it even asks whether a GPU exists. For a single-file edit or a hot interpreter call, avoiding work entirely has first priority.

---

## 2. What is already present

| Evidence at the pinned revision | Consequence for implementation |
|---|---|
| The frontend switch accepts `off`/`on`/`hybrid`/`resident`/`auto` and a fallback policy. Its production availability constant is `false`. The common structural parse runtime has a CPU reference path. | Preserve CLI and receipt compatibility. Admit each actual device stage separately. A successful `hybrid` request that fell back to CPU cannot qualify a GPU result. [Switch][switch] · [Runtime][parse] |
| A lexical advisory wrapper produces scalar summaries and resolved state and can compare offered SIMD masks for quotes, escapes, comments, newlines and delimiters. | Reuse its field-level divergence reporting. First connect a real provider and collect parity. Remove the redundant scalar scan from admitted release execution only after parity and recovery coverage. [Advisory wrapper][advisory] |
| The September design describes GPU local parsing and CPU global-name and error-recovery work. The December source contains lexical and structural components beyond the original staged plan. | Resume at verified integration points. Exercise the normal compile, script and JIT entry points before changing defaults. [Frontend design][resident] · [Staged plan][waves] |
| A source-to-HIR specification covers bare, disabled and prefer-scalable SIMD annotations. A MIR intrinsic-lowering routine iterates functions, blocks and instructions and constructs replacement containers. | Preserve existing tag spelling. Trace which producer/tier actually invokes the routine and measure its visits and allocations. The source establishes a candidate cost, not its fraction of any build. [Decorator spec][tag] · [MIR pass][mir] |
| Baseline-compiled dispatch, per-ISA vector providers and capability code exist. The SOSIX design already defines variant discovery, target profiles and execution-state boundaries. | Extend the existing provider and binding paths. Test toolchain integration, actual selection and execution independently for each platform. [Vector dispatcher][dispatch] · [Variation design][variation] |
| The build runner exposes shared scheduling and single-flight contracts. A CUDA resident-session wrapper keeps a loaded session/module across sequential dispatches and documents the device mailbox limitations. | Extend ownership to optional multi-client work through SOSIX. Current in-process reuse does not establish cross-process sharing, simultaneous submissions, or an always-running device parser. [Runner][runner] · [CUDA session][cuda-session] |
| The SMF link driver under `gpu_smf` explicitly executes L2–L8 on the CPU over in-memory modules and emits stage receipts. Its reference archive stage has no archive inputs. | Use its ordering, relocation formulas and receipts as differential oracles. Add real archives and a selected-device receipt before claiming accelerated linking. [SMF link driver][smf] |

The Carbon ledger is present at this snapshot. On its ARM64 host the 1 MiB needle-at-end text search changed from **213.60 to 31.90 µs/scan**. On 550-byte HTTP input, reducing 12 FFI crossings to one gave **138.9 µs versus 141.3 µs scalar**. The 32,768-word bitmap operation took **124.0 µs boxed versus 17.0 µs through the raw DSO**. These are three reasons to test an entire parser-span call with native buffers and a small-input bypass. None measures source-to-HIR time. The ledger also records an open fresh-build driver target of 500 ms and missing Go/Bun on that host. [Carbon ledger][carbon]

In the earlier WSL fresh-Hello cohort, 11.697 s of 14.430 s elapsed outside the 2.733 s worker interval, which included 0.282 s of link time. The remaining 2.451 s includes everything else inside the worker. Even eliminating that entire remainder would leave about 11.98 s for this cohort. Instrument admission and library reuse in parallel with parser work. The practical order for small builds is SCV generation hit, application artifact hit, prebuilt semantic/native libraries, then acceleration of actual dirty work. *(External build-plan reference `[build-plan]` recorded in Source References.)*

---

## 3. How the hybrid frontend works

| Stage | First implementation | Next experiment and acceptance condition |
|---|---|---|
| Source admission | Resolve the immutable source view, language/dialect, encoding and dirty ranges. A cache hit returns the admitted result immediately. Async readers expose immutable byte spans with file IDs and offsets. | Batch dirty spans across independent files. Separate disk read and queue wait from parse service time. Preserve byte offsets and source-map identity for all diagnostics. |
| Lexical candidates | Scalar and CPU SIMD produce the same per-block byte masks. Track UTF-8 continuation state, quotes, escapes, comments, newline form and structural punctuation. | GPU generates block masks plus lexical transition summaries. Prefix-compose summaries in source order from the correct file-start state, then apply the incoming state to each block. Emit the exact first invalid byte. |
| Structure and tokenization | Resolve opaque regions before interpreting punctuation. Reconcile CRLF, indentation/dedent stacks, continuation lines and delimiter nesting. Generate compact ordered token kinds and start/end offsets. | Use bounded local stacks with spill/fallback; counts plus exclusive prefix sums assign deterministic output offsets. Carry over incomplete tokens. Put file boundaries in the batch descriptor so states never flow between files. |
| Grammar and local HIR | Canonical CPU grammar consumes accelerated tokens. Whole-file parsing remains available for recovery and dialects without qualified support. | Select declarations with known starting state and a proved resynchronization boundary. Use the same versioned grammar/actions and emit index-based local HIR, unresolved refs and source spans. Compare normalized HIR, including association and ordering. |
| Global semantics and errors | CPU handles import visibility, global symbol identity, expansion/effects requiring authority, and error recovery. It reports diagnostics in the same order as the reference. | The GPU may emit a compact work record containing file, region, grammar state, reason and snapshot generation. CPU returns a deterministic patch or reparses the enclosing region/file. Admit local semantic continuations independently. |
| Downstream | Feed the same HIR contract to interpreter, JIT and AOT. Keep source and execution modes independently selectable. | Retain intermediate buffers on-device only when the next admitted stage consumes them. Include materialization to the first real CPU consumer in the timing boundary. |

**Incremental edits.** Restart from a validated lexical checkpoint before the earliest changed byte. Continue until both lexical/indentation state and the following unchanged token sequence converge at a safe boundary. An unterminated string or a changed indentation level may invalidate the rest of the file. A macro, import or dialect change can invalidate more than one file. Include those dependencies in the existing SCV witnesses and cache keys. Size GPU batches by dirty bytes and ready independent regions, never by total repository size.

**Parallel limits.** Nested comments where the dialect allows them, unbounded indentation or nesting, recovery, embedded DSLs, and context-sensitive actions need more than punctuation masks. Use exact summaries where composition is proven. Route ambiguous regions to the CPU and count the fraction of bytes reparsed. For a case requiring whole-file recovery, discard provisional output before publication. Differential tests run both paths; production executes one admitted path plus any required recovery.

---

## 4. Application tags and target-specific lowering

**Example.** A library function computing a bitmap intersection can keep its scalar loop and take the existing bare `@simd` preference. All existing callers continue to call the same function. The prebuilt library can export a baseline and admitted variants behind one scalar ABI. For an application-owned loop, consider the tag while lowering that changed function. Existing untagged applications also benefit when they call an accelerated library operation. General untagged loop discovery remains a separately timed optimizing-tier experiment. The checked-in test also spells the explicit modes `@simd(disable)` and `@simd(enable, prefer_scalable)`. [Decorator spec][tag]

1. Record the existing HIR attribute once. At MIR construction, record function-local candidate and intrinsic-use bits. Include compiler/pass version, feature policy and relevant callee facts in incremental invalidation. Old cache entries with missing summaries require one rebuild. Preserve explicit intrinsic lowering even when a function has no annotation.
2. Prove element layout, trip count/range, aliasing, side effects, observable exception order and lifetime. Use a runtime disjointness/length guard when profitable. Overlap, unknown effects or unsupported operations retain checked scalar execution. Preserve the earliest trap and mutations before it. Floating-point reassociation or FMA contraction needs the corresponding numeric contract.
3. Lower recognized operations once to the existing target-neutral MIR or prebuilt bulk primitive. The backend chooses fixed or scalable vectors, tail handling and instruction forms. Prefer a bounded backend-specific subset in the dev/JIT baseline. Gate expensive loop discovery, cloning and cost-model searches behind optimized AOT or hot-tier budgets. [LLVM vectorizers][llvm-vec]
4. Compile the resolver at the architecture baseline. Keep target instructions inside separate provider objects or target-feature functions. Verify ISA isolation after link and LTO. For a single declared deployment target, direct-call an admitted variant. For a portable binary, resolve once at first use or load and cache a call target compatible with worker state. Keep lengths, pointers and errors ABI-stable. Mask, vector and device pointer types stay behind that boundary.
5. Distinguish the **build host**, **application target**, **executing worker**, and **GPU device**. An x86 workstation cross-building for RISC-V may use host AVX2 to scan source while emitting scalar/RVV application code selected for the deployment target. Cross-compilation must never run a target probe on the build host to decide application ISA support.

| Target | Useful first kernel | Legal execution and tail handling |
|---|---|---|
| x86-64 | SSE2 compare/mask byte classes, AVX2 32-byte scans, optional AVX-512 byte masks for bulk work | Check CPUID and OS-enabled register state before AVX-family execution. Require every instruction subset actually used, e.g. AVX-512BW for byte compares and VL if using its narrower forms. Scalar or proven-safe masked tail. Benchmark cycles and elapsed time for AVX2 versus AVX-512 per size and CPU. [Intel manual][intel] |
| Arm | AArch64 NEON 16-byte classification and bitmap operations. Add SVE predicated scans, then SVE2-only kernels for operations that benefit. | NEON uses fixed lanes. SVE uses the active vector length and a predicate for the remaining elements. Probe the OS/ABI and required extension; use the NEON path on supported Apple Silicon. Cover Linux AArch64, macOS arm64 and Windows ARM64 independently. Arm32 needs its own target/FP ABI and optional NEON admission. [Arm guide][arm] |
| RISC-V | RV64 scalar baseline and RVV 1.0 byte/word compare, mask and compact/reduce operations | Strip-mine by actual VL for remaining elements, advance by returned VL and select SEW/LMUL per operation. Never consume inactive or tail-agnostic lanes. Qualify required integer or FP extensions and OS vector state for eligible CPUs. Test several VLENs under emulation; set speed defaults from physical systems. RV32 and embedded Zve profiles need separate admission. [RVV lowering][rvv] · [Linux probing][hwprobe] |
| Other targets or limited OS support | Scalar bulk ABI with identical behavior. Wasm SIMD128 can implement the fixed-width ABI as a separate feature-qualified module variant. | A missing probe, provider or runtime capability chooses the baseline. SimpleOS/bare metal needs an explicit feature contract plus vector-state save/restore across preemption. Validate MinGW/MSVC symbol export, calling convention and loader entry points on Windows. |

Start with byte classification, bitmap AND and span search. Each exposes alias, tail and dispatch costs without depending on a full grammar rewrite. Test lengths `0, 1, W−1, W, W+1` and page-end buffers; sweep unaligned addresses and cache regimes. For scalable code `W` denotes the active lane count for the element type.

---

## 5. GPU ownership, build scheduling and other tools

**Share a resident service when it pays.** One SOSIX owner per admitted device and isolation domain manages the context, loaded modules, queues, events and a bounded buffer pool. Build workers submit typed job descriptors with immutable input handles, ranges, access mode, deadline and generation. Cache the loaded kernel/module and optionally a replayable command graph. Each submission has its own arguments, output range and completion event. A permanently polling GPU kernel is a later opt-in experiment with explicit watchdog, occupancy, idle-power and fairness tests. [CUDA session][cuda-session] · [CUDA best practices][cuda]

| Component | Default and experiment |
|---|---|
| Direct compiler, runner off | Baseline CPU path has no daemon dependency. Admit in-process SIMD first. Compare direct local GPU context against attaching to an already-live service for large batches. Charge cold context creation or attach latency to the job that incurs it. |
| Build runner on | Coalesce compatible jobs with existing single-flight and snapshot generations. First use a resident context with ordinary asynchronous launches. Batch only while enough work is ready before the oldest deadline. Bound CPU workers, in-flight bytes, device slots and pinned memory separately. Reserve capacity for interactive edits. |
| File I/O and SCV | On a verified unchanged generation reuse the result before enumerating sources. Issue bounded async reads for dirty inputs and prefetch the next batch while CPU/GPU parse the current one. Batch writes and publish atomically. Cancel stale work, keep buffers alive until completion, and charge background work and queue delays. |
| Interpreter and JIT | Reuse the frontend for source input. Use prebuilt span kernels for interpreter bulk primitives. Baseline JIT binds the prepared entry and avoids cold vector search. Hot JIT can specialize a proved loop after measuring compile cost, remaining iterations and code-cache bytes. General bytecode dispatch, calls and traps stay on CPU. Device execution of user code needs its own effect and synchronization contract. |
| AOT compiler | Keep the ordinary app build on prebuilt semantic/native library packs. Compile changed app bodies and genuinely missing specializations. Package only reachable variant families for the deployment profile. Large bootstrap builds can try bulk lexing, dense dataflow bitsets or stable table operations after measuring their share of elapsed time. |
| Linker | SIMD-scan long string tables and bulk symbol/index records. On large links try GPU stable key grouping, reachability frontiers or prefix-layout arithmetic. CPU resolves ambiguous/weak symbols, archive extraction, COMDAT rules, paired/overlapping relocations, relaxation and final publication. Only independent relocation calculations with frozen layout enter a device batch; validate range, sign and order before applying. Compare with selected native linker under identical LTO and link flags. |
| Loader and hot replacement | Parse and validate mapped SMF metadata with admitted CPU span helpers. Cache verified descriptors under module/runtime ABI and target identity. Test large offline metadata batches separately. CPU owns live relocation writes, page permissions, icache synchronization, unwind registration, swap and retirement of active versions. Tiny loads and first call bypass GPU setup. |

**Failure semantics.** Bind buffer leases to client, device and generation. On cancellation stop publication, drain events and release memory after last native access. On device loss invalidate bindings. Replay only pure, uncommitted work from immutable input; return the specified failure for a required unavailable GPU, and keep publication atomic on retry. Consumer diagnostics and output are deterministic across queue order. Test concurrent jobs, competing interactive workloads, service death and fallback through both entry points.

**Placement rule.** Compare best admitted CPU elapsed time with GPU queue wait + setup/attach + input preparation/transfer + kernels + output/validation + synchronization on the build critical path. Measure overlapped intervals as a timeline. Estimate residency, dirty bytes, number of files, language mix, transfer pattern and current contention from cheap existing metadata. Store thresholds offline by provider/device and workload; never run calibration during an ordinary build. Unified memory still needs page-fault, migration and synchronization measurements. Keep CPU useful with independent work but stop increasing queue depth when wall time, p95 latency or memory worsens.

---

## 6. Compile-time and resource acceptance

These are proposed budgets. Baselines are matched executions of the same producer, artifact profile and cache state with experimental acceleration disabled. Test both full runner modes. Instrument elapsed critical-path time and phase CPU time separately.

| Case | Initial pass condition |
|---|---|
| Unchanged app, warm SCV, prebuilt libs | Zero accelerator jobs, device queries, new compiler workers and library rebuilds; `<= 1 ms` prepared-snapshot verification, `<= 5 ms` warm SCV / `<= 10 ms` p50 end-to-end overhead, and zero regression on no-op builds. |
| Fresh tiny app, warm libraries, and one-file edit | GPU probes, driver loads and GPU IPC `= 0` under `auto`. Incremental vector-candidate tracking adds zero whole-module scans; retain the `<= 500 ms` fresh-Hello target and `<= 150 ms` p50 goal. |
| Untagged medium/large dev build | Zero extra whole-module scans or MIR copies solely for candidate discovery. Paired end-to-end p50 and p95 upper confidence bound for slowdown `<= 0.2 ms` p95 (and `<= 1%` on qualified hosts) against control; report worker allocations and peak private bytes. |
| Tagged dev/JIT | Compare identical source with optimization enabled/disabled, recording both compilation and execution. Enforce a cap on time and variant count (starting at `1` extra variant per eligible app function in exploratory dev runs). Use prebuilt entries for common operations; a cost-cap hit selects scalar or a prebuilt call. Measure cold first-result p95. |
| GPU auto admission | First satisfy the existing frontend plan's `<= 1 ms` p95 boundary on fixed tiny fixtures; additionally require `>= 1.5x` median speedup at the declared boundary AND `>= 10%` median **end-to-end** gain for the named large-build class, a paired confidence interval excluding parity, and `<= 2%` p95 regression. Use per-device admission with separate cold service, warm service, and contention results. |
| Startup, memory, storage | On the tiny default path require zero additional GPU DSOs, contexts or device allocations. Record executable + required dependency bytes, private RSS/PSS, driver/runner idle memory, pinned and device high-water bytes, code-cache and on-disk pack/cache growth. Set machine-specific caps from baseline before enabling a provider. |

An inconclusive interval keeps the existing default. Keep a slower working implementation selectable for benchmarking under combinations where it may win. Store default decisions by size band, residency, target, backend, and runner mode. Use separate entries for direct, runner, and physical GPU configurations. Prefer improving cache reuse over accelerating a redundant pass.

---

## 7. Profiling matrix and delivery order

| Step | Implementation and experiment | Evidence required to advance |
|---|---|---|
| 0 — Baseline | Pin admitted seed/self-hosted stages, compiler/runtime digests and device/driver. Instrument entry → SCV → library hit → worker → lex/parse/HIR → codegen → link/load/first result. Add counters for MIR visits, copied bytes and probes. | Repeatable scalar results and a critical-path trace for a no-op, one-file edit, fresh Hello, medium app, large bootstrap and live server edit. Attribute outside-worker time. |
| 1 — Cheap CPU path | Ship a prebuilt lexical span provider on one physical x86 and one Arm host. Add candidate bits and fast-path unchanged MIR functions; port and verify RISC-V. Reuse existing lexical/advisory and decorator specs. | Differential parity, disassembly plus actual dispatch receipts, cold/steady timings and compile budgets. Distinguish a compiled RVV object from RVV execution. |
| 2 — Hybrid GPU scanner | Implement async batched byte masks and boundary reconciliation, first with CPU grammar. Expose per-stage actual placement through existing frontend switch. Compare scalar, SIMD, fused GPU and a forced-transfer diagnostic. | Correct spans, token order, first error, HIR and output. Demonstrate crossover in source-to-HIR and full build. Record kernel, copies, synchronization and fallback time. |
| 3 — Shared service and runner | Add device leases, per-client budgets and generation invalidation to the existing SOSIX/task paths. Compare runner off/on × service absent/cold/warm × workers 1/N × file I/O sync/async. | Isolate process startup from session reuse. Verify direct mode on GPU-less hosts, cancellation, service restart, fairness and bounded idle memory. |
| 4 — Local grammar and linker | Prototype one well-bounded grammar region and one large link stage independently. For linking include ELF/COFF/Mach-O fixtures where supported and SMF archives with deterministic selection. | Normalized parsed-HIR and diagnostic parity. Exact section/symbol/relocation map and functional artifact parity under deterministic settings. Inspect output size and link RSS. |
| 5 — Release defaults | Evaluate interpreter/JIT/AOT plus loader first-call/reload. Compare application build and boot under scalar, SIMD, hybrid and resident modes. Retain opt-outs and rejected combinations in the ledger. | Qualify per physical host, tier and boundary. Verify prebuilt/no-op paths again after combining winners. Promote a default only for cohorts that meet all applicable budgets. |

**Run protocol.** Use direct executable launch, fixed input digests and pinned tool versions. Randomize paired runs in at least 30 independent blocks across multiple sessions. Keep filesystem page-cache warmth, semantic/library/object hits, resident processes and actual executed work explicit. Collect p50, p95, paired intervals, raw samples and fallback counts. For p95 decisions collect additional blocks until the interval is informative. Compare current Go on matched native clean/edit/no-op builds. Compare Bun separately on matched preparation/bundle or standalone output and full web-app edit-to-first-correct-response. For a server speed claim run the same routes, DB state, validation, response bytes, concurrency and durability, reporting throughput, p99 and memory. Leave a missing peer row open.

**Correctness tests.** Partition source at every byte around UTF-8 sequences, CRLF, escapes, quote runs, multiline literals/comments, nested delimiters and indentation. Include malformed/truncated input, DSL transitions, macro expansions, aliases, overflow and strict FP. Diff the scalar/SIMD/GPU outputs and errors across all public execution paths. Exercise vector-length changes, unsupported ISA, cross-compile and provider mismatch. Use QEMU for RISC-V/Arm correctness where hardware is missing. Verify native performance on the physical target. Exercise separate seed and admitted self-hosted builds and both runner modes.

**Profile ledger row to update after every experiment**

| Revision / producer / host | Fixture / dirty bytes / cache state | Requested → executed path / reason | Wall p50/p95 / paired interval | Admission / queue / transfer / kernel / CPU / link | Memory / storage / startup | Oracle / receipt / decision |
|---|---|---|---|---|---|---|
| Pending physical qualification | Fresh, edit, no-op or bootstrap; include library, SCV and service generations | Scalar, SIMD ISA or device kernel ID; include runner and fallback | Baseline, candidate and ratio | Time and bytes; include uncategorized critical-path gaps | Peak private/pinned/device, installed bytes and first-use delay | Output digest or first diagnostic, raw samples, keep off / opt-in / auto |

**First patch to try:** add lexical-provider and MIR-visit counters behind existing profiling, verify a warm app/SCV hit bypasses both, and wire one prebuilt CPU byte-mask provider into the advisory wrapper. This gives a measured upper bound for GPU opportunity and a portable implementation that benefits machines without a GPU.

---

## 8. Carbon integration & AMD GPU Vulkan compute target

This design sits under the companion Carbon DOD master delivery plan ([gpu_frontend_portable_simd_vulkan_carbon_plan_2026-12-07.md](../../../03_plan/compiler/frontend/gpu_frontend_portable_simd_vulkan_carbon_plan_2026-12-07.md)), which aligns pack ABI versioning (`config/build/carbon_lib_packs.sdn`), slim-core closure ceilings, zero-ctor/zero-TLS provider DSOs, and SPipe qualification across **x86-64 (Linux/Windows)**, **ARM64**, **RISC-V `rv64gcv`**, **NVIDIA CUDA**, and **AMD GPU Vulkan Compute**:

1. **Already Landed Precursors (`release/1.0.0`):**
   - `W7-RVV` (`#15179`): RVV 1.0 VLEN-agnostic `text_level_kernels.c`, `http_rvv.c`, `bitmap_rvv.c` verified live under `qemu-riscv64` across `vlen=128/256/512/1024` (`151,341` parity checks each).
   - `W7-X86` (`#15181`): Explicit SSE2/AVX2/AVX-512 HTTP, Bitmap, and Engine2D providers verified across Linux ELF, Windows PE/COFF `.dll` (`0` `.CRT$X*`/`.tls$`), and live `qemu-x86_64` (`-cpu qemu64`/`Haswell`/`max`), plus `rt_simd_has_rvv()` dynamic hook.
   - `W7-COMP` (`#15183`): Zero-overhead `@simd` / `@simd(enable, prefer_scalable)` / `@simd(disable)` compiler plumbing (`compiler_mir 1.3.0`) with O(1) early return on untagged functions.
2. **Active Wave 8 Implementations:**
   - `W8-LEX-SIMD`: Prebuilt multi-ISA `lexical_mask_kernels` (`NEON`, `SSE2`, `AVX2`, `AVX-512BW`, `RVV 1.0`, `< 64 B` scalar bypass) bridged through `lexical_simd_provider_v1.spl` into [lexical_advisory_wrapper_v1.spl](../../../../src/lib/nogc_async_mut/structural/parse/lexical_advisory_wrapper_v1.spl) with live `qemu-x86_64` + `qemu-riscv64` parity.
   - `W8-GPU-PARSER`: CUDA Driver API hybrid lexical scanner (`lexical_gpu_kernel.cu` + `lexical_gpu_provider_v1` + `gpu_hybrid_scanner_v1`) executed live on host NVIDIA GB10 across batched `.spl` files with H2D/kernel/D2H/compose breakdown and per-file state isolation.
3. **AMD GPU Vulkan Compute Extension (Wave 9 `W9-VULKAN-AMD`):**
   - Mirrors the exact `LexicalCandidateMasksV1` 9-mask contract and file-boundary batch descriptor using **Vulkan 1.3 + SPIR-V 1.5 + `GL_KHR_shader_subgroup_ballot`** (`src/lib/gc_async_mut/gpu/engine2d/sffi_vulkan.spl` & `vulkan_lane_session.spl`) rather than ROCm-only kernels, enabling single-binary portability across Linux **RADV / AMDGPU-PRO** and Windows **AMD Adrenalin** without HIP SDK link dependencies.
   - Uses `VK_EXT_subgroup_size_control` (`requiredSubgroupSize = 32`) on Wave32 RDNA2/3/4 GPUs (`subgroupBallot(cond).x` maps 1:1 to a 32-byte lexical block) and automatically selects a Wave64 2-block-per-subgroup path (`subgroupBallot(cond).xy` via `gl_SubgroupSize == 64`) on GCN/CDNA or Vulkan implementations reporting `minSubgroupSize == 64`.
   - Keeps `libvulkan.so.1` / `vulkan-1.dll` unloaded (`0` loader probes) on tiny/default builds and distinguishes non-AMD Vulkan / Lavapipe functional validation (`functional-non-amd-vulkan`) from physical AMD GPU speed admission.

---

## Source references

Repository links are pinned to the inspected release snapshot (`079dd545636e`) alongside local workspace relative paths. External links give the ISA, vectorization and GPU transfer contracts used in the design.

- Repository architecture and current results: [GPU frontend stages][waves], [shared variation and SOSIX contracts][variation], [Carbon performance ledger][carbon], [AMD Vulkan Carbon plan](../../../03_plan/compiler/frontend/gpu_frontend_portable_simd_vulkan_carbon_plan_2026-12-07.md).
- Target and backend manuals: [Intel][intel], [Arm][arm], [LLVM RISC-V][rvv], [Linux RISC-V capability probing][hwprobe], [LLVM vectorizers][llvm-vec], [NVIDIA CUDA best practices][cuda].

[switch]: ../../../../src/compiler/00.common/structural_contracts/frontend_offload_switch.spl
[parse]: ../../../../src/lib/nogc_async_mut/structural/parse/runtime.spl
[advisory]: ../../../../src/lib/nogc_async_mut/structural/parse/lexical_advisory_wrapper_v1.spl
[resident]: ../../../01_research/compiler/parser/gpu_resident_frontend_cpu_work_table_parser_unification_2026-09-01.md
[waves]: ../../../03_plan/compiler/frontend/gpu_frontend_offload_plan.md
[tag]: ../../../../test/01_unit/compiler/frontend/standalone_simd_decorator_modes_spec.spl
[mir]: ../../../../src/compiler/60.mir_opt/mir_opt/simd_lowering.spl
[dispatch]: ../../../../src/runtime/providers/vector/vector_level_dispatch.c
[variation]: ../../compiler/simd_gpu_sosix_variation_final_2026-10-10_tldr.md
[runner]: ../../../../src/app/buildrunner/runner.spl
[cuda-session]: ../../../../src/lib/gc_async_mut/gpu_lane/cuda_resident_session.spl
[smf]: ../../../../src/compiler/70.backend/linker/gpu_smf/smf_link_driver.spl
[carbon]: ../../../09_report/perf/carbon_wave4_gap_and_architecture_ledger_2026-12-07.md
[build-plan]: https://chatgpt.com/library?file_id=libfile_fde3_f-7bfc160d2ed48191ad90815041029fc4_d42b59d4f8f08191864ae013c9e4242e&account_id=personal
[llvm-vec]: https://llvm.org/docs/Vectorizers.html
[intel]: https://cdrdv2-public.intel.com/825743/325462-sdm-vol-1-2abcd-3abcd-4.pdf
[arm]: https://learn.arm.com/learning-paths/servers-and-cloud-computing/sve/sve_basics/
[rvv]: https://llvm.org/docs/RISCV/RISCVVectorExtension.html
[hwprobe]: https://docs.kernel.org/arch/riscv/hwprobe.html
[cuda]: https://docs.nvidia.com/cuda/cuda-c-best-practices-guide/
