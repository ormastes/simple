# Simple performance and resource qualification plan

**Release branch:** ormastes/simple · release/1.0.0  
**Audit snapshot:** 7 December 2026 (KST) · [e8f402013985](https://github.com/ormastes/simple/commit/e8f4020139858be998ef63dba03c068f600e889e)  
**Decision:** Keep the six merged implementation tracks. Restore ordinary compiler qualification, then use that producer to measure the remaining gaps. Prioritize prepared FP64, dense collections, fixed-schema JSON, and object-heavy script fallback. Track latency, memory, storage and startup independently for every release claim.

This revises the December 5 plan. Sections 1–7 give the audit and the next design. Appendix A makes the new measurements reproducible. Appendix B preserves the original requirements, fixture definitions, platform constraints and historical results. The repository copy has also grown to 17 sections, including its 96-case catalog and two waves of changes. [Repository plan at the audit commit](https://github.com/ormastes/simple/blob/e8f4020139858be998ef63dba03c068f600e889e/doc/03_plan/compiler/perf/native_interp_jit_loader_performance_optimization_2026-12-05.md)

## 1. How much of the December 5 plan is done?

| Question | Verified at the snapshot | What closes the gap |
|---|---|---|
| Did the six Wave 3 implementation tracks land? | **6/6 merged.** A–F cover dense lowering, ownership, collections/JIT, loader/cache, footprint and benchmark infrastructure. | Rebuild the compiler/runtime pair and prove which paths ordinary emitted applications execute. |
| How many native algorithm families have matched Simple/C/Rust diagnostic timings? | **15/16** on a retained Linux x86-64 Stage 2 producer. The sixteenth produced incorrect sums in 8/36 controls despite exit status zero. | A16's raw/tagged callback ABI fix passed 36/36 controls in a controlled relink. Repeat through an ordinary build, including the generic fallback, on the qualified compiler/runtime pair. |
| How many of those 16 qualify the current self-hosted release? | **0/16 from that cohort.** Its producer at 676eb35f timed out during full CLI qualification. A separate December 7 attempt at df2241f8 failed its version contract. At the pinned head the Phase Ladder and Linux self-hosted smoke runs both ended **cancelled**. | A completed passing ladder, artifact digests and the same checked fixtures executed by those artifacts. A cancellation supplies no verdict on program correctness. |
| How much of the 96-case catalog does the unified runner invoke? | **9/96 unique IDs** in full mode, **8/96** in smoke mode, by static inspection of measurement calls. The ARM report separately covers 12 workloads with the seed, eight successful SMF workloads and seven direct C-runtime workloads plus hello. | Bind all required scenarios to executable cases and oracles. Deduplicate by case contract. Publish execution, correctness and four-axis coverage separately. |
| How many original phases have satisfied all their exit criteria? | **0/7 fully evidenced.** Every phase has implementation or diagnostic evidence. Current cross-platform, application-level and long-run peer results remain incomplete. | Close each phase against the original contract below. A merged PR, a named catalog row and a release result represent different milestones. |

The unified full-mode IDs are INT-01/03/04, CMP-05/07, LDR-02/19 and LIB-11/14 (all carry the common CMP- catalog prefix). Its INT-04 runs Fibonacci 24 while the catalog calls for 28. LDR-19 accepts any nonempty version text. Correct the fixture and strengthen the oracle before counting coverage. The catalog size is a constant and does not measure execution. [Unified runner](https://github.com/ormastes/simple/blob/e8f4020139858be998ef63dba03c068f600e889e/scripts/perf/run-carbon-96-matrix.shs) · [ARM64 cohort](https://github.com/ormastes/simple/blob/e8f4020139858be998ef63dba03c068f600e889e/doc/09_report/carbon_96_cross_language_matrix_2026-12-06.md) · [CLI qualification failure](https://github.com/ormastes/simple/blob/e8f4020139858be998ef63dba03c068f600e889e/doc/09_report/compiler/stage2_cli_entry_version_contract_regression_2026-12-07.md) · [Pinned Phase Ladder](https://github.com/ormastes/simple/actions/runs/47745626185) · [Pinned runtime smoke](https://github.com/ormastes/simple/actions/runs/47745626163) · [A16 ABI correction](https://github.com/ormastes/simple/pull/14918)

| Original phase | Implemented or measured | Remaining exit evidence |
|---|---|---|
| 0 · Baselines and instrumentation | Matched native diagnostics, ARM cohort, binary maps and Linux private-memory samples. | Canonical case resolution, raw samples and independent four-axis results from qualified artifacts. |
| 1 · Dense layouts and checked loops | Shared MIR bounds/loop-invariant work and dense numeric helper lowering landed. Current diagnostics expose costly prepared loops. | Show post-link direct typed access in public APIs on LLVM and Cranelift. Test aliasing, zero trips, safepoints and strict FP. [Compiler work](https://github.com/ormastes/simple/pull/14606) |
| 2 · Ownership, float and tree lifetime | Arena companion reports ~1,193 → 29.23 ms and incremental RSS 69.4 MiB → 896 KiB under its lifetime contract. | Ordinary tree and N-body profiles, GC/nogc batch drain, allocator live/reserved accounting, and equivalent destruction. [Ownership work](https://github.com/ormastes/simple/pull/14604) |
| 3 · Maps, arrays and strings | Guarded loops, closure devirtualization, builder lowering, capacity and map fast paths have a self-hosted-source port. | Emit and execute the port, verify hit counts, then rerun mixed types, resize, fresh/warm Bun and map/object peers. [Seed work](https://github.com/ormastes/simple/pull/14231) · [Self-hosted port](https://github.com/ormastes/simple/pull/14605) |
| 4 · Native optimization, SIMD and footprint | Safe folding/section work, link-map evidence and loader decode improvements. ARM stripped hello measured 20,520 B in one C-runtime lane. | Same closure across linkers, qualified native SIMD emission, process-ready/first-use speed and private-memory parity. [Footprint work](https://github.com/ormastes/simple/pull/14600) |
| 5 · Shared promotion and loader | JIT, loader and cache lifecycle work landed. Several operations have paired before/after timings. | Warm Bun/HotSpot runs, time to break even, byte-bounded cache, reload correctness and no increasing retained memory. [Lifecycle work](https://github.com/ormastes/simple/pull/14610) |
| 6 · Platform and app qualification | Linux ARM/x86, Windows, macOS and device-specific component results exist. The Carbon runner has landed. | Release artifacts on physical target hardware, equivalent web/DB/GUI/browser outputs and an explicit support/coverage matrix. [Runner work](https://github.com/ormastes/simple/pull/14603) |

The runtime work has measurable value already. On ARM64, seed-executed library statistics improved 249.17 → 19.84 ms and sublist search 61.49 → 3.95 ms. A direct C runtime call for reverse-sorting 10K integers improved 125.727 → 0.221 ms. The 100K reverse-sort peer row still took 2.453 ms in SimpleRT, 0.254 ms in Rust and 0.232 ms in Go. Keep both data sizes and the ordinary Simple call path. [Carbon audit and peer tables](https://github.com/ormastes/simple/blob/e8f4020139858be998ef63dba03c068f600e889e/doc/09_report/carbon_96_perf_audit_and_fixes_2026-12-05.md)

## 2. Native algorithm profile

Retained Stage 2 at 676eb35f, x86-64 Linux/WSL, LLVM route, matched C and Rust controls. Times are reported milliseconds for the task, except where a prepared kernel is explicitly named. The comparisons in Appendix B use earlier producers, input sizes or timing boundaries. Ratios below are Simple time divided by the faster of the two controls, rounded; a ratio above one means Simple took longer. These are diagnostic priorities.

| ID | Workload | Simple ms | C ms | Rust ms | Ratio to faster peer | First experiment |
|---|---|---:|---:|---:|---:|---|
| A01 | Recurrence, 10M | 4.5680 | 11.4314 | 4.0281 | 1.13× | Preserve scalar SSA. Separate process floor and inspect emitted loops. |
| A02 | u32 array reduction, 2,097,152 | 53.5045 | 12.3480 | 11.1839 | 4.78× | Measure initialize, touch and reduce separately. Count helper calls and guards per element. |
| A03 | Sieve, 10M | 1634.8233 | 103.5015 | 103.8914 | 15.80× | Compare byte flags and bulk reset first, then add a separate bitset case. |
| A04 | Random heapsort, 65,536 | 48.2703 | 10.8583 | 10.5890 | 4.56× | Direct checked swaps and comparator specialization. Prepared kernel 43.4424 / 7.1513 / 7.0257. |
| A05 | Binary search, 1M keys, 10K queries | 20.721 | 6.101 | 6.205 | 3.40× | Inline checked typed access. Sweep key size and misses. |
| A06 | Map, 2,048 keys / 8,192 queries plus writes | 3.038 | 2.420 | 2.672 | 1.26× | Split insert, lookup, overwrite and growth. Count probes, resizes and retained capacity. |
| A07 | Byte builder, 1M fragments | 110.9973 | 20.2031 | 23.5241 | 5.49× | Reserve, write directly and verify final materialization and copied bytes. |
| A08 | UTF-8 build and scalar traversal, 1M fragments | 132.325 | 18.968 | 19.859 | 6.98× | Attribute construction, decoding, scalar count/hash and lookup separately. Include Korean and malformed-input cases. |
| A09 | Adler-32, 8 MiB | 220.755 | 41.161 | 42.621 | 5.36× | Test borrowed packed bytes, direct loads and bounded modular reduction. |
| A10 | Fixed-schema JSON, 100K records | 828.0798 | 63.9671 | 55.4997 | 14.92× | Time generation and parse separately, then reduce allocations in each phase. |
| A11 | BFS, 8,192 vertices, degree 8 | 5.2056 | 2.3860 | 2.9073 | 2.18× | Reserve adjacency and queue capacity, compare packed indices, count edge loads. |
| A12 | Allocation, 100K | 62.239 | 13.216 | 16.259 | 4.71× | Track object class, lifetime, bytes and allocation count. Compare arena only when legal. |
| A13 | Strict FP64 dot, 524,288 | 80.548 | 10.540 | 10.761 | 7.64× | Prepared kernel 16.0543 / 0.9538 / 0.7431, or **21.60×** the faster peer. Count boxes, runtime calls and bounds checks before trying SIMD. |
| A14 | Matrix, N=128 | 25.2656 | 2.9595 | 5.0408 | 8.54× | Same ordering and strictness first. Measure fixed stride, register blocking and cache tiles separately. |
| A15 | Fibonacci 32 | 12.6332 | 10.7000 | 11.5209 | 1.18× | Kernel 9.9716 / 9.9892 / 9.8531. Preserve as a control and inspect call transformations. |
| A16 | Closure/callback controls | Invalid | — | — | — | Wrong sums in 8/36. Run raw and tagged ABI variants across generic callers, JIT, AOT, SMF and reload. |

A10 phase isolation gives the compiler and library teams two separate targets. With 100K records, Simple/C/Rust generation took 471.710/22.308/19.262 ms; parsing took 372.593/25.263/16.345 ms and digest took 15.652/10.092/9.841 ms. Independent phase samples do not add exactly to the task. A December 7 checked-search component change reduced separate 4,096-key and 65,536-key results from 0.7423 to 0.5040 ms and 1.0549 to 0.7847 ms. Carry that implementation forward and rerun A05 with its actual full input. [JSON phase isolation](https://github.com/ormastes/simple/blob/e8f4020139858be998ef63dba03c068f600e889e/doc/09_report/compiler/a10_retained_stage2_phase_isolation_2026-12-06.md) · [Checked-search results](https://github.com/ormastes/simple/blob/e8f4020139858be998ef63dba03c068f600e889e/doc/09_report/compiler/checked_search_library_2026-12-07.md)

**Native receipts:** [A01/A07/A10/A15](https://github.com/ormastes/simple/blob/e8f4020139858be998ef63dba03c068f600e889e/doc/09_report/compiler/a07_a10_a15_a01_retained_stage2_application_2026-12-06.md) · [A02](https://github.com/ormastes/simple/blob/e8f4020139858be998ef63dba03c068f600e889e/doc/03_plan/compiler/perf/a02_array_u32_normal_build_2026-12-06.md) · [A03/A04/A11](https://github.com/ormastes/simple/blob/e8f4020139858be998ef63dba03c068f600e889e/doc/09_report/compiler/a03_a04_a11_retained_stage2_application_2026-12-06.md) · [A06](https://github.com/ormastes/simple/blob/e8f4020139858be998ef63dba03c068f600e889e/doc/09_report/compiler/a06_retained_stage2_application_2026-12-06.md) · [A09](https://github.com/ormastes/simple/blob/e8f4020139858be998ef63dba03c068f600e889e/doc/09_report/compiler/a09_native_stage2_20261206/README.md) · [A14](https://github.com/ormastes/simple/blob/e8f4020139858be998ef63dba03c068f600e889e/doc/09_report/compiler/a14_retained_stage2_application_2026-12-06.md) · [A05/A08/A12/A13/A16](https://github.com/ormastes/simple/blob/e8f4020139858be998ef63dba03c068f600e889e/doc/09_report/compiler/native_algorithms_second_group_20261206/README.md)

## 3. Updated profile across the stack

“Repository” below means a retained run with its own producer, host and date. “Fresh” means executed during this audit on pinned source. A dash means unmeasured or inapplicable. Peak RSS, private bytes, incremental peak, GPU memory and disk bytes are distinct metrics.

| Subsystem and boundary | Runtime or startup evidence | Memory and storage evidence | What can be concluded |
|---|---|---|---|
| Interpreter / JIT / Bun, Windows seed (repository) | Eight small fresh-process fixtures favor Simple JIT against Bun 1.1.29. Of six scaled fixtures, four favor Simple. Array 5M 91.7/83.6 ms and dict 500K 116.9/91.1 ms favor Bun. | Peak RSS ranges were interpreter 17.5–25.0, JIT 20.9–25.6, Bun 96.1–110.1 MiB. Code-cache size and private bytes are missing. | Strong startup-inclusive results. Repeat persistent kernel and ten-minute mixed runs on the admitted port with a pinned current Bun. [Windows data](https://github.com/ormastes/simple/pull/14231) |
| Native versus Go / Java | Historical ARM64 mixed kernel, fresh process, Simple LLVM P3B 117.78 ms, C 63.48, Rust 58.42, Go 57.74. Java 21 C2 28.99 and C 34.43 ms are warm-kernel rows. | Historical stripped ARM binaries 33.6 KB Simple and 6.4 KB C. Mixed task peaks 5,376 and 2,908 KiB. | Warm native Simple/Java C2 crossover is still unknown. Compare the same kernel after stabilization. [ARM64 compiler matrix](https://github.com/ormastes/simple/blob/e8f4020139858be998ef63dba03c068f600e889e/doc/01_research/local/arm64_compiler_linker_perf_matrix_2026-12-03.md) |
| ARM64 seed / SMF applications | N-body seed source 481.513 ms, SMF 424.276, C 22.079, Rust 13.798, Go 24.272. Trees 650.267, 469.484, 14.655, 16.869, 27.629 ms respectively. | N-body seed/SMF peak 37,120/21,632 KiB, SMF 17,470 B. Trees 105,514/90,900 KiB, SMF 12,757 B. | SMF helps these seed workloads. Compare normal AOT and shared runtime deployment on the same data. [ARM matrix](https://github.com/ormastes/simple/blob/e8f4020139858be998ef63dba03c068f600e889e/doc/09_report/carbon_96_cross_language_matrix_2026-12-06.md) |
| Compiler / application build, WSL | Warm dependencies, fresh app Simple 14.430 s / Go 0.517 s; repeat 4.384/0.366 s. Of the 14.430 s, 11.697 s lay outside the worker and 0.282 s was link. Later provisional combined change, 30 pairs, fresh/repeat 4.258/1.498 s vs own control 4.763/1.659 s. | Measure peak concurrent process-tree PSS and read/write bytes for source, compiled library and cache. A repeat build may reuse different work than a fresh app. | Remove startup/driver overhead first. The existing warm-library gate requires **each** qualifying fresh app build within 500 ms. [Acceptance contract](https://github.com/ormastes/simple/blob/e8f4020139858be998ef63dba03c068f600e889e/doc/08_tracking/check/cold_application_warm_library_acceptance_20261203.md) · [Phase attribution](https://github.com/ormastes/simple/blob/e8f4020139858be998ef63dba03c068f600e889e/doc/03_plan/compiler/perf/build_and_web_js_performance_2026-12-04.md) |
| SMF loader, thor ARM64 | Seed fresh 16.13 ms p50, 18.18 p95. C fresh 2.42, Java 21 fresh 86.40 ms. Java warm kernel 0.367 ms has a separate boundary. Repeated hot-map open 121.98 → 87.66 ms for 50; unload, 150 symbols, 48.92 → 5.99 ms. | Simple SMF 8,614 B / peak 21,504 KiB, C executable 70,320 B / 9,272 KiB, Java class 954 B / 54,384 KiB. VM/runtime installation is additional. | Competitive against cold Java on this fixture. Plain native C starts faster and uses less peak memory. Account for the runtime once per deployment and once per fleet. [Loader lifecycle](https://github.com/ormastes/simple/blob/e8f4020139858be998ef63dba03c068f600e889e/doc/09_report/smf_loader_lifecycle_perf_2026-12-06.md) |
| JIT teardown / cache / hosted storage | Loader destroy 43.690 → 5.915 ms. Disk-cache admission p50 20.451 → 26.628 ms, p95 36.230 → 26.728 ms. Hosted DBFS append 1,014.946 → 38.709 ms. | Destroy peak RSS 279,392 → 343,960 KiB (+23.1%). Orphan cache files 86 → 0. DBFS peak 724,448 → 727,868 KiB. | Profile simultaneous live generations before promoting defaults. DBFS append is an isolated storage workload. [Four-axis tradeoffs](https://github.com/ormastes/simple/blob/e8f4020139858be998ef63dba03c068f600e889e/doc/09_report/jit_compiler_mem_storage_perf_wave3_2026-12-06.md) |
| Minimal native deployment, retained Stage 2 | Launch-to-exit p50 M00 Simple/C 1.443/1.205 ms; M10 1.496/1.290 ms. | M00 49,504/14,360 B and lifecycle peak 1,308/668 KiB. M10 84,752/14,520 B and 1,312/1,336 KiB. Identical M00 objects produced 23,080 B with LLD vs 49,504 B with mold. | Linker layout is actionable. Keep startup, private footprint and installed closure as separate gates. [Minimal targets](https://github.com/ormastes/simple/blob/e8f4020139858be998ef63dba03c068f600e889e/doc/03_plan/compiler/perf/minimal_application_target_qualification_2026-12-02.md) |
| ARM startup identities | Direct C-runtime hello 1.167 ms p50, 6.176 p95 vs C 0.917 ms p50. Separate self-host CLI version 12.923 ms. | C-runtime hello 76,336 B / 1,152 KiB vs C 70,312 B / 1,024 KiB. CLI 48,468,984 B / 17,152 KiB. | Compile empty, hello, args and tiny TUI/GUI via the ordinary producer. Label executable, compiler and runtime separately. [ARM cohort](https://github.com/ormastes/simple/blob/e8f4020139858be998ef63dba03c068f600e889e/doc/09_report/carbon_96_cross_language_matrix_2026-12-06.md) |
| SIMD text search, **fresh**, x86-64 | Distinctive 16-byte needle, Simple/glibc p50 20.47/45.09 µs per MiB; repeated-byte candidates 6,084.57/2,536.43 µs. Paired time ratios 0.458× and 2.459×. | Median peak around 1.6 MiB for both routes in a common executable. See Appendix A for files, hashes, launches and raw observations. | Input distribution reverses the winner. Evaluate a selective interior-byte check or adaptive fallback in the provider and then in its public caller. [Pinned provider](https://github.com/ormastes/simple/blob/e8f4020139858be998ef63dba03c068f600e889e/src/runtime/providers/vector/text_level_kernels.c) |
| STile GPU, GB10, prepared and resident | Plain 1024³ Simple selected 28.116 µs, cuBLAS 31.901, TileLang 48.563; generic Simple 2,950.103. At 256³ Simple 2.729 vs TileLang 1.850. Fused 1024³ 27.208 vs CuTe 34.986 and cuBLASLt 55.558; 256³ 4.745 vs TileLang 2.601. | Device event measurements. Preparation, host transfer, first compilation, plan-cache bytes, workspace and peak VRAM need public API receipts. | Kernel selection and shape matter. Count generated Simple and vendor-backed routes separately with the same precision/error contract. [Plain](https://github.com/ormastes/simple/blob/e8f4020139858be998ef63dba03c068f600e889e/doc/03_plan/evidence/processing_cuda_tile_combined_prepared_plain_gb10_2026-12-01.csv) · [Fused](https://github.com/ormastes/simple/blob/e8f4020139858be998ef63dba03c068f600e889e/doc/03_plan/evidence/processing_cuda_tile_combined_prepared_fused_gb10_2026-12-01.csv) |
| SIMD HTTP and database | Retained component report records ~28.5× scalar for CRLF and ~3.3× scalar for bitmap AND. Historical 100 lookup Simple/SQLite 356/393 µs; insert 2,131/247; transaction 5,572/279; update 1,160/217; delete 1,061/184. | Per-connection buffers, engine private bytes, index/table/WAL bytes and post-checkpoint disk use need matched service runs. | Real HTTP and database service parity remains open. Separate parse from transport and query compute from commit. [SIMD/server blockers](https://github.com/ormastes/simple/blob/e8f4020139858be998ef63dba03c068f600e889e/doc/08_tracking/bug/avx_server_system_perf_native_blockers_2026-11-07.md) · [CRUD comparison](https://github.com/ormastes/simple/blob/e8f4020139858be998ef63dba03c068f600e889e/doc/09_report/perf/db_crud_sqlite_postgres_compare_2026-06-21.md) |
| GUI and 2D | Windows seed JIT, 4K GUI DX 92.152 ms, software 380.398, Vulkan 123.542, pixel-checked including readback. Smaller web case DX 32.271 vs software 27.325 ms. Offscreen retained handoff reduced readbacks 16 → 8 across eight frames. | Vulkan scratch-capacity growth 2,277 → 612 KB/frame over a 50-frame experiment; software still 8,523 KB/frame in that test. Measure live CPU allocations and GPU budget across resize/idle. | Specify present-to-screen, offscreen and capture contracts separately. [DX profile](https://github.com/ormastes/simple/blob/e8f4020139858be998ef63dba03c068f600e889e/doc/10_metrics/ui/gpu_offload/directx_windows_perf_2026-12-05.md) · [Handoff](https://github.com/ormastes/simple/blob/e8f4020139858be998ef63dba03c068f600e889e/doc/10_metrics/ui/gpu_offload/ondevice_present_handover_2026-12-01.md) · [Frame residue](https://github.com/ormastes/simple/blob/e8f4020139858be998ef63dba03c068f600e889e/doc/08_tracking/bug/host_compositor_draw_ir_frame_residue_2026-12-03.md) |
| Web renderer, macOS MoltenVK | Four retained screenshot fixtures from a Stage 4 LLVM AOT benchmark. Vulkan/Chrome warm median ratios for static, layout, paint and browser home were 0.724, 0.910, 1.641 and 1.262. There were five Simple warm iterations and three Chrome iterations. | Whole benchmark peak RSS 4.60 GiB includes the harness. Separate browser process-tree PSS, renderer private bytes, VRAM and disk cache. | GPU readback matched Simple Engine2D pixels exactly. Chrome tol8 agreement ranged 42.58–93.95%, with missing content in static. Resolve layout and asset parity before timing a browser win. [Latency and images comparison](https://github.com/ormastes/simple/blob/e8f4020139858be998ef63dba03c068f600e889e/doc/01_research/local/simple_browser_vulkan_cpu_chrome_compare_2026-11-30.md) |
| JS / SimpleScript / DOM | One outer seed JIT + inner JIR cohort: warm 200K loop Simple/Chromium 374/400 µs, 50K calls 216/300, identity 726/500. Cold calls 3,911/1,100 µs with parse excluded on Simple. Object-pair fallback 7.914 s vs 0.0032 s cold. Separate Windows outer-interpreter run: JS polymorphic fallback 26.728 s warm, SS float helper 5.203 ms warm; 1,024-node DOM task ~170.79 s baseline → 6.019 s median after fixes. | Attribute parse/bytecode/code cache, hidden-class and inline-cache data, DOM node/string bytes, bridge allocations and retained handles. | Promote supported object and DOM work through the real web engine; track tier coverage. Keep cohorts and JS/SS semantics distinct. [JIR data](https://github.com/ormastes/simple/blob/e8f4020139858be998ef63dba03c068f600e889e/doc/03_plan/compiler/perf/build_and_web_js_performance_2026-12-04.md) · [Windows evidence](https://github.com/ormastes/simple/blob/e8f4020139858be998ef63dba03c068f600e889e/doc/09_report/build_and_web_script_perf_improvements_2026-12-04.md) |
| WASM | Historical roadmap reports ~222–693× V8 on selected arithmetic/matrix cases. Loop 113.9/0.51 ms, matrix 53.4/0.08 ms (rounded), unequal best-of sample counts. Superinstruction and memory fast-path code and a spec already exist. | Whole historical benchmark process peaked around 1.52 GB vs ~1.43–1.48 GB baseline. Per-instance committed memory, code cache, module bytes and first-use times need measurement. | Rerun identical binaries in Simple, V8 and Wasmtime. Time validation, compile, instantiate, first call, steady execution and imports individually. [Historical roadmap](https://github.com/ormastes/simple/blob/e8f4020139858be998ef63dba03c068f600e889e/doc/05_design/lib/web/wasm_engine_performance_roadmap.md) · [Executor](https://github.com/ormastes/simple/blob/e8f4020139858be998ef63dba03c068f600e889e/src/lib/nogc_sync_mut/js/wasm/wasm_exec.spl) · [Fast-path spec](https://github.com/ormastes/simple/blob/e8f4020139858be998ef63dba03c068f600e889e/test/01_unit/lib/nogc_sync_mut/js/wasm/wasm_superinst_memory_perf_spec.spl) |

## 4. Design and experiments to match or beat the reference

Use the existing typed HIR/MIR, ExecIR, backend plugins, loader/hotness counters and public application APIs. Put representation, alias, effect, ownership and bounds facts in shared MIR. Put target instruction selection, vector width, calling convention and cost models in the backend. Keep an observable checked fallback for unproven guards. Cache keys must include the target ISA, runtime ABI, compiler/backend identity, GC/nogc profile, layout version, FP mode and proof dependencies. Verify these identities after linking/loading. Collect observations with optional instrumentation and repeat the primary measurement with it off.

| Area / peer to challenge | Proposed design and experiment | Exit evidence |
|---|---|---|
| Native / optimized Clang, Rust and Go | Make length, stride, signedness and ownership available across typed calls. Prove a checked contiguous fast loop, preserve the original checked loop on guard failure. Count allocations, copies and runtime calls per element, and compare linked disassembly. Verify strict FP reduction order first. Introduce a separate explicitly relaxed/vectorized contract. Test dense and generic layouts under the same public API. | A02/A03/A08/A10/A13/A14 first. Safepoints, aliases, mutation, error order and zero-trip semantics match reference execution. Record full task and prepared results. |
| Interpreter / Bun, Python and Java interpreted | Profile time in parse, name resolution, boxing, dispatch and calls. Cache lexically resolved slots, reuse bounded frames, quicken verified bytecode and specialize stable typed loops with generic fallback. Compare source, predecoded ExecIR and tier-locked execution. Register scalar, map, tree and mixed-type traces separately. | Fresh source-to-result, warm dispatch per op, allocations/op, private idle, decoded-bytecode bytes and first function result. Log actual tier and fallback counts. |
| JIT and hot loader / warm Bun and Java C2 | Share call-site counters and specialization metadata. Start with guarded monomorphic sites and bounded polymorphic caches; promote only where estimated remaining calls amortize compile cost. Reuse compiled code under verified ABI/generation identity. Budget compilation CPU, code bytes and simultaneous generations. Add OSR/deopt only after demonstrating correct frame reconstruction. | Warm-up curve, first-result latency, break-even call count, 10-minute p50/p95, cache occupancy and post-reload memory. Run JS Map and object separately from Simple map, with prepared/fresh keys and equivalent output. |
| Compiler / Go build and native linkers | Trace front door through SCV/Git, snapshot, process acquisition, library cache, HIR/MIR, backend, link and first runnable output. Coalesce repeated metadata reads, incrementally freeze accessed inputs, reuse verified libraries across different apps and overlap independent CPU/I/O stages with bounded workers. Compare with/without SCV/Git as attribution only. Record incremental invalidation on public ABI, macro and AOP changes. | No-op, edit-one-file, fresh app/warm libraries, changed dependency and cold bootstrap. Prove library STORE/HIT and output-changing mutations. Publish allocation/IO per stage, disk cache bytes, peak tree memory, compiler size and end-to-end build seconds. |
| SMF loader / system dynamic loader and JVM | Measure open/map, header/ABI validation, relocations by type, first lazy call, first result, hot call, reload and retirement. Keep read-only sections mmap-shareable. Batch relocations by page and target, cache validated metadata, lazily bind cold providers, retire an old image after its last frame/handle. Compare eager and lazy binding over a whole use session. | Correct first call and active-frame reload. Record private dirty pages, relocations, page faults, installed runtime closure, peak dual-generation bytes, hot code and cache size. |
| CPU SIMD and 2D tiles / optimized scalar C, native SIMD and Skia CPU | Sweep scalar/SSE/AVX2/AVX-512 and NEON on physical hosts; test RVV correctness in QEMU until silicon is available. Compare explicit vector and compiler-generated loops. For search, try a discriminating byte pair, count candidates, then switch at measured density or needle length. For raster/stencil, sweep tile sizes and layouts against cache size, stride, edge tails and active dirty area. Bind the chosen kernel once per batch. | Scalar oracle including tails and unaligned/page-boundary cases, exact output or declared tolerance, public dispatcher hit count and both Appendix A corpora. Show cycles/byte, bandwidth, p95, code growth and first dispatch cost. |
| STile GPU / TileLang, CuTe, cuBLAS/Lt | Separate public API, selected provider and pure generated route. Key tuning on device, dtype, shape, alignment, layout and epilogue. Select small-tile and fused kernels by measured crossover. Bound plan-cache bytes, reuse workspace and fuse transfers/epilogues when equivalent. Keep build and upload outside kernel-only timing and inside first-result timing. | Small, irregular and large shapes, edge masks, batches, randomized fractional inputs and reference accumulation. Median and tail GPU events, host wall time, cache cold/hit, first result, peak VRAM, workspace, code/disk cache, H2D/D2H bytes. |
| HTTP server / nginx static, optimized Rust/Actix or Go dynamic and Bun | Measure CRLF/UTF-8/body scan with the existing providers first. Use borrowed spans for validated headers and batch reads/writes; retain backpressure and bounded buffers. Run a separate load generator, fixed arrival rate, keep-alive and TLS/plain lanes. Match response bytes, headers, HTTP version and handshake state. Look for the point where scan speed stops affecting service p99. | At equal correctness, CPU count and p99 SLO, compare sustainable req/s, errors, cycles/request, bytes/connection and RSS/PSS per 1/100/10K connections. Include process-ready, first accepted response and executable/dependency closure. |
| Database / SQLite embedded, PostgreSQL OLTP and DuckDB scans | Separate index lookup, vectorized scan/bitmap, execution, WAL/fsync, checkpoint and recovery. Compare row/chunk layouts, SIMD null masks and selective gathers. Try group commit with bounded wait. Match SQL result, isolation, indexes, file system, dataset, fsync, batch size, concurrency and durability. For analytics, sweep selectivity and NULLs with cold/warm data. | Committed transactions/s and p95/p99 under equal durability, scan rows/s, first connection/query, CPU/private buffer-pool bytes, table/index/WAL/checkpoint disk bytes and recovery time. Verify row contents after crash/reopen. [pgbench reference](https://www.postgresql.org/docs/current/pgbench.html) |
| GUI / native Skia or equivalent OS renderer | Reuse existing retained surfaces. Attribute scene construction, font atlas, draw commands, upload, GPU queue, present and capture. Use dirty-region redraw, pool scratch with a hard byte budget, retain device residency across offscreen composition, release old surfaces after fences. Measure real on-screen present separately from pixel readback. | Same scene, fonts, viewport, DPI and image oracle. Frames p50/p95/p99, missed vsync, input-to-present, first visible frame, CPU/GPU peaks, per-frame growth after stabilization, asset/shader cache and installed bytes. |
| Web rendering / Chromium | Profile parse, DOM/style invalidation, layout, paint, composite and presentation distinctly. Reuse tree/node profiles for dense IDs and compact child lists. Apply subtree dirtiness, selective style/layout and retained raster tiles. Include fresh pages, scrolling and mutations. Fix missing resources, shaping and layout before promoting a faster path. | DOM/layout assertions plus pixels on equal coverage and a declared image tolerance per fixture. Then measure navigation-to-first-content, input-to-next-present, frame tails, renderer tree memory, cache footprint and downloaded/installed bytes. Run eligible full browser workloads such as Speedometer after feature qualification. [Browser workload](https://browserbench.org/Speedometer3.1/) |
| Web JS and SimpleScript / Chromium V8 and Bun | Profile tier entry, object allocation, property access, calls, JS↔DOM bridge and fallback. Add guarded object shapes and bounded polymorphic property caches where semantics permit. Share IR/codegen/hotness where compatible. Keep JS UTF-16 code-unit indexing, lone surrogates and observable property behavior with UTF-8 internal storage plus a lossless exceptional representation. Batch DOM transfers and release cross-runtime handles on navigation/cancellation. | Full parse-to-first result, steady numeric AND object-heavy fixtures, polymorphism, strings/Unicode, DOM events and bridge ownership. Measure useful operations, deopts, cache memory and downloaded bytecode. SS gets independent results and a declared matched workload. |
| WASM / V8 and Wasmtime | Reuse existing decode/superinstruction work. Validate once per compatible module, predecode hot instruction streams and lower typed ops to existing JIT. Hoist memory checks only under proven bounds and invalidate on memory growth. Batch host crossings when observable call ordering permits. Compare scalar/SIMD, cold compile and precompiled deployment separately. | Same bytes, inputs, imported functions, traps and outputs. Report compile/instantiate/first call, warmed kernels, import-call latency, linear memory committed vs reserved, executable cache and module/deployment bytes. [Engine options](https://docs.wasmtime.dev/cli-options.html) |

Preserve the original Appendix B backlog, including libraries and real application workloads such as trees, N-body, async/file I/O, TCP echo, word frequency, terminal formatting and hash pipelines. A lower bound from tuned assembly or vendor libraries is a useful second comparator. Always label the route used by the public API. A downstream binary calling a vendor implementation deserves a deployment result and a separate provenance field.

## 5. Four-axis scorecard and rules for claiming a win

Record a **result per workload × peer × producer × platform × boundary × axis**. The main comparison is against the strongest correct comparable peer measured on the same host and contract; retain all individual peers. Predeclare eligible peers before collecting timings. Use lower-is-better ratios, Simple/peer for latency or bytes and peer/Simple for throughput qualified at the same tail-latency and error SLO. Publish win/match/loss/inconclusive/invalid/missing individually. A single aggregate score cannot close a losing mandatory workload.

| Axis | Primary measurements | Proposed qualification |
|---|---|---|
| Performance | Complete task and prepared kernel p50/p95, throughput at fixed p99/error SLO, time series through warmup and steady state. Instruction count and hardware counters explain changes. | For an individual peer victory the upper 95% paired confidence bound is below 1.00×. For practical parity use a predeclared equivalence band, default 0.95–1.05×, with the 90% interval contained inside it. If materially faster, allow the explicit win test. Keep per-family worst case. |
| Memory | Peak process-tree PSS/private committed, steady after warmup and idle after release, live vs allocator-reserved, stack committed, code cache and device VRAM. Report reserved virtual bytes separately. | Target ≤ 1.10× comparable peer private memory as an interim gate, strict match/beat as above for a parity claim. Require an explained bound or plateau for live bytes after GC/drain/reload; demonstrate the bound over increasing batch counts and enable leak checks. |
| Storage | Executable, loadable image, installed dependency closure, incremental package on a host with named prerequisites, debug/Spy extras, generated files and p50/p95 disk cache. DB adds data/index/WAL and write amplification; GPU adds pipeline/plan cache. | For deterministic byte counts compare directly. Final equivalent closure ≤ 1.05× peer for match and strictly smaller for a size win. Keep stripped/unstripped and static/shared lanes. Include the shared runtime once per deployment and amortized over a stated app count. |
| Startup | Warm-file and cold-page process launch, first useful result, first request/SQL row/UI frame, JIT/SMF first call. Record how page state was obtained. | Compare p50 AND p95 at the same boundary. Lazy initialization must meet the first-use SLO. Maintain the existing 500 ms every-sample warm-library build contract separately. |
| Per-lane eligibility | Qualified manifest, actual tier, checked result, data sizes, equivalent behavior, independent samples, supported platform. | Fail closed on wrong output, expired/stale evidence, unsupported features or engine fallback for a tier claim. Missing counters stay missing. Rank only peers with matching semantics and resource limits. |

**Targets are engineering goals, not release results.** Preserve the December 5 interim thresholds. Native scalar ≤ 1.05× matched C/Rust, dense prepared ≤ 1.15×, native suite ≤ 1.25× geometric mean and ≤ 1.00× Go, warm JIT ≤ 1.00× Bun geometric mean with investigated tails, warm hotspot ≤ 1.15× Java C2, SMF fresh ≤ 0.33× Java. These are milestones on the way to individual parity and cannot substitute for it. For the browser, reach ≤ 2.0× Chromium first on every comparable JS/SS/WASM and rendering family; then target ≤ 1.15× and finally individual match/beat. For servers, GPU and GUI use the peer rule above, with matched correctness, fixed latency/durability, shape and display contracts. For 60 Hz presentation 16.67 ms is a proposed frame budget; publish p95/p99 and missed deadlines separately. Record the tradeoff when one axis improves at another's expense.

Use at least 30 independent paired blocks across multiple sessions on physical reference hosts for qualification wherever practical. For tail SLOs use a long enough run to accumulate tail events and multiple independent run blocks. Record run order, host load, thermal/throttling state, affinity/NUMA, tool versions and clock source. Randomize or alternate within blocks, use paired resampling by block/session, pin benchmark policies before collection, and report raw observations, medians, intervals, misses and errors. The two distributions in Appendix A are short diagnostic experiments on one virtualized machine. Freeze a holdout corpus before tuning selection thresholds. [LLVM vectorization and optimization remarks](https://llvm.org/docs/Vectorizers.html)

## 6. How to keep the results current

Extend the existing SDN peer evidence and performance budgets. Generate the tables and counts from validated receipts on future updates. The scorecard above is the first audited snapshot. The work proposed in this section is an implementation specification for the repository.

1. **Resolve identities and discover cases.** Freeze branch SHA, tag, executable/runtime/provider SHA-256 or repository-approved digest, manifest, stage admission, target ISA, compiler flags, linker, dependency closure, case ID/version, input size/seed and expected result. Resolve the peer binary/version and protocol. Extend the catalog with tiles, services and rendering where necessary via the existing traceability registry. List expected cases before running. A defined case and an executable case have separate counters.
2. **Run through normal entry points.** Execute in an isolated checkout with an explicitly selected release executable. Emit requested and actual producer/tier, backend, provider, fallback reason and observed dispatch counts. Keep direct helper drivers as diagnostic rows. Run peers on the same host, under identical job/memory/device limits. Use a fixed fixture fingerprint and an independent output oracle. Stop the affected lane on wrong output or tier.
3. **Record cost at each boundary.** Add raw sample URI/digest, pair/block index, phase, timer, boundary type, unit, comparator direction and warm state. Attach nullable resource metrics with units, sampling source and scope. Capture startup milestones, peak/private/steady memory, resident and allocated GPU bytes, executable/loadable/installed bytes, cache occupancy and I/O. Record whether tools were missing, intrusive profiling was enabled or an OS counter was unavailable.
4. **Validate and publish atomically.** Validate schema, case coverage, digest, expected output, peer comparability and supported workload before promoting a receipt. Append immutable raw data, update a current index only after a successful validation, and retain negative results and superseded baselines. Deduplicate retry results by run and block identity. A cancelled/failed CI publishes status without replacing the last valid timing. Display both the latest attempted SHA and the latest qualified SHA with age.
5. **Refresh and gate.** PR CI runs correctness, ABI, fallback and structural checks plus a small smoke subset. Physical nightly jobs rerun impacted comparisons and a stable control sample. Weekly and release-candidate jobs run the entire required matrix, second sessions and holdout data. Toolchain, provider, ABI, benchmark-oracle or platform changes invalidate the applicable rows. Recompute Markdown coverage, worst losses and axis deltas from the index. Flag unmeasured required cases prominently and keep optional host-specific capabilities in their own denominator.

| Receipt field group | Minimum contents |
|---|---|
| Identity | Snapshot, producer path/digest/stage/admission, runtime/plugin/ABI hashes, effective tier, guard failures, peer version and flags, host/OS/ISA/GPU/driver |
| Correctness | Case and workload revision, scope (application/component), dataset/hash/size, semantics, warm state, oracle, observed output/digest, launch exit status and fallback |
| Samples | Run/block/order IDs, timestamps, boundaries, units, raw paired values and censoring, sample count, quantiles, CI method, perf-counter availability |
| Resources | Measured process/tree/device scope, peak RSS and private/PSS or OS equivalent, live/reserved, code-cache/disk counts and bytes, first-use/startup times, installed closure and shared assumptions |
| Verdict | Per-axis target and decision, qualifying/diagnostic/invalid/missing status, reason and applicable peer, link to spec/issue/PR and reproducer |

**Existing integration points:** [Peer receipt formatter](https://github.com/ormastes/simple/blob/e8f4020139858be998ef63dba03c068f600e889e/src/lib/common/spec/evidence/format/peer_receipt.spl) · [Peer receipt spec](https://github.com/ormastes/simple/blob/e8f4020139858be998ef63dba03c068f600e889e/test/01_unit/lib/perf/peer_receipt_spec.spl) · [Native suite](https://github.com/ormastes/simple/blob/e8f4020139858be998ef63dba03c068f600e889e/test/05_perf/cross_language_suite/run_suite.shs) · [Peer budgets](https://github.com/ormastes/simple/blob/e8f4020139858be998ef63dba03c068f600e889e/test/05_perf/cross_language_suite/peer_ratio_budgets.sdn) · [Startup budgets](https://github.com/ormastes/simple/blob/e8f4020139858be998ef63dba03c068f600e889e/test/05_perf/startup/budgets.sdn) · [GUI budgets](https://github.com/ormastes/simple/blob/e8f4020139858be998ef63dba03c068f600e889e/test/05_perf/gui/gpu_offload_perf_budgets.sdn) · [Script/Bun runner](https://github.com/ormastes/simple/blob/e8f4020139858be998ef63dba03c068f600e889e/scripts/perf/interp_jit/profile-interpreter-jit-vs-bun-python.shs)

## 7. Delivery order and acceptance

| Order | Engineering owner and implementation | Acceptance before promoting the result |
|---|---|---|
| 1. Restore the reference compiler | Bootstrap and driver owners. Resolve the CLI/version contract and full CLI timeout, rebuild matched compiler/runtime, capture digests and run normal app builds. Integrate A16 raw/tagged adapter tests into ordinary AOT/JIT/SMF. | Successful ladder + self-host smoke, 36/36 A16 controls through normal entry points, and A01–A16 fresh peer checksums on the admitted producer. A retained executable or helper relink can unblock investigation only. |
| 2. Close the measurement gaps | Performance runner and evidence owners. Fix Fibonacci and version contracts, wire the remaining catalog entries incrementally, define service/device cases, and implement per-axis coverage and artifact identity. | Machine-discovered eligible/executable/run/correct/peer-comparable/current-release counts. A warm fallback cannot enter the JIT column. Report every required missing row, raw sample and resource counter. |
| 3. Fix the largest measured native costs | Shared MIR, backend and runtime owners. Start with A02/A03/A10/A13 and long-run N-body/trees. Track post-link helpers, bytes copied, float boxes and guards. A/B one change at a time and try a holdout input. | Correct release-to-release and current C/Rust/Go comparison, paired time and memory results, worst-family row and active optimization evidence. Recheck A01/A15 scalar controls and build/footprint. |
| 4. Reduce build, startup, loader and ownership costs | Driver, loader, linker and allocator owners. Restore genuine warm-library reuse, limit concurrent generations, split lazy providers, measure same-object link layout, share clean mapped pages and bound cache eviction. | Fresh build under the existing contract with repeated independent app inputs, cold/hot first use, 1/10/100 worker memory, code and cache storage, reload with active frames. Publish before/after for the +23% RSS and +30% median cache cases. |
| 5. Bring optimized paths into the applications | Interpreter/JIT, web engine, HTTP/DB, rendering and tile owners. Verify actual public dispatch, profile object fallback, fix search selectivity, choose tiles by crossover, cap scratch, improve durable writes and close Chrome fixture quality gaps. Frontend and service teams can proceed in parallel after fixture contracts are fixed. | Same-input outputs, per-case actual backend/tier, first-result and warm/tail metrics. HTTP/DB show full public request/transaction waveforms; GPU/GUI show resident and complete end-to-end paths. |
| 6. Release and continually refresh | Release/performance owners. Use native Linux x86-64 and ARM64, Windows x86-64 (MSVC/MinGW where supported), macOS ARM64, physical GPU/device peers and declared BSD/SimpleOS/bare-metal lanes. Use QEMU for portable ISA/ABI correctness and physical hosts for performance claims. | All mandatory axis receipts current for each advertised comparison, no invalid correctness or unexplained major regression. Record the best proven target-specific setting plus fallback. Publish independently verified wins, open losses and unavailable peers. |

### Acceptance cases to add to existing SSpec

- **Producer and runner identity.** A wrong version, exit-zero wrong sum, unsupported tier or mismatched Fibonacci input yields an invalid row. An older valid row remains visible with its original commit. A repeated run cannot inflate case coverage.
- **Dense and strict arithmetic.** Random lengths including zero, extrema, overlapping slices, callback mutation and thread safepoints preserve reference behavior. Strict FP retains accumulation order and specified special-value behavior. Only an explicitly enabled relaxed lane may use permitted reassociation.
- **Ownership and reload.** Repeated float overwrites, nested arrays, optional trees, escaped closures, cancelled tasks and live frames across loader swap return to the verified post-drain byte bound. Stale generations are rejected. Cache eviction handles an in-flight reader and interrupted writer.
- **Search and tile boundaries.** Verify both appendix corpora plus misses, near-tail mismatches, short/unaligned buffers, masked vector tails and page boundaries. For GPU compare small, irregular and large fractional inputs with the declared tolerance, strides, epilogue, CPU reference, device identity and absence of unintended fallback.
- **HTTP, database and rendering.** Verify identical bytes/status, partial frames and backpressure at load. Check rows after crash recovery under matched fsync/isolation. UI and browser runs must produce the expected DOM/layout, visible assets, pixel agreement and frame sequence while preventing unbounded post-warmup memory growth.
- **JS, SS and WASM.** Exercise object shape changes, prototype/accessor side effects, JS code-unit indexing, DOM lifetime after navigation, WASM trap/order and memory growth. Compare full outputs and errors at each tier. Record actual fallback and separately bound bridge/cache residency.
- **Statistical and storage gates.** Include fixture variants where p50 improves but p95, memory or closure size deteriorates. Assert that the individual verdicts survive aggregation. Unsupported counters remain null with a reason. New source, changed compiler or harness invalidates current qualification.

Keep the original goals of 95% branch coverage in changed proof/lowering helpers and 85% in applicable integration targets. Use differential interpreter/JIT/AOT/SMF checks, sanitizer/allocator runs and existing Lean/TLA+ integration for proof, handle lifetime and generation-state invariants.

**First acceptance milestone.** Produce one admitted Linux compiler/runtime pair, run all 16 native families including the 36 A16 controls, then publish paired A02 and A13 results against C/Rust with startup, private peak and installed bytes. In parallel the application team can rerun the two search inputs through the public dispatcher, take one HTTP request through the real server, and profile a durable write transaction from API entry through fsync. These runs distinguish what the next release can claim from what a local kernel can achieve.

## Appendix A. Reproduce the fresh x86-64 substring-search results

### Scope and source identity

This probe uses the C implementation of the Simple vector provider from release commit `e8f4020139858be998ef63dba03c068f600e889e`. GCC selected its AVX-512BW source branch. The harness called the kernel directly with the `SIMPLE_VECTOR_TEXT_FIND` operation. The comparator was the system glibc `memmem` implementation. Both searched the same already initialized 1 MiB buffer for the same 16-byte needle. Every call verified the expected byte offset of 1,048,560. This isolates search throughput from UTF-8 validation, provider admission, VM dispatch and network I/O.

| Source path relative to repository root | Git blob |
|---|---|
| `src/runtime/providers/vector/text_level_kernels.c` | `3e6c2ff0bfa0ba10e5e84e65059cb8153f57443d` |
| `src/runtime/providers/vector/text_kernel_private.h` | `5f353ee3e3e34eb702f667ab47b525949b48304b` |
| `src/runtime/simple_vector_kernel_abi_v1.h` | `16cdc784586ef653807702ed8b0e55effca91072` |

The host exposed a virtualized AMD EPYC 9V74, Linux 6.18.64, Debian GCC 14.2.0-19 and glibc 2.41. CPU 1 was pinned from an allowed set of 0–8. The frequency governor, co-tenancy and hardware counters were unmeasured. Two warmup rounds preceded 31 alternating-order fresh-process rounds per corpus. Each process initialized one buffer and repeatedly searched it. All workloads used warm files. Data preparation and output checks outside the loop are included in the external process time. The per-call offset check and checksum addition are inside the kernel timing window in both lanes.

### Exact source and build commands

From the repository root at the audited commit, save the following as `bench.c`. This is the driver used to produce the reported digest.

```c
#define _GNU_SOURCE
#include "src/runtime/providers/vector/text_kernel_private.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <stdint.h>
#define N 1048576
#define REP 96
static uint64_t ns(void){struct timespec t;clock_gettime(CLOCK_MONOTONIC_RAW,&t);return (uint64_t)t.tv_sec*1000000000ull+t.tv_nsec;}
int main(int argc,char**argv){
 if(argc!=2) return 2;
 if(!strcmp(argv[1],"noop")) return 0;
 int simple=!strcmp(argv[1],"simple");
 unsigned char* h=malloc(N);
 if(!h) return 3;
 const unsigned char needle[]="needle-at-end-xy";
 memset(h,'a',N); memcpy(h+N-16,needle,16);
 int64_t sum=0; uint64_t start=ns();
 for(int i=0;i<REP;i++){
   __asm__ volatile("":::"memory");
   int64_t found;
   if(simple){
     if(simple_text_kernel(SIMPLE_VECTOR_TEXT_FIND,h,N,needle,16,NULL,&found)) return 4;
   } else {
     const unsigned char *ptr=memmem(h,N,needle,16);
     found=ptr?ptr-h:-1;
   }
   if(found!=N-16) return 5;
   sum+=found;
 }
 uint64_t elapsed=ns()-start;
 FILE* f=fopen("/proc/self/status","r");long hw=-1;char line[256];if(f){while(fgets(line,sizeof line,f)) if(sscanf(line,"VmHWM: %ld kB",&hw)==1)break;fclose(f);}
 printf("%llu %lld %ld\n",(unsigned long long)elapsed,(long long)sum,hw);
 free(h);return 0;
}
```

On an x86-64-v4-capable Linux host, build both cohorts. The collision variant changes only the needle and calls per batch.

```sh
gcc -O3 -march=x86-64-v4 -ffunction-sections -fdata-sections -Wl,--gc-sections -o bench bench.c src/runtime/providers/vector/text_level_kernels.c
sed -e 's/#define REP 96/#define REP 8/' -e 's/needle-at-end-xy/aaaaaaaaaaaaaaxa/' bench.c > collision.c
gcc -O3 -march=x86-64-v4 -ffunction-sections -fdata-sections -Wl,--gc-sections -o collision collision.c src/runtime/providers/vector/text_level_kernels.c
sha256sum bench collision
```

Save the runner as `run_search_profile.py` next to the executables. Use the machine's available core in place of 1 when needed and record the change.

```python
import json
import os
import statistics
import subprocess
import time

os.sched_setaffinity(0, {1})
for executable, repetitions in (("./bench", 96), ("./collision", 8)):
    rows = {mode: [] for mode in ("simple", "libc", "noop")}
    for block in range(33):
        order = ("simple", "libc", "noop") if block % 2 == 0 else ("libc", "simple", "noop")
        for mode in order:
            start = time.perf_counter_ns()
            result = subprocess.run([executable, mode], capture_output=True, check=True)
            total_ms = (time.perf_counter_ns() - start) / 1e6
            if block < 2:
                continue
            values = result.stdout.split()
            if mode == "noop":
                rows[mode].append({"process_ms": total_ms})
                continue
            elapsed_ns, checksum, hwm_kib = map(int, values)
            assert checksum == repetitions * (1048576 - 16)
            rows[mode].append({
                "microseconds_per_scan": elapsed_ns / repetitions / 1000,
                "process_ms": total_ms, "checksum": checksum, "vmhwm_kib": hwm_kib
            })
    ratios = [a["microseconds_per_scan"] / b["microseconds_per_scan"]
              for a, b in zip(rows["simple"], rows["libc"])]
    print(executable, "median paired time ratio", statistics.median(ratios))
    with open(executable + ".profile.json", "w") as output:
        json.dump(rows, output)
```

### Search results and resource boundaries

| Corpus | Searches/process | Simple p50 / p95, µs per scan | glibc p50 / p95, µs per scan | Paired median time ratio | End-to-end p50 ms, Simple / glibc | Median VmHWM KiB, Simple / glibc |
|---|---:|---:|---:|---:|---:|---:|
| Distinctive ends, `needle-at-end-xy` | 96 | 20.47 / 25.10 | 45.09 / 53.79 | **0.458** | 3.063 / 5.447 | 1,652 / 1,656 |
| Repeated candidate ends, `aaaaaaaaaaaaaaxa` | 8 | 6,084.57 / 8,085.01 | 2,536.43 / 3,857.19 | **2.459** | 51.229 / 21.866 | 1,656 / 1,656 |

Each timing sample is a batch mean. The table's p95 is nearest rank 30 of 31 such samples. The small sample and single host support a diagnostic comparison. The end-to-end values include process startup, allocation, initialization, the full batch, and collection of the result. The differing batch sizes make whole-process times comparable **within** each corpus. VmHWM is kernel-reported peak resident memory of each C harness process with its one input buffer. At this scale a few KiB can reflect measurement granularity.

Both code paths share a single ELF per corpus. Its unstripped file lengths were 20,632 and 20,640 bytes respectively. The file digests were `ad13ae56d59cfa2543daaef6b21daff93eb546e52de9624d8324b598ea3f07f7` and `8cd06e13bec2eebcfc917db88f983bb9d6101deab79266b6972ca5a654a1381e`. Both depend on the host C library. Fresh-process warm-file noop p50/p95 was 0.756/1.066 ms for the first binary and 0.943/1.751 ms for the second. These values measure external subprocess launch through harness exit. The actual Simple application, wire-provider dispatch, private memory, and deployed runtime closure have independent qualification rows.

### Raw paired timing blocks

Rounded µs/scan. Columns within each pair are Simple then glibc. Even-numbered blocks ran glibc first. Rows from different corpora come from separate sessions.

| Block | Distinctive Simple | Distinctive glibc | Repetitive Simple | Repetitive glibc |
|---:|---:|---:|---:|---:|
| 1 | 20.228 | 41.994 | 6457.882 | 2625.705 |
| 2 | 18.337 | 46.794 | 6678.687 | 2536.427 |
| 3 | 23.537 | 44.651 | 5325.412 | 3511.038 |
| 4 | 21.927 | 44.606 | 5707.793 | 3527.559 |
| 5 | 22.128 | 43.494 | 6342.175 | 2220.091 |
| 6 | 21.422 | 44.767 | 5684.254 | 2378.509 |
| 7 | 19.944 | 48.493 | 5735.564 | 2820.272 |
| 8 | 20.220 | 44.595 | 6236.814 | 2840.289 |
| 9 | 19.513 | 45.904 | 6507.641 | 2533.078 |
| 10 | 22.945 | 43.181 | 6925.915 | 2517.410 |
| 11 | 18.662 | 45.085 | 6146.398 | 2814.900 |
| 12 | 20.276 | 50.960 | 5854.170 | 2390.453 |
| 13 | 18.486 | 55.972 | 6083.751 | 2163.505 |
| 14 | 21.931 | 47.690 | 5833.697 | 2258.022 |
| 15 | 19.759 | 46.414 | 7473.178 | 3731.515 |
| 16 | 18.473 | 45.290 | 5982.949 | 2518.250 |
| 17 | 20.879 | 46.120 | 6027.142 | 2340.812 |
| 18 | 19.419 | 53.794 | 6080.819 | 2132.665 |
| 19 | 17.857 | 46.070 | 6546.377 | 2290.349 |
| 20 | 20.505 | 50.128 | 5903.029 | 4617.253 |
| 21 | 25.096 | 43.065 | 5964.768 | 2372.549 |
| 22 | 22.197 | 46.149 | 5956.716 | 2231.165 |
| 23 | 21.477 | 43.707 | 5926.170 | 2762.478 |
| 24 | 20.645 | 42.297 | 8289.893 | 2635.276 |
| 25 | 20.264 | 44.867 | 7593.677 | 3857.192 |
| 26 | 18.000 | 45.617 | 7663.038 | 3597.195 |
| 27 | 20.467 | 44.671 | 6171.851 | 2481.102 |
| 28 | 19.295 | 41.204 | 5980.117 | 2323.839 |
| 29 | 22.275 | 45.853 | 6374.943 | 2889.286 |
| 30 | 48.791 | 45.027 | 6084.570 | 2663.269 |
| 31 | 22.845 | 41.986 | 8085.014 | 2877.010 |

---

## Appendix B. December 5 baseline and original acceptance contract

The following is the original proposal as of December 5. Its measurements, open work and moving-branch links are historical. Sections 1–7 above give the December 7 status and supersede its next-step list.

**Simple — Native, interpreter, JIT and loader performance optimization**

**Consolidated research, architecture, design, implementation and acceptance plan**  
Date: 2026-12-05 (KST) | Target: ormastes/simple, release/1.0.0 | Status: engineering proposal

### 1. Objective and evidence boundary

Reach C/Rust-class scalar and dense-collection performance, outperform Go on equivalent native workloads, match or beat Bun on script execution, and compete with warmed Java HotSpot on sustained workloads. Reduce executable deployment size, startup latency, and private resident memory independently. Preserve Simple's checked semantics, GC/nogc profiles, value semantics, container/pointer profile selection, instrumentation and cross-platform operation.

The numbers below are repository-reported results, not new runs. Distinguish historical RC71/72, seed Rust compiler/runtime, retained P1, P3B, Capsule, and admitted current Phase 3/4. Never transfer a speed claim across those producer identities without rerunning. No source modifications or release qualification were performed for this document.

### 2. Baselines

#### 2.1 December 5 Windows script optimization (PR #14231)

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

#### 2.2 December 3 native mixed kernel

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

#### 2.3 SMF loader

ARM64 December 3, 250 interleaved rounds: original seed SMF 71.69 ms median; huge pages disabled 17.26 ms; Java 21 88.57 ms; Java 8 138.90 ms. Paired median speedups with huge pages off: 4.53x and 7.25x respectively. The measured seed loader and pure-Simple mmap loader are separate implementation paths. Require current admitted loader measurements, including startup, first call, relocation, hot calls and reload.

#### 2.4 December 5 diagnostics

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

### 3. Per-algorithm diagnosis and implementation actions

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

### 4. Array and dict JIT design

PR #14231 already introduces tagged-int and typed push inlining, closure devirtualization/inlining, string builder pattern lowering, sharded heap metadata reads, capacity masking and unwatched dictionary registry lock avoidance. Avoid duplicating these in the self-hosted path; inventory and port missing equivalent semantics.

Standard array fixture generates an LCG value, pushes into an empty array, then sums. Split into: arithmetic-only, reserved append, growing append, prepared read/reduction, random read, overwrite, copy and destruction. Stress case metadata must name actual distinct elements, construction timing and engine tier. Standard dict fixture has 2,000 updates and 250 distinct formatted keys, then lookups with temporary KvPair. Bun uses Object.create(null); add both JS Map and object lanes, integer and string keys, prepared and fresh keys, distinct and repeated keys, hit/miss, delete/reinsert, load-factor sweeps, iteration, pre-reserved/growth, concurrent readers and writers where allowed.

Design:
- Preserve generic tagged arrays for heterogeneous or representation-observable values. Support dense u8/i8/u16/i16/u32/i32/u64/i64/f32/f64/bool and fixed arrays under explicit representation contracts. Packed bool bitsets remain an explicitly distinct choice.
- Place length, capacity, stride and layout facts in MIR. Propagate through typed calls, aliases, returns and monomorphized generic code. A function call or mutation invalidates facts unless effects prove otherwise.
- Hoist receiver/type/length and bounds guards to loop preheader only if dominance, nontrapping execution, lifetime, effects and range prove legality. Zero-trip loops must preserve original exceptions and evaluation order. Guarded fast path plus checked original loop when proof is incomplete. Never disable checks globally.
- Reserve capacity when count is proved; use typed push and bulk initialized storage. Raw uninitialized reservation must not expose unreadinitialized slots. Handle overflow, length limits, allocation failure and negative repeat behavior.
- Inline direct typed loads/stores; remove repeated boxing, array header calls, safepoint queries and length calls only under valid proofs. Preserve worker safepoint obligations and mutation snapshot semantics.
- Dict entry/update: compute hash and locate slot once, with lifetime-bounded entry semantics; do not retain slot pointers across resize, reentrant callback or concurrent mutation. Optimize fused update only when evaluation order and effects permit. Borrow immutable text keys and cache hashes only with valid identity/content lifetime.
- Benchmark existing table against grouped control-byte probing, open addressing, Robin Hood and Swiss-style alternatives with measured memory/probe distributions. Select per existing container profile rather than imposing a global implementation. Preserve equality/hash contracts and iteration semantics, adversarial collision handling, and deterministic modes.

### 5. Runtime representation and memory ownership

Separate raw scalar values, dense typed arrays, tagged dynamic values, and reference/value aggregates. Ensure ABI descriptors explicitly encode widths, signedness, layout, ownership and version. Reuse existing pointer/container profiles (embedded, array/index, pool/group-ID, hash-backed) and do not introduce an incompatible pointer model. Generation-tagged handles remain checked where stale handles are possible.

For locally confined value aggregates: scalar replacement, stack promotion, last-use move, borrow of unchanged values, and small fixed arrays. Escape analysis must cover calls, closures, return, storage into containers, async suspension, FFI, dynamic dispatch and instrumentation. For trees: compare reference class GC mode, deterministic ownership where permitted, pool/index and arena lifetime. Preserve identity and alias semantics, and never free shared nodes prematurely. Audit Option/Result representation and tag/niche eligibility. Apply recent native struct, generic-copy and array-drop fixes consistently to pure-Simple, seed and all backend modes; MIR-level tests alone do not qualify runtime lifetimes.

Track allocation count, bytes allocated/freed, retained capacity, peak live bytes, allocator reserved bytes, object types, large allocations and per-batch residual live bytes. Long-run tests must exercise returns, exceptions, cancellation, hot replacement and GC/nogc modes. Explicitly test float overwrite and nested aggregate destruction.

### 6. Native binary size, startup and resident memory

Dec 3 ARM64 stripped Clang O3 lld 6.4 KB, Simple P3B O3 lld 33.6 KB (5.25x C), Rust O3 no-LTO lld 309.1 KB (Simple ~11% of Rust). RSS respectively 2908, 5376 and 3696 KiB (Simple 1.85x C, 1.45x Rust). Simple dev/O3 debug without XRay 49.6 KB vs 398.0 KB with XRay, identical 5376 KiB measured RSS. GNU ld output ~66 KB vs lld ~34 KB; section/segment layout matters. Windows Clang 13 KiB/5648 KiB RSS; Simple 62 KiB/8260 KiB; Rust 263 KiB/5812 KiB. These mixed-workload peak measurements do not attribute byte-level causes.

#### Binary audit
- Compare empty main, hello, argv-print, arithmetic-only, array-only, dict-only, text/file, tiny TUI/GUI builds at identical optimization, target and link model. Report file size, loadable segment bytes, dynamic dependency closure and static code size separately.
- llvm-size/llvm-readobj/linker map: attribute code, rodata, data, BSS, TLS, unwind, relocations, metadata, padding and retained runtime symbols. Compare Spy off/on and debug off/on factorially. Inspect why symbols are rooted before removal.
- Measure section GC, archive granularity, function/data sections, identical code folding when semantics permit, ThinLTO, static core plus lazy shared providers, platform-specific alignment. Preserve required unwind/ABI metadata and instrumentation behavior. Release uses target-native capable linker; for LLVM ThinLTO verify actual lld/native support. Dev/debug can use verified Simple linker per existing policy.

#### RSS audit
- Direct launch controller samples at entry, before allocation, after initialization/touch, after kernel, after release and after idle. Record allocator live/reserved, stack, heap, code cache, shared/file-backed/private dirty and peak.
- Linux smaps/smaps_rollup PSS/private bytes plus rusage peak; Windows working set/private committed and mapping inventory; macOS physical footprint and resident mapping data; BSD available equivalent; SimpleOS/embedded image bytes, high-water heap/stack and mapped pages. Do not compare unavailable counters as zero.
- Measure 1/10/100 idle workers and active workers, shared dynlib/code mappings, allocator arenas, thread/fiber stack reservation vs committed bytes, lazy initialization and huge pages policy.
- Identify largest retained runtime feature owners before pruning. Lazy initialization of optional registries, thread pools, GC, tracing and libraries must preserve first-use latency and correctness. Compare aggregate memory and cold/warm latency; avoid moving cost invisibly into the first user request.

### 7. Shared compiler architecture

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

#### Hotspot and Java comparison
Reuse current counters, tier promotion and cache infrastructure. Fast interpreter -> Cranelift baseline -> optional LLVM optimizing tier, shared by JIT and SMF. Measure compilation budget, code cache footprint, profiling overhead, guard failures, first-call and steady throughput. Start with static type/locality specialization. Introduce speculative devirtualization, OSR and deoptimization only with verified state reconstruction, safe points and version ownership. Keep dynamic code replacement atomic and existing Spy/debug compatibility. Benchmark against warmed Java 21 C2 and current Java LTS, warmed Bun and native C/Rust/Go in the same persistent process timing boundary. Include cold process and warmup curves separately.

### 8. Additional benchmark registry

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

### 9. Measurement procedure and regression enforcement

1. Resolve current release commit, actual compiler binary digest, stage admission, runtime ABI/artifact identity and backend/profile/tool invocations. Verify optimization level via emitted code and remarks.
2. Reproduce old and current same-host baselines. Pin CPU where supported, record frequency/governor, host load, tool versions, input seed, cache state, NUMA and memory limits.
3. Separate process startup, setup, kernel, teardown and complete task. Use direct process timer and in-process monotonic timer; no shell startup in kernel measurements.
4. Compare same algorithm, widths, overflow, float mode, encoding, ownership and output. Maintain distinct idiomatic-library comparisons if implementations differ. Verify checksums independently, use runtime inputs and extra seeds to prevent dead-code elimination. Keep failures/unavailable/fallback explicit.
5. Use randomized/interleaved paired runs, >=30 independent process blocks for qualification where practical, multiple sessions, report median, p95, confidence intervals and raw series. For JIT log in-process warmup/tier changes; for memory include release and idle time.
6. Collect CPU instructions, cycles, branch misses, cache misses, allocator calls, bytes copied, runtime-call counts, syscalls, IR/disassembly and optimization remarks. Linux perf, Windows ETW, macOS Instruments or platform equivalent. Profile separately from primary timing to avoid measurement distortion.
7. Change one mechanism at a time, A/B against same artifact lineage, verify correctness and retain both before/after receipts. Combine winners and rerun full tests to detect interactions. Record negative experiments as well.
8. Use existing SDN peer receipt gates, budget files and performance suites. CI fast lane runs correctness and stable microbench/structural checks; dedicated performance hosts run full peer matrix; SCV checks new evidence coverage incrementally without burdening normal build. Gate on statistically meaningful recurrent regressions, not noisy single samples.

Receipt fields: commit, compiler/runtime digests, admission, target, profile, backend, actual tier/fallback, optimization flags, linker, feature profile, seed, input size, boundary, checksum/oracle, raw samples, process RSS/PSS, live bytes, compilation phases, code size, CPU/environment, pass remarks and linked test/requirement IDs.

### 10. Implementation phases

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

### 11. SSpec acceptance and correctness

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

### 12. Proposed targets and non-regression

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

### 13. Sources and next implementation scope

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
