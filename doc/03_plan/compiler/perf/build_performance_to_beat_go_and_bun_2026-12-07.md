# Simple — build performance to beat Go and Bun
**Implementation, architecture, profiling and acceptance plan · 2026-12-07 KST**  
Target: ormastes/simple, release/1.0.0. Audit reference [df3c02f05a6c](https://github.com/ormastes/simple/commit/df3c02f05a6cc3d7dd1dae8d8d18047c863e7c7e). This is an engineering plan. Numbers are historical repository receipts from named cohorts; no new compiler runs were performed for this plan.

## 1. Objectives

- Beat Go on native application compilation, incremental edits and large builds; meet the existing every-sample 500 ms fresh-Hello/warm-runtime contract first.
- Beat Bun on equivalent script preparation/bundling, launch-to-first-result, standalone executable production and full web application development/build/startup. Compare equivalent outputs separately; a JS bundle and a native executable have different contracts.
- Support both direct compiler and full build runner. Make the direct path fast for small jobs, and make runner overhead negligible for warm jobs. Preserve a usable runner for large, parallel and distributed workloads.
- Make warm incremental lockless SCV admission approach zero overhead by reusing verified generations and tracking actual dependencies. Preserve working-tree correctness, source authority, negative lookups and atomic publication.
- Prebuild ordinary libraries as reusable native archives/shared libraries and semantic interfaces, as in conventional compiled languages. Normal application builds compile application code and necessary specializations only.
- Saturate useful CPU and file I/O independently on large jobs using bounded async pipelines. Avoid overparallelizing small tasks.
- Retain optional optimization strategies even when disabled for the default: select by measured crossover, target and compatible profile.

## 2. Measured baseline and root causes

| Cohort | Simple | Peer / control | Interpretation |
|---|---:|---:|---|
| WSL tracked fresh Hello, warm runtime | 14.430 s | Go 0.517 s | 27.9×; 54 runtime objects retained |
| WSL exact repeat | 4.384 s | Go 0.366 s | 12× despite cache |
| Same earlier fresh cohort, worker interval | 2.733 s | — | Includes 0.282 s link; non-link interval ~2.451 s |
| Outside worker | 11.697 s | — | 81.1% of total; includes unassigned overhead |
| Separate unchanged traced build | 4.73 s | — | Admission 2.25 s; receipt 0.89 s; restore 2.3 ms; ~1.59 s unattributed |
| Admission subinterval | 1.06 s Git; 0.68 s hash/decode | — | Included in 2.25 s; avoid double counting |
| Prepared immutable view build | 5.011 s | Go 0.294 s | 17× even after capture |
| Capture + build | 8.064 s | Go 3.398 s | 2.37× under same capture procedure |
| 30-pair combined candidate | 4.258 s fresh / 1.498 s repeat | Simple control 4.763 / 1.659 s | Provisional rung-1, paired improvements |
| Go instrumented child actions | — | compile 20.945 ms, link 176.262 ms | Separate diagnostic; compile action differs from full Simple worker |
| ARM64 populated caches, algorithm fixture | Capsule LLVM/LLD 1.123 s; P3B LLVM/mold 14.726 s | Go 0.223 s | Investigate producer/profile and work counts |
| Bun build/bundle/compile | unavailable | unavailable | Establish current same-host baseline |

Historical per-file worker comparison (three WSL pairs, provisional producer, same warm runtime setup):

| Workload | Default pool | SIMPLE_FILE_WORKERS=0 | Speedup of opt-out |
|---|---:|---:|---:|
| Fresh Hello median | 39.31 s | 15.15 s | 2.59× |
| Exact repeat median | 40.78 s | 4.15 s | 9.83× |
| Two-module traced repeat successful execs | 94 | 9 | 10.4× fewer |
| Compiler image launches | 16 | 1 | 16× fewer |

The historical default rebuilt and relinked repeats. Opt-out restored exact artifacts. This is evidence about per-file workers, distinct from the full buildrunner toggle. A matched full-runner/direct comparison remains an open experiment.

The SCC scheduler component improved 5,351.116 → 5.760 ms on a 120-package seed interpreter fixture. That is a 929× component speedup; integration and qualified build gains remain unmeasured. Stage 4 standalone check in that Windows report timed out during a cold SCV scan. The compiler worker includes more than compiler transforms; isolate initialization, dependency resolution, semantic processing, backend and I/O before assigning cause.

## 3. Existing plans: implementation audit and unfinished work

Status definitions: implemented = source/design or reported tests establish mechanism; partial = some routes or diagnostic receipts; open = no full acceptance evidence found. These are not percentages of implementation completeness.

| Mechanism | Evidence/status | Work to close |
|---|---|---|
| Lockless SCV refresh | Implemented November 4; immutable staged publication, no refresh/publication lock | Runtime stress through admitted producer; near-zero warm replay, concurrent publication and GC |
| Incremental source authority | Implemented generation-scoped reader/cache and closure projection | Reuse generation and witnesses across all worker, HIR, receipt and publication owners; trace large unrelated tree |
| SCV/Git cost reduction | Partial; Git processes and hash/decode repeated in measurements | Incremental changed-path capture, commit-only workflow, explicit prepared snapshot, watcher reconciliation |
| Runtime cache | Verified 54 retained objects in earlier cohort | Remove redundant hashing/format scans on trusted immutable cache; preserve admission |
| Imported-library parse CAS | Existing implementation, acceptance TODO | STORE/HIT across distinct apps; mutation invalidates; actual semantic and object reuse required additionally |
| Prebuilt libraries, normal app | Partial, existing Carbon library build script | Prove no library parsing/HIR/MIR/emission for unchanged ordinary libraries; resolve artifacts from normal entry point |
| Compiler self-host libraries | Planned library-based Phase 3/4 instead of shard dependency duplication | Fix ordinary release qualification; build with libraries and prove actual reuse |
| Incremental HIR/MIR, native worker I/O | Existing interfaces/single-flight; incomplete end-to-end scope | Key semantic and body-sensitive artifacts; deduplicate work and avoid serialization inside process |
| Macro/AOP TLDR | Existing summaries; complete applicability/invalidation unqualified | Negative matches, new declarations, expanded input/output and generic dependencies; avoid whole-repo passes |
| SCC scheduling | Indexed Tarjan implementation, component evidence | Reach normal build path and measure on large dependency graph |
| Small compile direct dispatch | Candidate demonstrated, defaults need qualification | Auto route after cache lookup, no worker start for exact hits; preserve explicit settings |
| Full build runner | Exists, uses shared task runner | Matched enabled/disabled timing; persistent pool, journal and queue measurement |
| Fully pipelined async compiler | Planned, individual facilities exist | Measure overlapping independent read/parse/type/IR/emit; bounded resources |
| Linker | Existing Simple and native routes; link replay available | Measure identical objects across linkers; dev/release/debug policy and cache link recipe |
| Phase timing and receipt | Partial counters/SDN and profiling harness | One correlated invocation clock, actual action counts, complete resource metrics |
| Bun comparisons | No matched current build receipts | Install pinned peer on dedicated benchmark hosts, measure bundling/standalone/script/full-app dev routes |

## 4. Architecture: default prebuilt libraries

Normal installation includes target-specific release/dev libraries. A prebuilt library is a package of compatible artifacts, with a versioned manifest, typed public interface, indexed exports, necessary macro/AOP/inline/generic metadata, and native archive or shared library. Use existing Carbon packs and package manager; no independent cache system. SMF-compatible artifacts and script predecoded representations belong to their own execution profiles.

```mermaid
flowchart TD
    A[Library build or package install] --> B[Verified artifact manifest]
    B --> C[Public semantic interface]
    D --> H[Linker]
    B --> D[Native archive or shared library]
    E[Application source] --> F[Incremental compiler]
    C --> F
    F --> G[Application objects]
    G --> H
    H --> I[Runnable application]
```

- Library publishing produces artifacts once per target, ABI, semantic mode, optimization profile and compiler/runtime compatibility. Expose a package-level dependency index and the subset of generic/inline bodies required by consumers. Use existing static/dynamic deployment options. Dynamic libraries incur first-load overhead that must be counted.
- Resolve the library interface by manifest and immutable ID; map compact metadata read-only; search the requested exports. Never force private source parsing on a normal warm app when the manifest is usable.
- Distinguish parse CAS from semantic cache, specialized MIR, object/archive, final executable and runtime package cache. A parse HIT does not establish an object HIT.
- Cache a specialization by type/layout/effect facts, body and generic arguments. Do not invalidate unrelated users on private body changes except consumers of inlined/generic/constant/macro/aspect facts.
- Default standard libraries and stable external packages are prebuilt. Source libraries first built on demand get the same artifact package; later apps reuse it. Debug/Spy and release variants have explicit compatibility keys. Preserve all observable checked semantics.
- Phase 3/4 bootstrap: form dependency SCCs, build compiler libraries once per stage/ABI/profile, share read-only metadata and archive across workers; link required host frontend/backend only. Stage changes invalidate incompatible artifacts. Build tools as downstream consumers instead of repeating compiler closure work.
- Verify library reuse using two distinct projects plus library mutation, with new final object/output each time. Record library parsed/typed/lowered/emitted counts = 0 on warm unchanged imports, object and archive digest matches, and actual linked symbols. Change public signatures, private bodies, generic/inline bodies, macros/AOP, target and flags. Validate output against clean rebuild.

## 5. SCV: incremental lockless cost approaching zero

Maintain the existing authority and lockless publication model. Near-zero means measured foreground overhead on a warm unchanged selected closure, never a claim that verifying changed data or an unknown generation costs nothing.

| Source mode | Behavior | Goal |
|---|---|---|
| Working tree, normal incremental | Monitored generation + dirty paths + dependency witnesses; reconcile missed events | 0–5 ms warm SCV p50, ≤20 ms p95 tiny closure |
| Prepared immutable generation | Already admitted snapshot, share process-local reader | ≤1 ms warm admission; time initial capture separately |
| Commit-only | User-selected commit/tree identity, immutable content, no dirty working-tree semantics | ≤5 ms after materialization; include checkout/capture in separate full-task lane |
| Full refresh | Cold inventory or watcher loss/reconciliation | Scale with actual relevant source; report bytes and wall time |
| Diagnostic component | Inject preverified immutable input into compiler | Isolate frontend/backend; label scope |

Implementation checklist:

- [ ] One admitted generation handle across coordinator, compiler, task runner and receipts. Map/read metadata once; store normalized path and logical-file indices.
- [ ] Journal changed paths, content digests, directory membership, symlink retargeting, untracked additions, deletions and negative lookups. Incremental Merkle/source index updates only affected nodes. Full reconciliation after watch overflow, unknown state or checkout reset.
- [ ] Compute input digests once per immutable generation. Use fast candidate indexes and repository-authoritative digest where required; verify cache collision/identity. Memoize compiler/runtime/tool manifests based on immutable installation identity.
- [ ] Keep lockless immutable reader/publication; stage privately and atomically install. Synchronize competing output destinations when required, track waits explicitly. Do not weaken source consistency or remove validation.
- [ ] Early exact-artifact admission before any worker/graph initialization. Publication revalidation uses the admitted generation and correct dependency witnesses; retry on invalidation.
- [ ] Trace git exec count, stat/open/read/hash/decode counts, directory visits, source/receipt bytes, cache lookup, lock attempts/wait, generation acquisition/reuse, retries. In warm unchanged tiny closure, target zero whole-tree scans and zero Git subprocesses where maintained generation permits.
- [ ] Stress 1/10/100 simultaneous builds, same/different output and generation, concurrent editing, preserved mtime, watcher gaps, moved imports, newly matching macro/aspect and process crash; prove no stale executable, partial CAS or stranded resource.

## 6. Runner-independent fast path and async pipeline

Use one compiler service API with direct and runner adapters. Full runner enablement is orthogonal to per-file workers, compiler threads, backend jobs and I/O concurrency.

| Route | Default candidate | Scheduling |
|---|---|---|
| Exact verified repeat | Direct or runner early return | No worker, no compiler/link action |
| Tiny app, cold service | Direct in process | Minimal initialization, no full graph/journal |
| Tiny app, warm service | Existing persistent compiler/runner | Reuse immutable libraries, one request; compare IPC overhead |
| Medium app | Local worker threads/fibers | Parallel independent modules, shared metadata |
| Large app/bootstrap | Persistent process pool with worker threads and fibers | Work-stealing/ready graph, bounded CPU/memory/I/O |
| Distributed | Existing remote transport | Local cache first, batch assignment by cost and locality |

Do not assume the runner should always be on. Measure fixed dispatch cost, payload bytes, serialization, journal persistence, queue wait, process/thread/fiber startup, resource admission and actual useful work. Use critical-path estimates with measured thresholds. Coalesce tiny tasks, admit memory before launch, keep nested jobserver budgets. Existing buildrunner runner.spl delegates to task_runner; reuse that infrastructure. Test whether full state journal per dispatch is a scaling issue; use append-only durable events/checkpoints or batched publication only if required recovery semantics hold.

```mermaid
flowchart TD
    A[SCV dependency discovery] --> B[Bounded async file reads]
    B --> C[Parse and interface workers]
    C --> D[Ready SCC semantic workers]
    D --> E[HIR MIR and optimization]
    E --> F[Backend object emission]
    F --> G[Async object writes]
    G --> H[Link ready closure]
    H --> I[Validate and publish]
    J[Mapped prebuilt libraries] --> D
    J --> E
    J --> H
```

Pipeline details:

- Discover imports/index metadata first, schedule bounded batched read/prefetch from immutable generation. Use sosix async file interface and platform provider where available; fallback bounded blocking I/O pool. Avoid per-file thread creation.
- Overlap parse of B with typing of A, MIR lowering of C, emission/write of earlier modules. Semantic graph barriers apply to SCCs, macro or aspect dependencies; never use incomplete facts. Start linking only when required objects and link recipe are complete.
- CPU-bound workers run on hardware threads; fibers overlap waiting. Use queue backpressure with byte tokens for input buffers, AST/HIR/MIR arenas, emission and disk writes. Limit outstanding descriptors, writes, RAM, and per-stage in-flight jobs. Pipeline concurrency is adaptive by workload and observed stage service rate.
- Large I/O: batch path/stat queries, map immutable artifacts, use sequential chunked reads and asynchronous large writes, coalesce flushes consistent with durability. Avoid synchronous per-module fsync where safely staged data can be committed together. Measure cold cache vs warm page cache, SSD vs RAM-backed, local vs network. Reuse buffers and avoid materializing all source simultaneously.
- Maintain high useful CPU utilization and file I/O bandwidth on large jobs. Record runnable work, CPU idle, iowait, IOPS/MB/s, queue depth, disk latency, page faults, memory pressure and worker utilization. Saturation means diminishing throughput gains, not maximizing queue depth or starving interactive load. Sweep 1, 2, 4, 8, physical-core count and SMT; pick the smallest resource budget near maximum throughput.
- Preserve cancellation, crash isolation, retry idempotence and old-generation lifetime. Bound concurrent compiler generations and stale artifact cleanup. Keep debug and release compiler libraries shared where compatible.

## 7. Compiler worker optimization

First profile the non-link 2.451 s interval. Split startup/loader, resolution, parse, type/borrow/effect, macro, AOP, HIR, MIR construction/optimization, backend and object encoding/writes. Count actual modules, IR nodes, visits, allocations, bytes and cache results. Only then optimize the dominant phase.

| Candidate | Experiment and implementation |
|---|---|
| Startup | Lazy optional plugins, use host backend already selected, avoid repeated whole compiler executable reads; compare cold and persistent |
| Frontend | Indexed identifiers, compact arenas, prebuilt interfaces, lexical source spans, batched diagnostics |
| Type checking | Cache stable semantic facts, incremental SCC analysis, intern types, reuse resolved signatures, preserve safety checks |
| Macro/AOP | Fast TLDR applicability, incremental affected set, negative dependencies, cached expansions and pointcut matches |
| HIR/MIR | In-process compact indexed representation; remove whole-module clones and repeated serialize/deserialize; reuse dominance/def-use, invalidate only affected facts |
| Pass selection | Per-function eligibility and measured compile-cost budget; cheap dev passes, expensive release passes as configured; track skipped/changed functions |
| Backend | Direct Cranelift dev codegen, LLVM release, bounded/incremental object caching; test batching, target CPU, flags and code quality |
| Linking | Compare Simple linker, LLD/mold/native on identical inputs and actual end-to-end workload; cache complete link recipe, use archive indexes and section GC where valid |
| Compiler self-optimization | Profile CPU and allocations in normal compiler binary; optimize generic collections, string/map scans, small buffers; compare release PGO/LTO vs dev build cost |
| File ranker | Top 20 costly files and passes, normalized by source/IR size. Use singleton dispatch for diagnostic attribution only; retest normal batching |

## 8. Profiling strategy: factorial matrix and repeatability

Run same source, target, compiler digest and output oracle across these independent factors. Introduce explicit structured controls where missing. Existing SIMPLE_FILE_WORKERS=0 is historical; other labels below are proposed test configuration names, not claimed CLI flags.

| Factor | Levels |
|---|---|
| Full build runner | OFF direct / ON cold service / ON warm service |
| Per-file workers | OFF / auto / explicit pool |
| SCV incremental source | normal incremental / prepared generation / commit-only / full refresh diagnostic |
| Library state | cold / prebuilt warm / one changed library / missing artifact |
| App state | distinct fresh / unchanged output exists / restore missing output / edited private body / edited API / macro-AOP edit |
| Pipeline | sequential / async I/O only / parallel CPU only / combined async-pipelined |
| Backend/linker | Cranelift dev, LLVM release, debug; Simple and target-native linkers where supported |
| Worker count | 1, 2, 4, 8, core count, SMT where relevant |
| Storage | RAM-backed, local SSD warm/cold page cache, network optional |
| Peer | Go native, Bun bundle/compile/run, native compiler controls |

Run all runner × SCV × application-state combinations for tiny workloads with prebuilt libraries. Screen pipeline/worker/backend combinations using balanced fractional-factorial designs on medium/large graphs; explicitly rerun likely interactions (runner×worker×SCV, pipeline×I/O×jobs, library cache×macro/AOP, optimizer×linker). Include baseline, all-off diagnostic safe implementation, all-on candidate and one-change A/B. Define all-off as disabling optional optimizations under equivalent semantics. SCV full refresh is a diagnostic, prepared/commit-only are distinct source contracts.

Workloads: empty, hello, argv, imported library with result mutation, 10/100/1K/10K module chain/diamond/star, macro-heavy, AOP-heavy, generic-heavy, dense HIR/MIR, large library and full Phase 3/4 bootstrap. Add full web app with routing, database, rendering/assets and same endpoint output in Bun. Separate build from first request and steady state.

### Timeline and metrics

Record parent monotonic begin/end and child spans linked by invocation/action IDs, clock calibration, exclusive/overlap and critical path. Reconcile unassigned time to ≤5% before prioritizing. Include:
- source admission, Git, metadata hash/decode, cache lookup/validation, dependency graph, queue/worker start, compiler frontend/HIR/MIR/backend, I/O, archive/link, final publish, first-run validation.
- wall and CPU per stage, process/thread/fiber counts, allocations, page faults, process-tree peak PSS/private memory (OS equivalents), installed binary + library closure, build cache bytes, cache read/write bytes, actual worker/core utilization and I/O overlap.
- cache hit/store/reject and invalidation causes, exact restore vs emitted app, library and specialization compile counts, source/IR size, compile error/fallback, producer/backend/tier and tool digests.
- summaries by median/p95/maximum, raw samples and paired confidence intervals. Use 30 independent pairs per important comparison, multiple sessions, alternating/randomized ordering; publish warmup counts, host load and cache state. Deep syscall/CPU/allocator tracing is separate from primary timing.

Existing hooks: scripts/check/profile-cross-language-full-matrix.shs, its --go-action-profile diagnostic, scripts/check/lib/cross_language_hello_build.py, compiler_work_counters.spl, stage_trace_v1.spl, driver_mem_snapshot.spl and existing SDN peer receipts. Extend these to avoid another profiler. No-change receipts must show zero application compiler/link actions. Supply runnable stdout/checksum and evidence for every row; reject wrong output, failed admission or fallback for claimed tier.

## 9. Retain optimization variants and select by evidence

Each experiment registers a stable identity, owner, dependency, applicable target/profile and baseline. Maintain explicit on/off and auto selection, with reason code. Use existing config/profile infrastructure; no duplicate switches. Experimental variants must be independently correct, compatible and covered by tests.

| Decision | Rule |
|---|---|
| Default ON | Statistically supported improvement on qualified representative workload and holdout, no material budget regression |
| Default OFF, retained | Correct but slower or inconclusive on default; useful in another combination or platform, or plausible measured crossover |
| AUTO | Supported crossover by size, cache state, target, CPU, IO or memory pressure; hysteresis and bounded selection overhead |
| Incompatible | Prevent use or fall back to known-correct implementation; record cause |
| Retire | Superseded/no distinct benefit after agreed coverage; preserve receipt and rationale |

Do not permanently remove a correct variant just because one combination is slower. Record negative experiments. Re-run interaction combinations before changing defaults. Maintain all semantic protections in every route. Compare latency, p95, memory, storage, CPU, I/O and output quality. Default selection cannot hide bad results or cause benchmark-specific behavior. Use paired confidence bounds, practical equivalence ±5%, and explicit performance budgets. Include selector overhead in timings.

## 10. Competitor contracts and targets

Go: go build with cached compiled dependencies; compare cold caches separately, exact repeats, edits and full multi-package builds. Use equivalent compiler optimization/debug semantics and identical source complexity. Existing Go docs: https://pkg.go.dev/cmd/go.

Bun: measure bun build bundling with comparable module graph and assets; bun build --compile for standalone artifacts; bun run for fresh script-to-first-output; full web app preparation/first successful request; optional bytecode or AOT lanes when supported by pinned peer. Pin actual version/flags, output sizes and included runtime; compare debug/source-map/minification and validation separately. A native Simple binary is a standalone deployment comparator, while SMF/script preparation is a bundling/runtime comparator. Report type-checking cost separately when Bun command skips equivalent validation. Use official https://bun.sh/docs/bundler and https://bun.sh/docs/compiler.

| Metric | Initial milestone | Aggressive goal |
|---|---:|---:|
| Fresh Hello with warm libraries, end to end | every measured sample ≤500 ms | p50 ≤150 ms, p95 ≤200 ms, beat measured Go |
| Compiler-only source-to-object tiny app | ≤100 ms | ≤20 ms; match/beat Go action on comparable work |
| Exact repeat | ≤200 ms | p50 ≤10 ms, p95 ≤30 ms |
| Warm incremental SCV only | ≤20 ms | p50 ≤5 ms, prepared generation ≤1 ms |
| Warm runner admission/dispatch | ≤10 ms | ≤1 ms p50 for tiny existing service |
| Small app edit | ≤Go matched | beat Go including source validation |
| Large project/bootstrap | ≥previous useful throughput | beat Go for comparable package graph; improve own full bootstrap |
| Script preparation / bundle / standalone | match pinned Bun | beat Bun same artifact contract |
| Full web app build/first response | match Bun | beat Bun, include full routing/assets/dependencies |
| Peak private memory/deploy/cache bytes | independent budgets | ≤strongest matched peer, no unbounded growth |

Illustrative tiny warm application budget: SCV 5 ms, cache/interface 10 ms, initialization 5 ms, parse/type/HIR/MIR/codegen 20 ms, runner dispatch 0–5 ms, linking 30–100 ms, publication 10 ms. Total 80–155 ms if independent critical-path costs. Historical link ~282 ms, so qualify smaller link cost before claiming this goal. These figures are engineering targets, not observed results.

## 11. Delivery sequence and definition of done

| Wave | Implementation | Required evidence |
|---|---|---|
| W0 | Repair qualified self-host compiler; freeze reference artifacts; implement full runner/direct and SCV matrix instrumentation | Qualified provenance; matched Go/Bun, raw samples, correct outputs and phase attribution |
| W1 | Early exact restore, incremental generation reuse, no redundant Git/hash/decode/receipt work | Correct repeat with zero compile/link, SCV budget, mutation/concurrency checks |
| W2 | Prebuilt libraries default and actual app imports; ABI/caches, independent imported library mutation | Zero unchanged library parse/type/MIR/emit, new app object, verified archive HIT and new output |
| W3 | Direct/small compiler fast path, per-stage profiling, HIR/MIR and optimization candidates | Tiny compiler-only budget and every-sample 500 ms gate; independent runner OFF/ON rows |
| W4 | Persistent worker pool, O(V+E) event scheduling, bounded async pipeline, I/O optimization | CPU/I/O overlap and scaling evidence, journal recovery, resource limits, large and small crossover |
| W5 | Parallel library-based Phase 3/4 bootstrap, native/SMF/script and full web app paths | Stage admission, library reuse, bootstrap phase metrics, Bun script/bundle/standalone/full app receipts |
| W6 | Tune profile/ISA/host selection, default winners and retained alternatives, regression gates | Cross-platform qualified receipts and steady-state performance/storage/memory/startup |

SSpec acceptance cases:
- Unchanged exact hit runs no worker/compiler/link. Missing output restores only correct executable. Changed app produces new checksum.
- Two different importing apps reuse same immutable compiled library; edited library changes output and invalidates correct subset. Verify macro, aspect, generic and interface edits.
- Working-tree and prepared-generation paths preserve selected version with concurrent source edits and watcher gaps. Commit-only ignores uncommitted changes by explicit contract.
- Full runner ON/OFF and pool OFF/ON yield same output and flags. Failed/cancelled workers release resources; repeated publication and recovery remain consistent.
- Sequential and pipelined builds yield equivalent output and diagnostics; record actual overlap, limit peak resident memory and verify bounded queues.
- Disabled optimization remains selectable on supported combinations; fallback is visible and correct. No unqualified speed claims.
- Physical Linux x86-64/ARM64, Windows x64/ARM64 where supported, macOS ARM64, BSD and SimpleOS supported lanes. QEMU for correctness, physical hardware for performance. CI smoke checks action/identity; dedicated nightly runs paired matrix; weekly/release runs full matrix and raw artifact publication. Existing traceability IDs and SDN receipts carry requirement links; publish counts by eligible/executed/correct/current-release/peer-comparable.

## 12. Repository owners and evidence

Paths below refer to release/1.0.0. Verify actual flags and entry points on the implementation revision.

- [Go/Simple baseline](https://github.com/ormastes/simple/blob/release/1.0.0/doc/10_metrics/perf/go_simple_build_performance.md)
- [Worker routing and profile follow-up](https://github.com/ormastes/simple/blob/release/1.0.0/doc/10_metrics/perf/release_build_profile_followup.md)
- [Combined finalist](https://github.com/ormastes/simple/blob/release/1.0.0/doc/10_metrics/perf/release_combined_native_build_finalist.md)
- [SCV lockless design](https://github.com/ormastes/simple/blob/release/1.0.0/doc/05_design/compiler/scv/lockless_refresh.md)
- [Imported library qualification TODO](https://github.com/ormastes/simple/blob/release/1.0.0/doc/08_tracking/check/cold_application_warm_library_acceptance_20261203.md)
- [Compiler and build runner recovery](https://github.com/ormastes/simple/blob/release/1.0.0/doc/05_design/compiler/perf/compiler_bootstrap_build_runner_performance_recovery.md)
- [Build and web JS plan](https://github.com/ormastes/simple/blob/release/1.0.0/doc/03_plan/compiler/perf/build_and_web_js_performance_2026-12-04.md)
- [SCC and source-authority changes](https://github.com/ormastes/simple/blob/release/1.0.0/doc/09_report/build_and_web_script_perf_improvements_2026-12-04.md)
- SCV: src/lib/scv/compile_source_inventory.spl, src/app/compiler_entrypoint/source_authority.spl, src/app/cli/native_build_warm_receipt.spl.
- Build runner: src/app/buildrunner/runner.spl, cli.spl, stage_trace_v1.spl; src/lib/common/task_runner/scheduler.spl and analysis_single_flight.spl.
- Libraries/compiler: scripts/build/build-carbon-libs.shs, src/compiler/10.frontend/frontend_shared_parse_cas_v1.spl, src/compiler/80.driver/cache/package_tldr_metadata.spl and package_scc_scheduler.spl, src/compiler/80.driver/driver_build/native_file_worker_incremental_io_v1.spl, native_file_worker_reuse_v1.spl; existing HIR/MIR/backend owners.

The first implementation wave must be evidence-driven, running the ordinary compiler before changing selection defaults. The final achievement is a current qualified native/compiler and script build profile with all four resource axes, both runner modes, correct prebuilt-library reuse and measured wins or explicit outstanding losses against Go and Bun.
