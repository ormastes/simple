# Simple build and web JavaScript performance
## Analysis, implementation design, tests, and release qualification

**Decision document · 2026-12-04 · branch `release/1.0.0` · inspected revision [0aa8cd85f2fe](https://github.com/ormastes/simple/tree/0aa8cd85f2feaf021bbc586e520e7b2d07c03e2d).** This is a proposed engineering plan. All timing values in §1 come from earlier repository or PR measurements. No benchmark was rerun for this document.

## 1. Decisions from the evidence

**Build.** Optimize the path a developer actually runs. A fresh application with warm dependencies must compile and link a new executable. An unchanged rebuild should validate its inputs and restore the existing result. The former needs less analysis and code-generation work. The latter needs inexpensive, trustworthy proof that no work is due. Measure the compiler that ships, including its startup, on both paths.

**Web.** Keep the working numeric native tier. Start with a matched browser benchmark for constructors, property access, DOM mutation and the first invocation of a hot function. Optimize the largest measured cost on each path. The previous assessment missed PR #13724, which directly compared native JIR (Simple's shared low-level JIT IR) with Chromium. That changes the priority from implementing numeric JIT to expanding useful coverage and reducing time spent before hot code runs.

### Build evidence and its limits

| Recorded scenario | Simple | Go or Simple control | What it establishes |
|---|---:|---:|---|
| WSL x64, tracked Hello, dependencies warm, fresh target | 14.430 s | Go 1.27.4 0.517 s | 27.9× elapsed in the same earlier experiment, three targets. Unchanged repeat was 4.384 vs 0.366 s. [B1] |
| WSL x64, both tools given verified source captures, fresh Hello | 5.011 s build | Go 0.294 s build | 17.0× for builds from prepared views. Including each tool's capture, medians were 8.064 vs 3.398 s, or 2.37×. Three pairs. [B2] |
| WSL x64, combined Simple candidate, 30 pairs per scenario | 4.258 s fresh / 1.498 s repeat | Simple control 4.763 / 1.659 s | Paired median reductions 10.85% / 8.49%. Both producers were provisional rung-1 compilers. This cohort establishes an improvement within Simple. [B3] |
| ARM64 Linux, same algorithm, populated build caches | Capsule LLVM O3 + LLD 1.123 s. Self-hosted P3B LLVM O3 + mold 14.726 s | Go 1.22.2 0.223 s default or 0.158 s stripped | Investigate self-host execution, actual compile/link action counts and profile differences. These are whole-invocation timings on an algorithm fixture. [B4] |
| Windows RC75, historical warm-runtime diagnostic | 127.508 s fresh | No matched current Go result | 45 runtime objects were used. A warm runtime alone cannot qualify the 500 ms target. Retain resource conditions and producer identity. [B5] |

Use the branch's existing release criterion: **every measured fresh-Hello compile-and-link sample must be ≤500 ms**, with a distinct application and verified pre-existing runtime objects. The separate imported-library case must demonstrate reuse of the requested library. A faster median, a cache restoration, a component-only timing or comparison with an earlier Go run cannot qualify that criterion. [B6]

### Web evidence and its limits

PR #13724 used an outer Simple seed JIT and inner Cranelift JIR. Values below are reported microseconds. The comparator was labeled “Chromium 1255” by the PR. Its full browser build identity and timing distribution should be captured in the replacement run. Cold here refers to the benchmark's cold execution window. Simple parses the JS before that timer starts. [W1, W2]

| Workload | Simple cold / warm, µs | Chromium cold / warm, µs | Simple / Chromium warm |
|---|---:|---:|---:|
| Integer loop, 200k | 4,384 / 374 | 8,000 / 400 | 0.94× |
| Calls, 50k | 3,911 / 216 | 1,100 / 300 | 0.72× |
| fib(20) | 3,173 / 80 | 1,700 / 100 | 0.80× |
| fib(35) | 54,327 / 51,453 | 162,600 / 163,300 | 0.32× |
| Identity calls, 200k | 4,195 / 726 | 2,600 / 500 | 1.45× |
| Arithmetic b1(4000) | 4,337 / 106 | 300 / <100 | Below comparator timer resolution for an exact ratio |
| Allocate 20k pairs and read properties | 7,914,289 fallback / unavailable | 3,200 / 500 | Remeasure with current shapes and caches |

The 50k-call case took **3.56× Chromium cold and 0.72× warm**. That reversal warrants separate cold and warm budgets. The old DOM results used 32, 128 and 1,024 items across implementations plus differing query sets. They cannot rank the engines. PR #13687 separately measured default bytecode against Node V8: the 200k loop took 89 vs 1.908 ms, and the constructor workload took 101 vs 0.457 ms. The 101 ms and 7.91 s constructor observations came from different runs and routes. Reproduce both configurations on one host before attributing the difference. PR #14073 subsequently changed shapes, inline caches and indexed DOM access. [W1–W4]

**Target.** Qualify the ≤2× Chromium goal for an explicitly named JS corpus, browser configuration, platform and timing window. Publish per-case cold and warm ratios for arithmetic, calls, objects, strings, arrays and DOM. Keep any failing workload visible even when a suite aggregate passes. Numeric kernel success can be reported today for the historical observations above. Qualification of a complete release build and realistic page scripts requires new evidence.

## 2. First implementation: make the analysis answer “where did this invocation spend time?”

Use the existing runners and their output checks. Add optional detailed diagnostics and a small normal-run result record. The ordinary timing path should execute production code with normal worker batching and logging settings. Full tracing, forced tiers, compiler wrappers and per-file singleton dispatch run in separately labeled sessions.

| Change | Implementation | Acceptance |
|---|---|---|
| Build critical path | Parent records monotonic start and successful output publication. Propagate invocation, parent, worker and action IDs across process boundaries. Time source discovery/SCV freeze, inventory verification, receipt work, queue wait, startup, parse, macro expansion, name/type/borrow checks, AOP, HIR, MIR/optimization, object emission, archive work, actual linker child and publish. Add CPU and bytes-read/hashed/decoded counters when available. | Reconstruct wall time from the union of intervals on one calibrated clock. Record exclusive/self time and overlap. Report uncovered wall time. Target ≤5% unattributed on the workload **before selecting a lower-level optimization**. Keep diagnostic overhead measured separately. |
| Build work counts | Record selected files vs inventory entries visited, modules parsed/typed/lowered/emitted, runtime objects built/reused, child processes, lock/queue wait and exact-artifact restores. Tag invalidation reasons including config, negative lookup, macro and aspect changes. | A tiny fresh edit and an unchanged rebuild have distinguishable action counts. A fresh compile cannot pass via exact final-artifact reuse. Files sharing a worker interval share a group ID. |
| JS path and timing | Extend the existing JIR driver. Use a monotonic clock with recorded resolution. Snapshot bytecode ops and per-function native call/OSR/deopt counters immediately before and after each timed invocation. Include guest function identity, actual provider, compile requests, rejects, compile µs, cache hits, GC/allocations and host calls when available. | Warming an unrelated function then timing fallback yields a fallback/mixed row. A sub-resolution measurement triggers batching. Successful compilation alone cannot label a sample “native.” |
| Real browser comparison | Feed one fixture manifest to Simple and a Chromium driver. Reuse process launch and DevTools connection code from the rendering harness. Time a batch inside the page with `performance.now()`; send only inputs and retrieve results across CDP. Use a separate outer timer for process startup/navigation. | Identical JS source bytes, data seed, page structure, iteration count and expected observable result on both sides. Preserve the full browser version, flags, binary hash and output. |
| Output and diagnosis | Extend the repository's SDN results with producer revision/digest, build stage or execution tier, toolchain, OS/CPU, profile, cache history, workload digest, sample ordinal, units, wall time, RSS type, result digest, work counts and outcome. | An extractor rejects wrong checksums, wrong tiers for a forced-tier case, unequal fixtures, missing provenance and invalid clock spans. A timeout, unsupported case or rejection stays visible in totals. |

Begin with uninstrumented A/B timings. Use counter-only or sampled profiles to localize a regression, then collect full spans for the top offender. If the tracing changes the selected route, use it to explain behavior only. The previous build campaign grouped 659 module receipts into 158 shared MIR-to-object spans. Use the branch's opt-in file ranker and one MIR ledger for a singleton diagnostic replay of the top groups. Recheck the patch with normal batching. Preserve earlier rejected changes unless the new workload shows a different bottleneck. [B2, B7]

### Workloads and fair comparisons

| Build lane | Initial state and operation | Required observation |
|---|---|---|
| Empty machine/build caches | Isolated checkout, toolchain present, new runtime/project caches | Count inventory setup, runtime compilation and application work separately. |
| Fresh app, dependencies warm | Warm using a different seed program. Build each new source/target identity once with prebuilt runtime. Repeat with a separately imported library. | Fresh app object and executable, expected stdout and exit. Verify actual runtime object identities and library reuse. |
| Unchanged / restore missing output | Repeat identical source with output present, then remove only the output for a second lane. | Distinguish up-to-date output from verified restoration. Neither should parse, emit or relink the application when reuse is valid. |
| Edited leaf / edited interface | Same target, edit private body, inline/generic body, public signature, macro expansion or aspect match in separate fixtures | Count exact dirty set, run new output and compare with a clean reference. |
| Large project / bootstrap | Chain, diamond, cyclic packages, high fan-out root and real Phase 3 / Phase 4 bootstrap using libraries | Record graph size, longest dependency path, parallel utilization, peak tree memory, native compiler lineage and stage compiler self-time. |
| Source-consistency comparison | Run ordinary working-tree builds with normal guarantees. Separately give both tools the same verified immutable view and time capture plus build as two intervals. | Label prepared-view and capture-inclusive ratios. Run SCV-only and Git-backed modes separately where supported. An explicit commit-only workflow is its own configuration. |

For web, run the **same inputs** through the reference tree-walker, forced bytecode, normal adaptive JIT and real Chromium. Use Node/V8 and jitless only as diagnostic controls. Report three windows: fresh process/page to validated first result, first execution in a prepared realm including each engine's applicable compilation costs, and repeated execution in one warmed realm. Add separate parse-only or execute-only diagnostics where the boundary is observable on both sides. Cache clearing and warm-up rules must be symmetric. Retain real DOM/event cost in page workloads and use pure computation for engine-only measurements.

## 3. Build implementation design

### B1. Pay for source identity once per immutable generation

**Modify** `src/app/compiler_entrypoint/source_authority.spl` and `src/app/cli/native_build_warm_receipt.spl`. The branch already projects verified inventory onto requested paths, pins a generation for workers and validates a final artifact. Preserve the final independent admission while removing duplicate reads within intermediate stages. [B8]

1. At coordinator admission open the immutable generation, bind the checkout, physical root/alias mapping and selected source roots, and retain a generation-scoped reader. Supply the reader and verified directory membership to closure resolution, receipt preparation and worker dispatch. Retain independent revalidation at the publication boundary.
2. For each file actually read, acquire bytes or an immutable blob handle from that generation. Record its content digest and length once. Record lookup misses, searched directory/name sets and wildcard membership too. Acquire dependencies as discovered. If the authority cannot prove a consistent old view, abort/retry on a new generation before publishing. This preserves newly created imports, deletions, untracked files and symlink retargets.
3. Precompute producer, runtime bundle, link-tool and installed-library manifests on installation or publication; key reuse by immutable identity and config. A mutable file at a reused path requires content validation. File size, timestamps, branch name, watcher silence and Git HEAD alone are insufficient. Watcher overflow, checkout reset or lost history trigger reconciliation.
4. First qualify the exact-repeat route with the existing explicit entry closure and output. Broaden default CLI routing only after the ordinary resolver produces the same closure, options, source witnesses and output semantics. When equivalence is unknown, run the existing path. Record admission, restore and publication times separately.

**Test that earns this patch:** with 20,000 unrelated tracked entries, an unchanged selected closure visits only its recorded membership/witnesses after generation admission. Changing a same-length source with restored mtime yields the new output. Adding a previously missing import invalidates the negative lookup. Assert identical results under concurrent captures.

### B2. Make semantic analysis proportional to changed dependencies

**Modify** `src/compiler/80.driver/driver_build/native_file_worker_incremental_io_v1.spl`, `src/lib/common/task_runner/analysis_single_flight.spl`, `src/lib/nogc_sync_mut/task_runner/negative_dependency_fs.spl`, and the existing HIR/MIR cache owners.

| Cached result | Inputs to identity or validation | What an edit invalidates |
|---|---|---|
| Parsed unit and declared surface | Source bytes, parser/language mode, relevant DSL/plugin identity and schema | Reparse the changed unit. Reuse unchanged libraries by verified identity. |
| Resolved/typed unit or SCC | Parsed inputs, config, selected imports and negative lookups, upstream semantic surfaces, macro expander/input/output and applicable AOP pointcut/advice facts | Reanalyze dependent units when a fact they consumed changed. Unknown evidence widens the dirty set. |
| MIR / specialized object | Typed body, resolved callees, inline/generic/const dependencies, monomorphization inputs, instrumentation, backend identity, target ABI/CPU and optimization policy | A private body edit normally affects its own object. Inlined bodies, constants or generic instances also invalidate consuming code. |
| Final executable | Ordered object/archive identities, runtime/startup objects, linker identity/flags/scripts, profile and target | Relink only if the complete link recipe differs or the verified executable is unavailable. |

Use the existing single-flight implementation to coalesce equivalent analysis work under a pinned snapshot. One worker owns the lease. Waiters attach and receive its verified result. Fence late completions by lease generation. Share content-addressed immutable results across builds only after validating their dependency witnesses in the new snapshot. Publish blobs through private temporary files and atomic installation. Keep concurrent output publication to the same destination serialized. On crash or cancellation, release worker resources and retry idempotent work without publishing partial output.

**Macro/AOP rule:** retain the branch's TLDR summaries and pointcut comparison. Record selected and absent declarations plus pattern search scope. Adding a new matching declaration, changing import visibility, macro inputs or advice order must rebuild affected consumers. For unsupported dynamic dependencies, conservatively invalidate the participating closure. Clean-build differential tests decide which finer-grained exclusions are safe.

### B3. Replace repeated graph searches in the existing package scheduler

There is a specific algorithm worth profiling before another general compiler rewrite. In `src/compiler/80.driver/cache/package_scc_scheduler.spl`, `package_scc_find_header_v1` linearly scans headers. Group construction asks whether pairs of packages reach one another in both directions. Dependency discovery can rescan headers during each walk. Group ordering also performs repeated selection scans. [B9]

- Build module→header and package→index tables once. Validate duplicate modules, forward/reverse imports and config variants with the same diagnostic precedence as today. Traverse reverse edges from changed roots with a visited bitset or indexed set.
- Preserve the existing graph semantics: validate the full header set, compute dirty modules, then form the induced dirty-package graph from the same participating headers. Collapse its cycles with iterative Tarjan or Kosaraju. Maintain a reverse adjacency list and remaining predecessor counts to construct ready waves.
- Scanning the graph then takes O(V+E) before canonical sorting. Assign canonical member ordering, keep the current SCC digest serialization, and sort each ready wave by its existing stable key. Hash-map iteration order must never determine diagnostics, archive order or public receipts.
- Compare old and new outputs on generated and recorded graphs. Record edges traversed, headers inspected, peak bytes, wall time, graph setup cost and end-to-end effect on a P3/P4 build. Choose a small-graph shortcut only if the index setup regresses real Hello builds.

### B4. Route, lower and link according to measured work

| Owner | Proposed implementation | Evidence required to select it |
|---|---|---|
| Native build coordinator | Use the existing single-unit direct route for a proven singleton. Reuse admitted source bytes through HIR. For larger closure sizes, choose direct, batched or pooled workers using measured startup/queue cost, available memory and ready work. | 1/2/8/64-module sweep, cold/unchanged/edit. No startup of inactive compiler backends or idle workers on a proven hit. |
| HIR/MIR analysis | Break the top two self-time passes into counters for nodes visited, repeated queries, decoded bytes and allocations. For example, memoize resolved surfaces under full semantic keys or replace repeated whole-module scans with a worklist of changed facts. Compare ordered diagnostics, generated code and peak memory before selecting. | Singleton replay isolates the pass. Normal build wall time or peak RSS improves. Keep type, ownership, bounds and effect checks fully enabled. |
| P3/P4 bootstrap | Compile the same frozen closure with the phase-2 capsule and the self-hosted producer using identical backend/runtime/linker settings wherever supported. Attribute the divergence to compiler self-execution, graph construction, lowering, worker lifecycle or link. Reuse verified phase library archives and schedule only dirty SCCs. | Separate producer startup, host CPU, peak process-tree memory and output execution. Bootstrap the changed compiler through the next stage and pass its normal compiler/lib/CLI smoke suite. |
| Runtime/backend/linker | Preserve the runtime object cache, archive index and lazy extraction already landed. Trace actual reuse and compare direct linker-child time with the broader link phase. For dev/debug, qualify the Simple linker on supported formats. For release, use mold or the qualified native linker until internal LTO passes native-equivalence and performance tests. Expose provider/fallback in each result. | Same object set, symbols, relocations, startup, observable output, debug/XRay policy and runtime behavior. Isolate LTO, object emission and runtime compilation. On Windows test COFF and explicitly record toolchain/ABI. |
| Shared build/test scheduling | Reuse the existing parent-owned scheduling state. Processes isolate crashes. Threads/fibers handle work inside a process. Cap runnable workers by measured memory and CPU; avoid nested parallelism that oversubscribes the host. | A killed child loses its in-flight work; parent reaps it, admits at most one retry, and unrelated runnable work completes. Track queue wait, work steals/retries, process count and shared/private memory. [B10] |

## 4. Web interpreter and JIT implementation design

The current engine already has default-on register bytecode, integer registers, frame reuse, shape-based monomorphic property/method caches and dense array fast paths. Eligible numeric functions can use native JIR, sibling calls, bounded inlining and on-stack replacement (OSR) at a loop backedge. The code inspected uses promotion thresholds of six calls and 32 backedges. Measure the general page entry point as well as the isolated interpreter. The distribution of real operations across these routes determines which change helps. [W3–W6]

### W1. Compute function analysis once and lower cold code more cheaply

In `src/lib/nogc_sync_mut/js/engine/js_jir_lower.spl`, float-mode classification, register analysis, function lowering and call-group discovery each invoke `_js_jir_compute_reachable`. Use one immutable analysis record per bytecode revision during one lowering request first. Persist across calls in the same VM only if repeat counts warrant the extra memory. [W5]

| Store once | Compute lazily / recheck | Invalidate on |
|---|---|---|
| Instruction boundaries, CFG successors, reachable PCs, backedges, shape eligibility and static opcode summary | Live-register maps only for selected OSR entries; call targets from current realm; bounded type propagation across the reachable call group | Bytecode replacement, semantic version change, realm teardown. Rebinding invalidates affected callee assumptions. |
| Negative eligibility result with reason, e.g. unsupported exception region | Runtime type guards, current call counts and budget admission | New body or materially different feedback for speculative retries. Budget exhaustion is temporary and belongs to the request. |
| Owned backend input and publication metadata | Provider validation, fuel and compilation at the normal shared coordinator | ABI/config/code-owner generation changes and epoch-fenced code eviction. |

Pass the descriptor to consumers rather than building another global registry. Instrument descriptor construction count, graph edges traversed, scratch allocations, compilation time and first-call wall time. Preserve watchdog accounting, rejection reasons, OSR live-register mapping and the current rejection limits (including register/instruction bounds). The current registration hash samples at most the first 48 instruction words. Use an owner-assigned immutable code identity and revision for VM-local memoization. Any persistent identity must cover the complete code, constants, names, ABI, provider and semantic settings.

Use the existing shared hotspot policy to compare thresholds on held-out fixtures. Choose promotion when predicted remaining interpreted work exceeds compile + entry + likely deopt cost. Start with deterministic buckets learned offline; keep an explicit compile budget per page. Use an immediate bytecode path for one-shot code. Pool temporary compiler storage or reuse the backend context only after measuring its share and proving it releases realm-owned references. Validate cold and warm results together so a threshold tuned for recursion does not penalize event handlers.

### W2. Fix the slow object path in measured order

1. **Explain `new20k` first.** Split the fixture into constructor-only, two-slot writes, reads, method calls and mixed-shape variants. Compare walker, bytecode with native promotion disabled, and normal adaptive execution. Sample allocations, GC, rejected promotion attempts, constructor dispatch, IC hits/misses and object-store lookups. Use both escaping objects and a checksum-bearing nonescaping case. Time equivalent code in Chromium.
2. **Optimize existing caches.** Inspect `vm_object_store.spl` and the bytecode execution methods in `interpreter_string_methods.spl`. Reuse the monomorphic cache when the recorded receiver shape, slot and prototype epoch still match. If allocation dominates, measure backing-slot allocation and retained capacity. If alternating shapes dominate misses, trial a bounded 2–4-entry polymorphic cache with a generic fallback. A megamorphic site must have bounded memory and bounded failed probes. [W4]
3. **Extend native coverage one observable operation at a time.** Pilot own-data-property reads on stable plain objects. Require explicit shape/slot/prototype guards, an identified GC root and a VM-supported representation. On guard failure resume bytecode at the first unexecuted operation with locals, stack, exception state and remaining fuel intact. If the provider cannot materialize that state, reject promotion before executing the region. Add writes or constructor allocation only after barriers, exceptions, identity and side effects are verified.
4. **Protect guest semantics.** Test receiver binding, inherited setters, accessors, method replacement, delete, sparse holes, array length, frozen objects, prototype mutation and GC object-ID reuse. Count observable effects; a deopt after an increment or a getter must never repeat it. Numeric guards must preserve NaN, signed zero, overflow and JS coercion. Use the existing bytecode and JIR differential suites as the reference. [W6]

Only advance to the next change when the current benchmark still attributes material elapsed time to that operation. The existing inline-cache implementation may already remove much of the older observed fallback cost.

### W3. Reduce DOM, event and script-boundary overhead

Drive both engines from one local HTML document, using identical item counts (32, 128 and 1,024 **on both sides**), selector mix, event trace, mutations and final DOM digest. Measure selector-only, host bridge-only, mutation-only and full event-to-observable-result workloads. Record host-call counts, wrapper allocations, native DOM work, index rebuilds, bytes copied and JS time. Measure rendering separately when a visible frame is part of the workload.

- Reuse the existing document identity index and JS/DOM bridge. Associate internal node handles with document generation. Cache wrappers only for the lifetime allowed by DOM identity; unregister listeners and release script/native handles when the owning realm closes. Compare indexed hit, missing ID, ID rename, reparent, removal and full navigation.
- Batch internal index or layout maintenance across consecutive operations only when the next guest read and the observable callback order permit it. A DOM read requiring fresh state must see earlier writes, even within the same handler. Preserve listener order, microtask checkpoints and exception ordering. Count full-tree scans after single-node changes.
- Keep parser/VM string representation and Web API semantics distinct. A UTF-8 fast path can reuse ASCII storage; JS `length`, indexing and slicing must preserve UTF-16 code units, including lone surrogates. Test TextEncoder/TextDecoder boundaries as separate workloads. Avoid conversion on every host crossing when the existing representation and API contract permit sharing.
- Put capability checks at the existing host-call boundary and preserve them on compiled and cached paths. Add repeated navigate/close tests with event listeners, timers and live JIT code. Measure plateau after warm-up, active handles and code-cache bytes as well as process RSS. The analogous Page-Simple path can reuse the fixture, lifecycle and budget policy. Add a separately labeled WASM control when shared coordinator changes affect it. The Chrome JS target uses JavaScript source.

### W4. Select improvements by contribution to real page time

Use each fixture's measured time distribution to estimate an upper bound. For a component with time fraction *f* and plausible local speedup *s*, estimated whole-workload speedup is `1 / ((1-f) + f/s)`. If dispatch accounts for 10% of a page, even eliminating dispatch can improve that page by only about 11%. Apply the same calculation to compiler pass estimates. Use exclusive or critical-path contributions, not sums of overlapping worker spans. Publish measured whole-workload results after implementation, retaining cold-start and memory tradeoffs.

## 5. Test design and performance gates

### Release-facing acceptance tests

| ID | Case | Pass condition |
|---|---|---|
| B-T1 | Fresh Hello with warmed runtime; independent imported-library Hello | Distinct source/output per trial, fresh object and executable, dependencies witnessed, exact output and exit. Existing prescribed nine direct fresh-runtime samples all ≤500 ms for the latency claim. Library fixture independently proves the library hit. |
| B-T2 | Exact repeat, removed output, private edit, exported signature edit, inline/generic edit | Correct action counts, expected invalidation and output match a clean rebuild. Compare diagnostics and normalized artifacts when paths or debug IDs vary. |
| B-T3 | Alias retarget, missing import becomes present, macro import/expansion and new pointcut match, watcher gap, preserved timestamp | Reopen/reconcile or invalidate precisely. Never publish a stale result. Verify both positive and negative witnesses. |
| B-T4 | Cyclic package graph, disconnected component, duplicates, invalid reverse edge, varied input order | Same SCC identities, wave membership/order, rejection precedence and eligible parallel work as the reference. Add seeded small random graphs and a large graph with operation counts. |
| B-T5 | Two builds on one key, worker death after staging, same output path, cancellation and late success | One valid publication, bounded retry, healthy independent tasks finish. A stale lease cannot overwrite a newer result. Check staging cleanup. |
| B-T6 | P3 and P4 build with libraries, each shipping profile and qualified linker | Execute outputs, compare semantic/ABI and symbol/debug expectations, pass existing stage and native integration checks. Retain per-producer timings and resource limits. |
| W-T1 | Conditional CFG, backward jump, unreachable branch, same first 48 words with different tail, callee rebound | Memoized and uncached analysis yield equivalent behavior and rejection decisions. One CFG build per code revision per lowering request. No cross-revision reuse. |
| W-T2 | Numeric kernels, one-shot event handler, forced budget refusal, cold vs repeated call | Check exact outputs, expected function's timed native entries and fallback/deopt counters. Preserve native numeric speed. One-shot bytecode completes even when compilation is refused. |
| W-T3 | Constructor and property-heavy workloads, alternating shapes and frequent rebinds | Identical values, exception and side-effect logs across reference/bytecode/JIT. Correct receiver on cache hit, correct fallback after transition. Retain allocation/GC counters and RSS. |
| W-T4 | Accessor with side effect followed by guard failure, coercion, negative zero, exception and fuel exhaustion | Exactly-once observable writes/calls, same completion or error and allowed fuel behavior. No continuation after exhausted budget. |
| W-T5 | DOM query/mutation at 32/128/1,024 items; event → microtask → DOM read; navigation | Same ordered trace and canonical output across Simple/Chromium. Old-generation handles are rejected or released per API. Same fixture digest and workload count. |
| W-T6 | Long-lived realm and 1,000 create–use–close cycles with listeners, timers, bytecode and JIR | No increase in live realm-owned handle/code counts after teardown; bounded post-warm memory trend against the control. Keep crash, timeout and wrong-output cases in the result set. |

**SSpec examples.** These are proposed behavior tests. The fixture helpers below belong in the existing test suites. Implement them against real compiler and interpreter entry points. The names describe the required observations.

```simple
describe "incremental source admission":
    it "rebuilds when a higher-priority import appears with an unchanged entry":
        val fixture = compiled_import_fixture()
        val first = fixture.build_and_run()
        expect(first.stdout).to_equal("fallback\n")
        fixture.add_higher_priority_import()
        val second = fixture.build_and_run()
        expect(second.exact_restore).to_equal(false)
        expect(second.stdout).to_equal("selected\n")
        expect(second.stdout).to_equal(fixture.clean_build_and_run().stdout)

describe "property specialization":
    it "preserves the observable side effect across a shape guard failure":
        val fixture = getter_then_shape_change_fixture()
        val reference = fixture.run_bytecode()
        val candidate = fixture.run_with_guarded_native_read()
        expect(candidate.native_entries).to_be_greater_than(0)
        expect(candidate.guard_exits).to_be_greater_than(0)
        expect(candidate.getter_calls).to_equal(1)
        expect(candidate.event_log).to_equal(reference.event_log)
        expect(candidate.result).to_equal(reference.result)
```

**Reuse existing suites.** Extend `package_scc_scheduler_spec.spl`, `analysis_key_single_flight_spec.spl`, `negative_dependency_witness_spec.spl`, `inventory_content_refresh_spec.spl`, `native_build_warm_receipt_spec.spl`, `macro_rr_invalidation_v1_spec.spl`, `aspect_tldr_pointcut_io_v1_spec.spl` and `cold_app_warm_library_spec.spl`. For web use `js_differential_conformance_spec.spl`, `js_shared_jir_parity_spec.spl`, `web_interp_bytecode_ic_perf_spec.spl`, `js_call_rss_bounded_spec.spl`, `js_step_budget_spec.spl` and `web_script_engines_perf_spec.spl`. Put reproducible semantic failures in unit/integration CI. Keep machine-dependent comparisons on dedicated performance hosts.

### Statistical policy and promotion

- Run one smoke sample with a strict output oracle to verify instrumentation. For candidate ranking, use at least 30 interleaved pairs over three independently initialized sessions. Counterbalance order. Record target CPU, governor, cores, memory pressure, storage, toolchain, versions, thermal state, worker counts and all attempted samples. Schedule bootstrap and browser benchmark windows separately.
- Report raw samples, median, p95, sample count and paired 95% interval for changes. Resample pairs within session and show individual session medians. Treat p95 at small sample counts as descriptive. Measure longer series for a tail-latency claim. Keep the existing nine-sample 500 ms check as an independent release gate.
- **Proposed selection rule:** for a general performance patch, seek ≥5% median paired improvement on its intended user-visible lane with the interval excluding zero, correct outputs, and no confirmed >5% regression in cold latency, tail, peak memory or a protected control. If uncertainty spans a material regression, collect more evidence. An algorithmic improvement with no visible end-to-end gain stays a component result and can be deferred.
- **Go-like build:** report elapsed-time ratios on the same host/fixture class and cache guarantees, plus compile/link actions. Report the 500 ms target independently of Go's speed on that host.
- **Web ≤2×:** evaluate actual Chromium and normal Simple policy at matching boundaries. For a suite claim, require every required case to run, all oracles to agree and each per-case median ratio with its upper 95% bound ≤2.0 in the declared lane. Publish cold, warmed, DOM and full-page results separately. A claim for a missing or timer-censored row stays open.
- Linux x64 and native ARM64 are first measurement hosts. Verify native Windows x64 (MSVC/MinGW ABI where applicable) and macOS ARM64 independently before making claims for those platforms. Record unavailable providers and use emulation for functional coverage only. Report restricted/no-JIT environments under their supported execution mode.

## 6. Delivery order and rollback

| Order | Reviewable change | Acceptance before proceeding |
|---|---|---|
| 0 · Freeze baseline | Pin compiler source and executable, web stdlib/outer runtime/native provider, Chrome/Go binaries and fixtures. Land counters, corrected JS driver and matched Chrome cases. | Reproduce action/tier and output checks, export distributions, explain or explicitly localize the constructor discrepancy. |
| 1A · Build analysis | Land indexed SCC construction behind a comparison switch; instrument semantic query fan-out. | Match reference schedules/diagnostics on B-T4. Show benefit on real bootstrap or library-heavy graph. |
| 1B · JS analysis | Reuse reachability descriptors within one JIR lowering. | W-T1/W-T2 pass, measure compile µs and cold wall time, compare controls without profiling. |
| 2A · Fresh and unchanged builds | Pass the admitted source reader through coordinator/receipt/worker, validate negative dependencies from immutable membership, then coalesce identical analysis. Change one owner per patch. | B-T1–B-T3/B-T5, observed reduction in work, published cold and exact-repeat outcomes. |
| 2B · Object and DOM execution | Optimize the largest measured constructor/IC/host cost. Trial guarded reads or bounded polymorphic caches only where observed misses justify them. | W-T3–W-T6 and both constructor variants. Show time saved per page, peak memory and actual tier. |
| 3 · Self-host and cold JIT | Profile admitted P3/P4, select top critical-path pass or process cost, benchmark linker/profile choices. Tune promotion independently using cold/warm pairs. | Real bootstrap and application tests pass; held-out short scripts and numeric controls meet regression gates. |
| 4 · Qualify and enable | Enable each accepted change through its ordinary entry point, record integrated source/binary hashes, rerun affected host matrix and audit fallback. | Final release table with measured, unsupported and failed rows. Preserve independent controls and last known-good behavior. |

Keep new cache-schema versions and experimental policy settings independently reversible. A previous compiler may ignore new records and recompute. The coordinator retains access to conservative full validation and the existing worker path. The web VM can disable an individual optimization and continue through its established bytecode or reference path. After a failure, preserve the smallest reproducer, original source/bytecode digest, input seed, tier and first divergent event; add the regression to the owning suite before retrying promotion.

### Starting commands for the implementation owner

Use an admitted compiler and its matching source root. Substitute the actual paths and a supported target. The first command exercises the existing build harness. The second captures the existing web driver as a baseline. Section 2 describes the additional instrumentation and matched Chromium runner to implement.

```sh
SIMPLE_COMPILER=/path/to/admitted/simple \
SIMPLE_COMPILER_PROVENANCE=/path/to/verified/provenance.env \
SIMPLE_COMPILER_SOURCE_ROOT=/path/to/frozen/producer/source \
GO=/path/to/go CC=/path/to/clang \
sh scripts/check/profile-cross-language-compile.shs --cache-lanes \
  --simple-backend llvm --simple-target x86_64-pc-windows-gnu --runs 9 --warmups 2

SIMPLE_LIB=src /path/to/matching/simple run test/05_perf/web/web_script_engines_jir_bench.spl
```

Run the imported-library companion and its Stage 3/4 provenance checks for separate library-reuse evidence. For release, archive the build receipts, JS manifest, browser results, machine configuration and validation outcomes together. A future reader should be able to determine which input changed, which actions ran, which engine executed each workload and which output was checked.

## Sources

Repository links below use the inspected revision where available. PR measurements retain their original producer identities.

- **B1** [Go and Simple build measurements](https://github.com/ormastes/simple/blob/0aa8cd85f2feaf021bbc586e520e7b2d07c03e2d/doc/10_metrics/perf/go_simple_build_performance.md)
- **B2** [Build profiling follow-up, matched capture pilot, phase evidence and linker replay](https://github.com/ormastes/simple/blob/0aa8cd85f2feaf021bbc586e520e7b2d07c03e2d/doc/10_metrics/perf/release_build_profile_followup.md)
- **B3** [Combined native-build finalist and its raw-sample link](https://github.com/ormastes/simple/blob/0aa8cd85f2feaf021bbc586e520e7b2d07c03e2d/doc/10_metrics/perf/release_combined_native_build_finalist.md)
- **B4** [ARM64 build/link/runtime matrix](https://github.com/ormastes/simple/blob/0aa8cd85f2feaf021bbc586e520e7b2d07c03e2d/doc/01_research/local/arm64_compiler_linker_perf_matrix_2026-12-03.md)
- **B5** [RC75 historical evidence](https://github.com/ormastes/simple/pull/14084) · [Release performance status and dated updates](https://github.com/ormastes/simple/blob/0aa8cd85f2feaf021bbc586e520e7b2d07c03e2d/doc/09_report/release_1_0_0_perf_benchmark_2026-11-30.md)
- **B6** [Warm-runtime and imported-library acceptance](https://github.com/ormastes/simple/pull/13976) · [Current release verification plan](https://github.com/ormastes/simple/blob/0aa8cd85f2feaf021bbc586e520e7b2d07c03e2d/doc/03_plan/compiler/perf/remaining_release_performance_verification_2026-12-02.md) · [Cache-lane runbook](https://github.com/ormastes/simple/blob/0aa8cd85f2feaf021bbc586e520e7b2d07c03e2d/doc/03_plan/compiler/perf/hello_build_cache_lanes_2026-12-02.md)
- **B7** [Top-20 compile investigation, accepted and rejected experiments](https://github.com/ormastes/simple/blob/0aa8cd85f2feaf021bbc586e520e7b2d07c03e2d/doc/03_plan/compiler/perf/compile_hot_file_wave_results_2026-12-02.md)
- **B8** [Closure projection](https://github.com/ormastes/simple/pull/13937) · [Source authority](https://github.com/ormastes/simple/blob/0aa8cd85f2feaf021bbc586e520e7b2d07c03e2d/src/app/compiler_entrypoint/source_authority.spl) · [Warm receipts](https://github.com/ormastes/simple/blob/0aa8cd85f2feaf021bbc586e520e7b2d07c03e2d/src/app/cli/native_build_warm_receipt.spl) · [Incremental worker I/O](https://github.com/ormastes/simple/blob/0aa8cd85f2feaf021bbc586e520e7b2d07c03e2d/src/compiler/80.driver/driver_build/native_file_worker_incremental_io_v1.spl)
- **B9** [Package SCC scheduler](https://github.com/ormastes/simple/blob/0aa8cd85f2feaf021bbc586e520e7b2d07c03e2d/src/compiler/80.driver/cache/package_scc_scheduler.spl) · [Single-flight analysis](https://github.com/ormastes/simple/blob/0aa8cd85f2feaf021bbc586e520e7b2d07c03e2d/src/lib/common/task_runner/analysis_single_flight.spl)
- **B10** [Shared build/test scheduling ownership](https://github.com/ormastes/simple/blob/0aa8cd85f2feaf021bbc586e520e7b2d07c03e2d/doc/04_architecture/test_build_shared_execution_schedule.md) · [Indexed ELF archive extraction](https://github.com/ormastes/simple/pull/13992)
- **W1** [Shared JIR implementation and historical Chromium measurements, PR #13724](https://github.com/ormastes/simple/pull/13724)
- **W2** [Current JIR benchmark driver](https://github.com/ormastes/simple/blob/0aa8cd85f2feaf021bbc586e520e7b2d07c03e2d/test/05_perf/web/web_script_engines_jir_bench.spl) · [Chromium rendering harness with reusable CDP setup](https://github.com/ormastes/simple/blob/0aa8cd85f2feaf021bbc586e520e7b2d07c03e2d/scripts/check/chrome_web_bench.mjs)
- **W3** [Default bytecode, unboxed integers and Node baselines](https://github.com/ormastes/simple/pull/13687)
- **W4** [Object shapes, inline caches, arrays and DOM indexes](https://github.com/ormastes/simple/pull/14073)
- **W5** [JS bytecode to shared JIR](https://github.com/ormastes/simple/blob/0aa8cd85f2feaf021bbc586e520e7b2d07c03e2d/src/lib/nogc_sync_mut/js/engine/js_jir_lower.spl) · [Shared coordinator](https://github.com/ormastes/simple/blob/0aa8cd85f2feaf021bbc586e520e7b2d07c03e2d/src/lib/nogc_sync_mut/jit/web_jir_executor.spl)
- **W6** [JIR correctness and teardown fixes](https://github.com/ormastes/simple/pull/13764) · [Bounded JIR inlining](https://github.com/ormastes/simple/pull/14068) · [Seed and conformance verification](https://github.com/ormastes/simple/blob/0aa8cd85f2feaf021bbc586e520e7b2d07c03e2d/doc/08_tracking/bug/js_bytecode_tier_spec_red_on_stale_interim_seed_2026-12-03.md)
- **External design references** — [Go build cache and verification modes](https://pkg.go.dev/cmd/go#hdr-Build_and_test_caching), [V8 Sparkplug and short-lived scripts](https://v8.dev/blog/sparkplug), [V8 Maglev feedback and guarded specialization](https://v8.dev/blog/maglev), [V8 real-world performance methodology](https://v8.dev/blog/real-world-performance). These inform the proposed experiments. Simple performance claims above use the repository evidence.
