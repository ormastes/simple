# Remaining release performance verification — execution and acceptance

Status: **in progress / not qualified**. The user resumed remaining work and directed accepted changes to release/1.0.0. The earlier rebuild deferral is lifted for the current host lane. Implement remaining source and differentiating tests in parallel now; the host rebuild is independent. Admit the actual host before integrated verification and benchmark claims; do not run competing full builds or assume cross-target qualification. This plan supplements [the top-20 outcome report](compile_hot_file_wave_results_2026-12-02.md), not a replacement for its evidence. See also the 2026-12-04 decision document and implementation/qualification plan in [Simple build and web JavaScript performance](build_and_web_js_performance_2026-12-04.md).

## Execution ownership and dependencies

| Lane | TODO | Owner / dependency | Current evidence and required execution |
|---|---|---|---|
| Host compiler | 725, 739 | host bootstrap; admitted producer first | Pin current release tree, producer bytes and toolchain; private caches; real compiler-produced Hello native executable with exact output and complete CLI/test runner. Source-matched Windows first; Linux independently when available. Restore normal gates, run compiler/lib/MCP/LSP smoke. Historical Phase 1/RC73 artifacts do not qualify current source. |
| C/Go build speed | 738 | build-speed; admitted host | Existing compiler harness; exact Hello output, cold project with shared prepared toolchain/runtime caches, warm exact hit and edited-input lane separately. Interleave comparable target/profile; report raw p50/p95, peak metric, artifact bytes, tool versions and compiler SHA. Missing Go/toolchain is unavailable, not a win. |
| Top-20 attribution | 755–758 | build-speed/owner coordination; admitted host | #13666 merged positive source proof; singleton diagnostic phase profile and one MIR ledger. Re-rank actual files, never assign shared group span to each file. Preserve default batched build measurement. Twelve source fixes merged; eight historical groups not admitted for change, no cumulative speedup claim. |
| M00–M30 minimal artifacts | 726–728 | startup/memory; admitted actual target compiler | Independent builds in exact default/release-small profiles, validated bytes/argv/exit/error semantics; direct no-shell monotonic launch, startup milestones, section/import closure and app-owned deployment bytes. OS-specific peak working set/commit or post-exec image HWM, invalid/unavailable explicit. Do not compare held diagnostic footprint to untouched short-process lifetime peak. |
| Safe array codegen | 759 | safe-array source owner now; integrated native emission after admitted host | Retain Rust-like bounds, exact bad-index diagnostics, zero-trip, alias/mutation and lifetime behavior. Run real checked array codegen/output controls, not unchecked C-style substitution. Inspect emitted code and paired p95/peak metrics; user owns separate unfinished codegen lane, no overwriting its dirty files. |
| Native JIT | 730, 742–746, 661–664 | native provider source now; integrated strict execution after admitted host | Positive strict real generated-code execution witness with exact checksum, typed ABI/calls/lifetime, refusal for unavailable provider, explicit actual-mode fallback for non-strict requests. No fake native flag or seed relabel. First supported native lane before optimized/wider target claims. |
| Interpreter index | 760 | interpreter source now; admitted host for integration | Verify exact candidate function-index replacement, failed frontend recompilation retaining previous mapping, valid negative return values, missing function error, handle isolation/cleanup, native refusal. Historical candidate and baseline both failed prior to assertions; #14007 landed a call-setup lookup reduction, integrated owner/index acceptance still pending. |
| ELF optional math DSO | 761 | ELF source now; admitted Linux-capable runner for integration | Exact emitted DT_NEEDED for unused/needed math, constructor-only explicit DSO preserved, dead/weak references do not force optional admission, ordering and static unsupported behavior. Real runtime output and import/section receipts; no external-link fallback relabel. Historical optional-DSO candidate unqualified; #14001 covers emitted ELF entry-root retention, not optional DSO execution. |
| A01–A16 algorithms | 729, 795 | missing fixture source now; admitted actual mode for measurement | Common fixture manifest/independent full oracle, same representation/overflow/Unicode semantics and input size; separate matched kernel, complete task, warm process and JIT first-use. Compare C/Rust/Go/Bun only where supported; include code/deployment size and named memory metrics. A01/A02/A04/A07/A08/A11 component data are partial, not release parity. |
| Integrated performance SSpec | 762, 740 | test lane; admitted host | Inventory exact executable specs of merged fixes, run canonical runner with native artifact proof where required and actual assertion counts. Test new owner fixtures first; distinguish test harness defects, failures, unsupported and not run. Compiler/lib/MCP/LSP smoke under TODO725, JIT/loader six acceptance specs under TODO740. |
| Cross-target | 731–735, 746 | platform lane; admitted host first | Reuse existing target registry and CI/VM owners; test actual target build/link, execute fixture on real target/declared guest, preserve target ABI/CPU layout and security. Separate cross-link/emulated/native evidence; unsupported or unmeasured targets explicit. UI/SMF provider gates remain open independently. |
| Final performance gate | 736 | root integration | Current-source admitted compiler and exact deployed artifact comparisons; Simple build faster than Go, startup faster and runtime at least comparable to C/Rust only when equivalent workloads and statistical controls prove it. Otherwise report ratios and measured blockers, keep gate open. |

## TDD and review gate for each lane

1. Reuse the existing production owner, harness and modern SSpec scenario; add a failing or differentiating test first when making a source change. Assert exact output/status, real typed values or required failure, no placeholder success. Preserve prior accepted semantics, safe bounds, cache identity, ABI and security.
2. Apply the smallest justified change. Use admitted runtime for focused production tests; a provisional component control is labelled diagnostic and cannot certify an integrated release runner. Record actual case/assertion counts, executable hash, source tree, target/mode, flags, stdout/stderr, fallback status and raw receipts.
3. Time identical work in separate clean timing and memory runs, record cache state and p50/p95 plus precisely named memory metric. Investigate material regression; retain rejected evidence. Never sum component wins or convert missing metrics to zero.
4. Independent GPT-6.2 Astra review of exact staged candidate, resolve P0/P1 and review changed scope. Real SSpec/acceptance execution is required before marking integration PASS. Do not re-run unchanged green gates or retry unchanged failure indefinitely.
5. Commit only owned files, normal managed push gates, exact-head PR against release/1.0.0, review comments and checks, merge only approved qualifying changes. No release tag/publication authorization. Record merge commit, exact blobs and any remaining qualification dependency in tracker. No direct protected-branch push.

## Status discipline

All rows remain open or blocked until their own acceptance evidence exists. Starting work or lifting the rebuild deferral is not PASS. Full integrated SSpec, cross-target execution and comparative end-to-end performance remain unqualified. A native host rebuild is now requested, but must establish admitted lineage and actual compile/run before dependent integrated benchmark or acceptance rows execute. Source implementation and focused diagnostic controls proceed independently and must not wait for that rebuild. Do not overlap benchmark timing with a heavy build or other comparison workload; prepare other lanes in parallel and sequence resource-conflicting measurement windows.

## Source-first implementation and separate integrated verification

The user directs remaining source implementation before integrated verification and Astra-reviewed landing on release/1.0.0. For each lane, keep the source change, differentiating tests, focused component results, review/merge receipt, and full integrated execution status separately attributable. A merged source correction or authored SSpec is not proof that the new current-source executable has exercised it.

| Source lane | Implement and review now | Integrated gate after admission |
|---|---|---|
| Checked array codegen (759) | Reuse actual checked lowering/backend owner; preserve language bounds, bad-index diagnostics, alias/mutation/lifetime, zero-trip, signed/width and target ABI. #13722 added native checked-array loop contract fixtures; any production optimization still needs proof, and the other session's dirty backend worktree is excluded. | Run the exact checked-loop SSpec and actual emitted target artifact; quantify equivalent execution and memory against checked references. |
| Interpreter index (760) | Complete staged canonical function-index replacement in its owner. Differentiating tests must cover successful replacement, parser/HIR failure retaining the previous function, negative results distinct from lookup failure, isolation and cleanup. No unreviewed source merge or dummy FFI pass. | Run the exact integrated interpreter owner/handle tests using admitted full CLI; historical controls that failed before assertions remain unqualified. |
| Optional ELF math DSO (761) | Complete demand-selected optional library production path, retaining explicit dependencies, constructors, ordering, dead/weak/strong roots and static refusal; add real DSO acceptance fixture. Do not hide a foreign linker fallback. | On admitted Linux-capable compiler, inspect actual emitted needed-library table and execute exact outputs with and without math; verify real constructor behavior and startup/closure. |
| Strict native JIT (742, 661–664) | #13716 restricts native entry ABI admission; that is not a provider. Reuse existing JIR, typed call, publication lease and cache owners; implement actual supported provider route with strict refusal for absent provider and checked typed ABI/recursion tests. Do not invent a native availability flag or treat interpreter execution as generated native witness. | Require positive actual generated-code execution checksum/witness, provider and engine ID, code-cache generation/leases and safe deopt on admitted runtime. Honest unavailable native lane remains blocked. |
| A10/A12/A16 fixtures (795; scheduled matrix 729) | Matched fixture and SSpec source is present in the current release; qualify the exact oracles: A10 same JSON bytes/schema and extracted fields/errors, A12 fixed record/node allocation-traverse-release with declared live set/object count/value digest, A16 fixed total reduction at 1/2/4 workers where actually supported, deterministic combined result and real scheduling evidence. Do not claim sequential reduction as parallel or SDN as JSON. | Compare equivalent task/kernel timings, code/deployment bytes and named peak memory on admitted actual engines; A16 optional until correctness/worker semantics demonstrated, unsupported comparator and worker modes explicit. |

### Merged source and fixture ledger

These PRs were merged to release/1.0.0; their own source/component evidence is retained. None establishes whole-compiler or release-wide timing parity.

| PR | Landed scope | Remaining gate |
|---|---|---|
| [13714](https://github.com/ormastes/simple/pull/13714) | Verification TODOs 759–762 and lane plan | Actual lane work |
| [13716](https://github.com/ormastes/simple/pull/13716) | Native entry ABI admission restriction | Actual positive native provider/entry witness |
| [13717](https://github.com/ormastes/simple/pull/13717) | Typed host lifecycle memory counters | Admitted actual M00–M30 measurement |
| [13719](https://github.com/ormastes/simple/pull/13719) | Matched byte sieve and checked search | Integrated comparator execution |
| [13721](https://github.com/ormastes/simple/pull/13721) | [Target qualification](minimal_application_target_qualification_2026-12-02.md) and [integrated acceptance](performance_integrated_sspec_verification_2026-12-02.md) | Execute admitted target and integrated gates |
| [13722](https://github.com/ormastes/simple/pull/13722) | Native checked-array loop contract spec and fixture | Production safe optimization/admitted artifact timing |
| [13727](https://github.com/ormastes/simple/pull/13727) | Windows file-typed directory alias materialization test | Actual admitted producer and host build qualification |
| [13730](https://github.com/ormastes/simple/pull/13730) | Strict FP64 dot and runtime recursion fixtures | Integrated comparator execution |
| [13731](https://github.com/ormastes/simple/pull/13731) | Matched map and byte checksum fixtures | Integrated comparator execution |
| [13733](https://github.com/ormastes/simple/pull/13733) | Matched blocked FP64 matrix fixture | Integrated comparator execution |
| [13734](https://github.com/ormastes/simple/pull/13734) | Useful-output startup milestones and write-failure records | Actual admitted startup and exact output/error measurements |

Tracker rows 729, 730, 742 and 759–762 retain their integrated verification obligations; TODO795 now tracks qualification of the matched-fixture source present in the release, separately from the full scheduled timing matrix. Keep all unqualified rows open or blocked. Independently reviewed and verified source fixes can land without implying that subsequent integrated gates are completed.

## Compile-speed implementation and acceptance, 2026-12-03

Historical Linux Hello measurements were 38.429 s cold and 1.111 s warm for Simple, versus 9.269 s and 0.380 s for Go. The Windows RC68 serial closure observation was approximately 80 minutes. A bounded HIR run reached 403 of 1,759 modules. These observations cover different hosts and workloads. The partial run supplies a progress count only. Current release timing and completion remain open under [TODO738 and TODO755–758](../../../08_tracking/todo/todo_db.sdn).

Each owner first adds a modern executable SSpec scenario with a real fixture, a named step and a built-in assertion on observable output. Record the failing behavior or excess work on the baseline before changing production code. For optimizations whose semantics already pass, exercise a deterministic work counter that distinguishes the implementation. Use elapsed time in matched benchmarks only.

| Owner and dependency | Design | Differentiating acceptance |
|---|---|---|
| Closure discovery, independent | Index resolved imports once per compilation and traverse reachable modules with a visited set. Retain existing resolution precedence, cycle handling and deterministic order. | A diamond with a cycle visits each reachable module once. Compare resolved identities and emitted program output to the baseline. A missing reachable import retains its diagnostic. |
| Cache resume, agrees artifact identity with closure and demand owners | Reuse completed stages only after validating source, dependency fingerprints, producer, target and flags. Publish completed artifacts atomically. | Interrupt a fixture between stages and resume it. Assert exact output and reuse of completed unaffected stages. Edit a dependency, change flags and corrupt an artifact in separate cases and assert the affected work runs again. |
| Demanded modules, integrates after closure identities stabilize | Schedule lowering from reachable roots, including initialization, re-exports and implicit runtime dependencies. Preserve eager behavior when reachability cannot be established. | A fixture with an unrelated module lowers fewer modules. Its re-exported call and side-effecting initializer preserve exact output and order. Compare reachable error diagnostics. |
| Parser and HIR, independent fixture first | Profile representative modules, then remove measured repeated work at the parser/HIR boundary. Preserve source spans and per-module state. | Compare accepted HIR and error locations for nested syntax, malformed input and two inputs with identical module-local names. Assert a reduced count for the identified repeated operation. |
| Runtime and link, after cache-key agreement | Key reusable runtime objects by ABI, target, compiler, flags and runtime inputs. Relink when entry or link inputs change. | Build and run native Hello twice and after changing the entry. Assert expected stdout, exit status and link work. Change ABI settings and assert incompatible objects are excluded. |
| Phase profiling and optimizer, instrumentation first | Capture closure, cache, parse, HIR, optimization and link boundaries. Distinguish nested or overlapping spans. Select optimizer changes only from attributed work. | Compare normal and instrumented executable output and diagnostics. Exercise a known pass with optimization enabled and disabled. Assert phase presence, expected pass counts and correct output. |

Source owners can develop fixtures in parallel. The profiling owner supplies shared measurement definitions before interpreting lane results. Each owner submits a focused release PR with baseline and candidate evidence. An independent reviewer checks the exact candidate diff, public semantics and assertions before the merge owner lands it on release/1.0.0. Reconcile overlapping dependencies on the integrated revision before recording whole-build results.

The benchmark owner pins host, revision, producer digest, toolchain versions, target, profile, thread count and workload. Run without competing builds. Alternate baseline and candidate order, retain every sample, record repetitions, wall time, peak RSS or working set and artifact size. Separate fresh project caches with identical prepared toolchains, exact warm hits and a specified dependency edit. Verify executable output and exit status for every sample. Record limits, last completed stage and module count on timeout. Publish per-host medians and p95 with sample counts and keep [host admission and matched comparison gates](hello_build_cache_lanes_2026-12-02.md) open until actual runs complete.

### Cold Hello application with warm library cache

The release target is **at most 0.500 seconds** wall time to compile and link a cold Hello application against an admitted, warm library cache. Prepare the cache with the pinned producer, target, flags and dependency revisions, record its digest and mount it read-only. For each timed sample use a fresh application workspace and output directory. Supply the Hello source and confirm all application objects, intermediate representations and executables are absent. Disable application output reuse and record which dependency artifacts actually hit.

Start the monotonic timer immediately before launching the compiler directly. Stop it after successful compile and link to the new executable. Include compiler startup and linker execution. Run that exact executable separately and assert its expected stdout bytes and exit status. Retain raw per-run timings and flag every sample exceeding 500 ms. Report fully cold and unchanged-application cache-hit measurements separately. The target remains unverified pending an admitted run.

**Windows cache-resume TODO.** Record actual dependency hits, misses and invalidations and paired cold-application timings on Windows after the resume change. Preserve the producer and dependency cache identities with the evidence. [Windows cache-resume PR #13900](https://github.com/ormastes/simple/pull/13900)
## A11 CSR BFS checked reads

The retained Linux x86-64 P1 LLVM object `83b6ad4bb6d3b470e1469c3521c9a928233fe5f56cd5f275550abe2ed631cc17` contains six `rt_array_get` and two `rt_array_set` call sites in `main.matched_csr_bfs`. Three inner reads each call `rt_array_len`, `__simple_intrinsic_bounds_check`, and `rt_array_get`. GNU linker wrappers counted calls between entry to and return from the original Simple BFS. Input preparation, oracle construction and vector validation ran outside the counters. All four complete distance vectors matched the C reference.

| Vertices | Degree | Length calls | Bounds checks | Gets | Sets |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 1,000 | 4 | 12,251 | 11,374 | 10,499 | 875 |
| 10,000 | 8 | 192,501 | 183,749 | 174,999 | 8,750 |
| 100,000 | 4 | 1,225,001 | 1,137,499 | 1,049,999 | 87,500 |
| 100,000 | 16 | 3,325,001 | 3,237,499 | 3,149,999 | 87,500 |

Separate uninstrumented retained push-path measurements put Simple at 2.9093 ms versus C at 0.3134 ms for 10,000 vertices of degree 8, and 87.6077 ms versus 12.2942 ms for 100,000 of degree 16. These diagnostic measurements establish a target for investigation. The time attributable to bounds checks and the effect of a combined getter remain unmeasured.

**Implementation TODO.** Prototype a provider operation returning the same runtime word as `rt_array_get` after validating a generic read. Preserve the source-level trap for a negative index or an index at or beyond the current length, including the diagnostic and exit status. Validate the receiver once and retain representation-specific decoding and boxing. Test empty arrays, endpoints, alias growth, receiver replacement, packed doubles, tagged words and invalid receivers. Typed byte reads preserve their negative-index and sentinel behavior. Typed raw-word accessors retain their current result contracts.

Enable the operation only for a proven runtime array where MIR would emit `rt_array_len`, the generic bounds check and `rt_array_get`. Confirm the ABI in the selected C or PureCore runtime bundle and backend import path. Use the existing checked sequence for older bundles, unknown providers and unsupported backends. Validate dynamic negative and positive out-of-bounds cases in `compiler_checked_array_loop_spec.spl`. Before making a speed claim, inspect the newly compiled BFS object and rerun the four matched workloads against independent distance vectors, with counting and timing in separate processes.


## Reconciled source and qualification checkpoint — 2026-12-03

Source inventory pinned to release/1.0.0 commit `ac9ff6646ad46599ad87714af467f11c07350484`, with later independently observed #14029 target advertisement. The following merged PRs establish source changes, focused evidence or authored regressions within their own scope. They do not establish an admitted current FullCLI or measured end-to-end performance.

| Lane | Merged work since the source-first plan | Next actual verification |
|---|---|---|
| Strict native source JIT | [#13768](https://github.com/ormastes/simple/pull/13768): explicit backend-strict single-module zero-argument i64 entry via installed static Cranelift lane, returned-entry receipt, unsupported/compile-failure refusal | Provider-present and absent integrated execution, typed/capture/argument refusals and actual native witness. This narrow foreign-backed lane is not native parity for every provider; TODO730/742–746. |
| Frontend/MIR regressions | [#13796](https://github.com/ormastes/simple/pull/13796) nested conditional-arm iteration; [#13797](https://github.com/ormastes/simple/pull/13797) argument types through module-access lowering; [#14013](https://github.com/ormastes/simple/pull/14013) re-exported-enum global arrays | Current producer and integrated exact regression assertions; old producer failure remains historical, not cleared merely by merged source/tests. TODO725/762. |
| Startup and output | [#13798](https://github.com/ormastes/simple/pull/13798) startup argv snapshot reuse; [#13905](https://github.com/ormastes/simple/pull/13905) narrow checked descriptor output owner | Exact independent M00–M30/default-text outputs, argv errors, startup/closure and memory receipt on admitted emitted binaries. TODO726–728. |
| Compile speed / closure and publication | [#13802](https://github.com/ormastes/simple/pull/13802) skip empty-admission collection queries; [#13926](https://github.com/ormastes/simple/pull/13926) bounded runtime-object publication; [#13927](https://github.com/ormastes/simple/pull/13927) alias cardinality without dictionary copy; [#13937](https://github.com/ormastes/simple/pull/13937) requested inventory closure; [#13938](https://github.com/ormastes/simple/pull/13938) hosted discovery banner reuse; [#13982](https://github.com/ormastes/simple/pull/13982) skip disabled shared parser payload scan; [#13983](https://github.com/ormastes/simple/pull/13983) skip redundant closure scan; [#13986](https://github.com/ormastes/simple/pull/13986) unique resolver inventory keys; [#13999](https://github.com/ormastes/simple/pull/13999) cache fallback MIR entry search | Normal admitted compile/link, exact invalidation, source receipts and measured cold/warm/edit cohorts. No cumulative source speed claim. TODO738/755–758. |
| Stage3 cache continuation | [#13900](https://github.com/ormastes/simple/pull/13900) verified Windows parser-HIR resume, [#13988](https://github.com/ormastes/simple/pull/13988) refuse poisoned previous MIR ledger, [#14000](https://github.com/ormastes/simple/pull/14000) cross-revision HIR identity/registry contract | Actual current producer completion and cache-hit/miss/invalidation receipts; cross-revision source policy alone is not hit or timing evidence. TODO725/739/738. |
| Fresh Hello 500ms gate | [#13976](https://github.com/ormastes/simple/pull/13976): fresh executable acceptance with immutable preexisting runtime/library cache and trace; harness 38 controls and separate C run, no admitted Simple latency result | Every timed fresh application real compile-and-link sample <=500ms with distinct input/output identity, dependency cache hits and exact run output. Preserve cold full/warm exact/edit lanes and C/Go comparison. TODO738/736. |
| Checked array access | [#13799](https://github.com/ormastes/simple/pull/13799) require final symbol bindings for length-hoist admission; [#13998](https://github.com/ormastes/simple/pull/13998) preserve immediate wide-int encoding (runtime execution unverified); [#14014](https://github.com/ormastes/simple/pull/14014) A11 counted reads/negative generic index coverage; [#14017](https://github.com/ormastes/simple/pull/14017) LLVM signed branch fast-path for discarded guard, existing provider on failure, native extracted probe three valid/zero provider calls and six invalid exact diagnostic/exit controls | Real full compiler MIR-to-LLVM SSpec and newly compiled A11 object/run, checked negative/end/extremes, alias/mutation/lifetime and zero-trip. No bounds bypass. Emitted-code speed, paired p95 and memory unmeasured; TODO759/729. |
| ELF entry/optional DSO | [#14001](https://github.com/ormastes/simple/pull/14001): authored ELF64 emitted-object entry-section regression across x86-64/AArch64/RV64 | Actual SSpec unexecuted; per-function collection/executable-level closure and demand-selected libm/constructor/dead/weak/strong tests remain open. TODO761/732/731, no optional DSO production acceptance claim. |
| Target advertisement | [#14029](https://github.com/ormastes/simple/pull/14029): restrict static llvm-lib advertised targets to supported CPU object targets through the existing target matcher | Source audit covered all 20 CodegenTarget cases; authored SSpec still requires admitted runner. No GPU/Wasm/AVR/8086 false support, no target execution or performance claim; TODO732/735. |
| Interpreter | [#14007](https://github.com/ormastes/simple/pull/14007): iterate cached function index values during fresh call setup, no per-function redundant dictionary lookup; separate environments preserved | Integrated handle alternation/recompile/error/cleanup tests and timing pending; no claim of full historical index candidate acceptance. TODO760/730. |
| Matched algorithms | Exact release tree contains `test/05_perf/cross_language_suite/matched_json_records_spec.spl` (A10), `matched_alloc_u32_owned_spec.spl` (A12), `matched_parallel_reduce_pool_spec.spl` (A16), and their workload sources under `workloads/{json_records,alloc_u32_owned,parallel_reduce_pool}`. | Source presence is not execution or comparator/worker parity. TODO795 open: admit real fixture execution and verify exact JSON/errors, allocation lifetime/object oracle, deterministic actual worker scheduling. TODO729 scheduled matrix remains open. |

### Current host producer evidence and resource boundary

- **Windows RC68 historical continuation:** `host-stage3-cache-continuation-v1` pinned source `8dd47263f9d8f225c9de440cca2463bf1376f40e`, historical bootstrap-only producer SHA-256 `35ca37211f484d4cc687e0f0242daced83627add92d88a89ffefdcb66cb7c26f`. Retained `actual-hir-cache-hit-evidence/receipt.sdn` proves 382 actual adopted hits from 382 admitted HIR entries, 1,377 lowered of 1,759 modules, 1,310 stores and 61 refusals; 1,692 verified cache entries (382 + 1,310). The subsequent MIR worker timed out at 7,200s with 224 claims/seals, zero PASS/objects/run key; failed old producer and no reusable completed MIR rows. Prior source error regressions and poisoned-ledger protections merged, but the old producer run remains failed. No transfer of RC68 HIR to RC75 identity.
- **Windows RC75 alternate bootstrap-only producer:** historical source `c6a67125d50e955a2d8b9a46ebb64eaf06b487c9`, exact producer SHA-256 `7e957cf7999b891de91709f8f5b3837059bf17a4894a63a462d470315e20386a`, provenance SHA-256 `4f41c600760c80a7b87d2d62da40535bd630620567d819e3c7c2a78bbd2c46c0`, MSVC LLVM. Official historical Hello native object+link+run passed. Four focused object controls passed: IfChain 678 B, friend/internal export 730 B, enum re-export 2,058 B, typed pairing 2,256 B. The latter two initially refused memory and each passed one bounded resource-recovered retry; no semantic verdict from resource refusal. These are object controls, not current full CLI admission.
- **Current Windows preparation:** `msvc-rc75-cf0e00d6/prepared.sdn` pins source `cf0e00d6fc5b79b28a0ec46e73f6876b6d5f35c5` and fresh RC75 cache, canonical Stage3 dynload via dynlib, dry-run PASS. Actual compiler had not launched at preparation receipt. Sustained authoritative >=60 GiB free commit and physical headroom, no overlapping compiler/prewarm, required before launch. Independent 2026-12-03 16:31:42+09:00 sample observed 64.61 GiB free commit and 71.2 GiB free physical; a single recovered sample is not sustained clearance. Later release commits are excluded from that pinned source unless a new admitted projection is established. Local evidence owner: `C:/dev/wt-perf/remaining-host-bootstrap-20261202`, files `producer-rc75-msvc/selection.sdn`, `rc75-focused-controls/{receipt.json,resource-recovery-receipt.json}` and `msvc-rc75-cf0e00d6/prepared.sdn`.
- **RC75 warm-library Hello diagnostic, not current release:** private `C:/dev/wt-perf/rc75-hello-diagnostic-dcca2a55` initial attempt produced no Simple executable. First compile failed runtime source resolution; private prewarm `prime.sdn` records exit 3 under 696 MiB RAM/commit headroom versus 24,576 MiB reserve. C and Go outputs from that diagnostic cannot be paired with a missing Simple result or used to qualify 500ms. Retain that initial no-executable/resource-refusal outcome; the later successful historical diagnostic is recorded below, not current compiler admission or a 500ms qualification.
- **Linux hosted run [47010349769](https://github.com/ormastes/simple/actions/runs/47010349769):** head `e043093fca2537eaa867471b2de0805d80c67a24`. At the independently checked 2026-12-03 checkpoint, rung1 job 143926292202 SUCCESS, rung2 job 143944888215 FAILURE, rung3 job 144087281503 in progress. The rung2 owner investigation identified timeout in repeated semantic-inventory work under tiny batches; retain the failed rung and actual traces for focused correction. Rung3 in-progress is not a successor admission. Neither this historical head nor rung1 result qualifies the current release tree.
- **Windows hosted selected run [47032328107](https://github.com/ormastes/simple/actions/runs/47032328107):** exact head `95d9df62c3d8ac0f7646e20adf4da53c2c3e21b2`. Later independent checkpoint on 2026-12-03: MSVC selected rung1 job 144005083638 has actual Climb in progress. MSVC slow-rung1 through slow-rung4 jobs 144005083742, 144043859036, 144050757047 and 144058664759 each reported SUCCESS but their Climb step was SKIPPED. Neither skipped Climb nor in-progress selected Climb admits a producer.

All performance and integrated acceptance TODOs remain open or blocked at this checkpoint. Rebase only owned source work against current release, rebuild with a qualifying current-source producer, and measure real artifacts; do not wait on integrated runs to implement independent source corrections, nor mark authored regressions as executed tests.


## Subsequent Windows source and historical Hello evidence — 2026-12-03

Source inventory verified through release/1.0.0 commit `2ecae3342a0a62d772b16609346450160e94c2af`; these later landed changes strengthen the intended paths, not current host admission.

| Lane | Merged source | Required actual verification |
|---|---|---|
| LLVM COFF static host | [#14069](https://github.com/ormastes/simple/pull/14069) typed Windows object provider registration; [#14078](https://github.com/ormastes/simple/pull/14078) checked uncached LLVM COFF library route | Admit actual current compiler provider and executable, preserve ABI/target selection and exact normal link outputs. TODO725/732/762. |
| Hosted argv | [#14070](https://github.com/ormastes/simple/pull/14070) empty argv view when startup has no vector | Normal emitted M00/M10 plus actual argument-consuming fixtures, no fabricated arguments or unintended normalization. TODO726–728/762. |
| Compile/link control work | [#14074](https://github.com/ormastes/simple/pull/14074) skip host probes when shard floor cannot raise admission; [#14075](https://github.com/ormastes/simple/pull/14075) discover MSVC target CRT paths once | Retain exact admission/CRT selection and measure current cold application with warm runtime, cold full/warm exact/edit and attributed file/work-unit timings. TODO738/755–758. |
| PE attribution | [#14080](https://github.com/ormastes/simple/pull/14080) capture Windows LLD link maps with native reproduction receipts | Use emitted current maps to explain retained code/imports/initializers and audit loader compatibility, not extrapolate from experimental relinks. TODO727/732/762. |

**Historical RC75 fresh application / warm runtime diagnostic:** local receipt root
`C:/dev/wt-perf/rc75-hello-diagnostic-dcca2a55`. Subsequent `fresh-closure.sdn` records successful
compile and execution, elapsed **127.5075432 s**, source SHA-256
`0a54fa4984fbf8560d38bbb9cfd6671c41d17e49af0c16a0f0f8188376ea1181`,
artifact SHA-256 `a6098b2ca317724ed229f916a4928074d1010c31b5dd0e3e09b2e74c9307791e`,
stdout hex `77696e646f7773206e61746976652068656c6c6f0a`, empty stderr, exit 0.
`fresh-cache-witness.sdn` records 45 distinct used runtime object digests, zero object or key
modifications after launch: cache witness, not absence of application compilation. The historical
127.508 s observation exceeds the 0.500 s target; that target still requires admitted current
compiler and repeated valid fresh-app trials. Earlier resource refusal remains historical, not erased.

| Historical Windows Hello | Build seconds | Executable bytes | Direct-launch samples | p50 ms | p95 ms |
|---|---:|---:|---:|---:|---:|
| Simple RC75 (fresh app, warm runtime) | 127.508 | 15,360 | 30 | 1543.104 | 5367.658 |
| C / Clang | 11.958 | 114,688 | 30 | 1553.531 | 8973.104 |
| Go | 19.600 | 2,502,656 | 30 | 1656.639 | 7200.142 |

Raw controller receipts `interleaved-launches.csv` and `interleaved-launches.sdn`, build receipts
`c-receipt.txt` and `go-receipt.txt` own these observations. Host variability is extreme: Simple
27.871–7772.201 ms, C 131.536–9768.665 ms, Go 170.260–7206.382 ms. These are descriptive
direct-launch observations, not a reliable matched-speed ranking or startup-to-main measurement.
C produced CRLF while Simple and Go produced LF, so C is a separate default-text-API case.
File lengths are not fresh-install closure or RAM. Simple imports KERNEL32/VCRUNTIME140
and UCRT API sets; the raw PE map lists 7,680 B text, 4,608 B rdata, and 512 B each
data, pdata, tls and reloc. Go includes symbol/debug sections; stripping/build composition
was not matched. No memory, current release compiler or M00–M30 qualification follows.

**Strict startup composition prototype, not shipped compiler:** untimed external LLD replay under
`C:/dev/wt-perf/msvc-strict-startup-component-atii2pnx` with archived RC75 input, original archived
entry versus independent proposed C entry and guard. `standard.exe` 15,360 B versus
`strict.exe` 13,824 B (10% file reduction); both Hello exit 0. Strict mode refused environment
and split/joined forbidden flag forms with 125, accepted post-delimiter/hyphen application data.
Maps `standard.map`, `strict.map`, `link/response.txt`, source `entry.c`, `guard.c` and replay
script `C:/dev/wt-perf/hosted-strict-archived-component.py` preserve provenance. This is a
controlled archived component experiment; no current production CLI, performance, or general
argument-compatibility qualification. Verify actual integrated startup route and exact fixtures
before accepting size savings as shipped behavior.

TODO726–728, 732, 736, 738, 755–758 and 762 remain open. None of these source changes or
historical diagnostic results substitutes for current full host/compiler admission, matched
benchmark correctness or named memory measurements.


## Corrected ladder and bounded checkpoint diagnostics — 2026-12-04

The following source and documentation changes are verified in release/1.0.0 at
`c1d2707de5ec886535657c506e19cfd60b9ba488`. Earlier live-job observations above are historical
checkpoints, not current admission. These merged changes are independent of subsequent diagnostics.

| Lane | Merged work | Required acceptance |
|---|---|---|
| Stage3 cache transport | [#14086](https://github.com/ormastes/simple/pull/14086) restore fresh ladder cache from exact preceding rung | Prove retained objects, actual adopted hits, earlier reuse before provider HIR/MIR work, full native compiler completion. TODO725/739. |
| Hosted strict startup | [#14087](https://github.com/ormastes/simple/pull/14087) explicit extension-free startup for qualified Windows x64 applications; [#14095](https://github.com/ormastes/simple/pull/14095) argv publication checked against demanded initializer | Actual integrated strict and standard profiles, exact argv/initializer behavior and emitted PE closure; no broad OS/CPU support or speed claim. TODO726–728/762. |
| Hot file selection | [#14101](https://github.com/ormastes/simple/pull/14101) historical Linux per-file ranking in `compile_hot_file_optimization_2026-12-02.md`; [#14103](https://github.com/ormastes/simple/pull/14103) HIR call arity rows built in one parameter traversal | Historical seed-native lane has 1,716 unique complete file timings, but is not admitted pure-Simple attribution; use top20 as a hypothesis and measure actual admitted cold/warm/edit before/after. TODO738/755–758. |
| Publication diagnosis | [#14110](https://github.com/ormastes/simple/pull/14110) identify failed atomic file publication stage | Verify actual failure stage and success path without relaxing publication or authority identity. TODO725/762. |

**Corrected Linux ladder:** [run 47112955590](https://github.com/ormastes/simple/actions/runs/47112955590),
source `0420ce10fabb92ca4660f73a8b7b8132feb39ee1`, target linux-x86_64. Receipt
`C:/dev/wt-perf/remaining-algorithm-registry-evidence-20261202/linux-corrected-ladder-r2-r4-comparison.sdn`
corrects the physical-object interpretation:

| Rung / diagnostic artifact ID | Exit | PASS receipts/terminals | Paired current queue objects | Retained physical objects | Actual late native hits |
|---|---:|---:|---:|---:|---:|
| R2 / 15768776129 | 124 | 866/866 | 785 | 785 | not supplied |
| R3 / 15792371564 | 124 | 682/682 | 612 | 785 | 612 |
| R4 / 15817317399 | 124 | 771/771 | 696 | 785 | 696 |

All 785 retained object names and SHA-256 digests match across R2/R3/R4. There are **zero new
retained physical objects** in R3 or R4 versus R2. R4 has 84 more current queue pairs than R3,
not 84 newly retained objects. Transfer identity is correct, but native cache hits are discovered
after repeated full provider HIR/MIR work. All three attempts timed out; no successor compiler is
admitted. The partial checkpoint draft remains unmerged, and its prospective acceleration is not
a source or performance result.

**Six bounded historical checkpoint harness attempts, not six integrated acceptance specs:**
Windows RC75 root `C:/dev/wt-perf/rc75-checkpoint-45ef5860`: initial `build.log/result.sdn`
and materialized `closure-build.log/closure-result.sdn` failed with exit 1. The initial source
selection reported PRECLOSED_ALIAS_IMPORT_MISSING. Independent audited selection then found all 79
fixture files (`independent-closure-audit.txt`), but `audited-build.log/audited-result.sdn`
recorded MIR worker access violation 0xC0000005 before a module claim, no executable, 0 of 36
checkpoint assertions run. These are three failed Windows diagnostic attempts, not evidence that
the partial checkpoint implementation is correct.

Linux historical P1 root `C:/dev/wt-perf/remaining-algorithm-registry-evidence-20261202`,
`linux-checkpoint-0420-{build.log,result.sdn}` diagnostic timed out (124). Two further attempts
in `C:/dev/wt-perf/linux-checkpoint-0420-durable-20261204` retained evidence; producer SHA-256
`765d694965b856596ce25116f7609f4fa373f72aec81d6690592d984b4af143b` from `provenance.txt`,
source `0420ce10fabb92ca4660f73a8b7b8132feb39ee1`, 79 fixture files. Durable initial
`result.sdn` exit 124; resume `result-resume.sdn` exit143 (canonical-resume-refused),
no canonical admission. In total these three Linux and three Windows attempts exhaust the
bounded diagnostic allowance. No additional retry is inferred or authorized from this checkpoint.

**Resolved harness identity mismatch, not a cache validation defect:** exact
`semantic-environment-drift-evidence.sdn` in the durable Linux root compares
`closure-request-643-275546/request.v1` versus `closure-request-715-164738/request.v1`.
Selected records are byte-equal and immutable snapshot/source identity equal; changed fields are
source_inventory_digest, inventory_generation and selection_path. Both invocations explicitly
requested cold inventory initialization; generation advanced **+1**. Environment was the first
run-key mismatch, all other components equal, eight prior verified native capsule rows and zero
canonical adopted rows. Canonical rejection is correct. Future authorized warm continuation must
omit explicit cold-init on retained valid inventory, use canonical authority refresh and keep
all identity validation. No source change proven necessary by this mismatch, no seventh
validation attempt, no environment-key relaxation.

TODO725, 726–728, 738–740, 755–758 and 762 remain open or blocked per their existing statuses.
Historical diagnostics are neither current host admission, six executed modern acceptance specs,
nor algorithm/JIT/loader or runtime performance qualification.


## Native COFF component fidelity and performance — 2026-12-05

Source verified in release/1.0.0 at `f9447d56d30e2caa85fe61725c04468eebe090b0`.
The following source and native component evidence is separate from current full compiler admission.
All these native components used retained historical Linux P1 SHA-256
`765d694965b856596ce25116f7609f4fa373f72aec81d6690592d984b4af143b`,
`SIMPLE_FEATURES=coff`, fixed runtime composition and the same controlled input where compared.
The integrated release SSpec runner was unavailable; component fixture bodies/controls are not
integrated SSpec execution.

| Merged change | Actual component evidence | Next acceptance |
|---|---|---|
| [#14321](https://github.com/ormastes/simple/pull/14321) preserve instrumented COFF load configuration flags | 18 helper/control cases (six each x64/i686/ARM64), LLD comparison; earlier full replay unavailable at that checkpoint | Actual full emitted-image flags, ABI/security semantics; subsequent replay below does not certify all architectures. |
| [#14332](https://github.com/ormastes/simple/pull/14332) retain resolved weak fallback sections during COFF GC | Sealed RC75 47 objects + 18 libraries replay produced Windows Hello with exit 0. Pure PE 17,408 B vs LLD 15,360 B; 64 imports, 9 DLLs, 41 unwind rows and GuardFlags match; TLS alignment still differed. Diagnostic pure-link time 1,298 ms plus 950 ms prep. | Integrated normal output path and weak fallback/GC, exact emitted diagnostics, not general size/speed claim. |
| [#14337](https://github.com/ormastes/simple/pull/14337) align TLS members relative to template and record PE alignment | 17 real COFF object controls matched LLD across x64/i686/ARM64 on directory size, alignment/other flags and template extent. Final pure Windows Hello 17,408 B/exit0; one byte changed (offset 9550), TLS now 8-byte alignment, GuardFlags 0x100. | Actual integrated layout and selected target semantics; no claim that other geometry changed. |
| [#14341](https://github.com/ormastes/simple/pull/14341) reuse request-local COFF archive indexes across closure solves | Twelve interleaved fresh native component processes, identical 17,408 B PE, median pure link 1,407.99→1,029.91 ms and process peak RSS 212,370→168,408 KiB. Exact 29,933 distinct indexed names, 47 objects/18 libraries; inputs staged before timing; Windows Hello exit0. | Actual current compiler link closure, archive precedence/retry/unindexed-library SSpecs and cold/warm/end-to-end timing. |
| [#14351](https://github.com/ormastes/simple/pull/14351) reuse decoded COFF section header names during parsing | 20 alternating fresh native component processes, 47 root objects/13,910 headers/23,162 symbols, median parse 257.700→198.643 ms, process peak RSS 48,418→39,920 KiB. Separate 18-run whole-link trial 956.838→934.434 ms (overlap, not a whole-link win claim; discarded scan 958.135 ms). Exact output bytes; Windows Hello exit0. | Strict UTF-8/error/standard and bigobj name/string-table behavior through integrated SSpec and current pure native link. |

Local reproducible evidence roots (all under `C:/dev/wt-perf`):

- Guard controls: `coff-guard-closure-proof/component/main.spl`, `component.o`,
  `component-compile.log`, `component-link.log`, `link-component.py`; LLD references
  `coff-loadconfig-guard-controls-crzxz96l/`.
- Sealed replay: `rc75-map-only-5pp3h747/link.tar`, extracted
  `lld-sealed-inputs-_cpcud59/link/response.txt`;
  `coff-guard-closure-proof/{replay-final.py,sealed-final.log,default-pe.txt,sealed-final-pe.txt,pe-compare.py}`.
  Historical pure PE SHA-256
  `64dd2b035edc7557080cce17eeba8e4158c1a5bfe17e1a9e0f231ec51146f0e6`.
- TLS: `coff-tls-alignment-controls/{verified.txt,oracle.log,sealed-final.log,sealed-final.exe}`.
- Archive index reuse: `coff-pure-owner-profile/{retained-run.log,retained.exe,interleaved.log,bench.py}`;
  bench verifies every SHA; peak RSS is component process memory, not application running memory.
- Section name decode reuse: `coff-index-owner-round2/{interleaved.log,root-bench.log,names.exe}`;
  exact output parity and parse vs full-link boundaries retained.

The diagnostic pure linker improvements are real bounded component results, not current release
application build timing or the 500ms fresh-Hello gate. In particular the full replay used
archived inputs, not a fresh application compiling against an admitted warm runtime.

**Rejected runtime variants:** `coff-tls-alignment-controls/hist.txt` recorded 396 CPU samples,
including immortal-pointer registration (68), membership (61), raw persistent insert (48)
and core dictionary put (34). The controlled native Windows runtime registry experiments
`runtime-immortal-member-evidence-20261205/runtime-registry-optimization-results.sdn` used
nine randomized/interleaved independent direct processes per lane and exact outputs.
Direct-map, associative two-entry, single-entry hash reorder and persistent raw changes were
rejected because gains did not generalize to wider positive/miss/rehash workloads; baseline
and direct-map lock-free native controls recorded zero false negatives, not proof of broad
performance improvement. Accepted runtime source changes: zero. Do not trade lifetime or
thread-safety guarantees for a microbenchmark.

**Windows host checkpoint:** named run [47244177852](https://github.com/ormastes/simple/actions/runs/47244177852)
R4 was canceled (GNU evidence +18 HIR and +27 SPAB objects); automatic run
[47258768011](https://github.com/ormastes/simple/actions/runs/47258768011) R4 still active at this
checkpoint. Partial progress and cancellation are not successor compiler admission.

TODO725, 727, 732, 736, 738 and 762 retain existing open statuses. The current self-hosted
compiler, fresh 500ms compile target, independent M00–M30 output/closure/startup/memory,
matched algorithm suite and JIT/interpreter acceptance remain unqualified.


## A16 native worker return-ABI correctness gate — 2026-12-05

This is a concrete **historical native failure**, not a current compiler execution result and
not a benchmark ranking. The existing TODO795 owns A16 matched worker correctness, while
TODO729 owns the full scheduled algorithm matrix after correctness. Do not create a separate
duplicate task for the same acceptance. The related historical worker argument-kind and
f64 reducer issues are not evidence of this return-value contract being fixed.

Historical producer: Linux P1 from CI run [47112955590](https://github.com/ormastes/simple/actions/runs/47112955590),
SHA-256 `765d694965b856596ce25116f7609f4fa373f72aec81d6690592d984b4af143b`.
Fixture, pool and library source inventory archived from `9770568f` in
`C:/dev/wt-perf/linux-a16-worker-p1/source.tar`; genuine normal native-build runtime source
`0420ce10`. Exact ELF SHA-256
`fc131abb0a565b9a87c34fed8bc30d6b9b3a596b452479cca3135c465b1fd086`.
Native executable output and independent oracle retained under that root.

| Input count | Worker count | Expected checksum | Observed checksum | Correctness |
|---:|---:|---:|---:|---|
| 17 | 1 | 550226 | 550226 | exact |
| 17 | 2 | 550226 | 305877 | **wrong despite exit 0** |
| 17 | 4 | 550226 | 550226 | exact |
| 2 | 2 | 72961 | 19922 | **wrong** |
| 15 | 2 | 470597 | 276116 | **wrong** |
| 32 | 2 | 1011980 | 551989 | **wrong** |

`check.log` contains the actual 17-element results (exit 0, empty stderr, exact stdout);
`fingerprint.log` contains the additional two-worker input counts and partial sums. The
17-element result is exactly `270970 + (279256 >> 3) = 305877`, not a scheduling overhead
measurement. The same shift pattern accounts for the three additional wrong cases. The
historical disassembly witness `unbox-sites.txt` identifies the
`spl_pool_boxed0_task_dispatch` call to `rt_value_unbox_int`: the raw numeric callback result
collides with the tagged representation and is interpreted by the boxed adapter as a shifted
integer. Other counts and 1/4 workers happened to match; they cannot establish general
correctness. List the failing contexts and refuse matched timing until current correctness.

Current source inspected at release `9896ef13a238ce131d1e94444a5b43e1a5069dca`:
`src/runtime/runtime_pool.c` boxed0 dispatch (84–100), captured/legacy raw records (835ff),
state record (880ff) and scalar state submission (1016ff);
`src/runtime/runtime_thread.c` boxed-zero twin around 880;
`src/compiler/50.mir/_MirLoweringExpr/switch_operators_calls.spl`
`lower_lambda_value_for_type` around 10182 and Any/runtime_any boundary boxing around 10660.
Inspection establishes contract boundaries, not current emitted code. The explicit Any wrapper
experiment changing the shared extern to `fn()->any` failed compilation:
`multicore_green.spl:152:40`, dynamic callback lambda body has no admitted scalar effect adapter
(see `a16-any.log`). No executable or workaround resulted. Current producer unavailable.

Production requirement: distinguish raw native integer return from RuntimeValue return using
producer-proven, versioned ABI metadata, not low-bit value heuristics or assumed numeric ranges.
Maintain legacy direct/boxed contracts; the existing aligned raw zero-argument record supplies
itself as environment and owns no registered closure, while registered captures use a boxed
entry and original pin. The argument-bearing submission replaces the argumentless record rather
than supplying an entry/environment pair. The scalar state callback has its own one-argument
ABI and raw/boxed split; do not substitute it for a capture-owning zero-argument contract.
The original pin protects the registered closure, not all captured heap objects, so capture
lifetime across asynchronous submission and worker retirement remains a separate unresolved
requirement. Design evidence: `return-abi-design.md` in the retained diagnostic root. The
proposed design is not a landed implementation; no current return behavior or lifetime guarantee
is claimed.

Acceptance before performance: a current admitted source-matched compiler emits native worker
callbacks and both runtime twins correctly distinguish the raw/boxed ABI. Test exact independent
A16 oracle with 1/2/4 real workers and all failing counts above, signed/zero/low-bit-tag-collision
values, typed and boxed closure returns, direct legacy paths, captures surviving submission through
run/unrun/failure/retirement cleanup, and no dangling or double-retained capture ownership.
Require actual worker participation, exact stdout/exit and no fallback substitution. Verify
negative and positive controls in the modern SSpec path, retain artifact and receipt identities,
then measure matched throughput, memory and scaling. TODO795 remains open; current producer,
integrated SSpec and matched A16 speed are still unqualified.


## Current-source rejected Stage2 diagnostic retention — 2026-12-06

[PR #14583](https://github.com/ormastes/simple/pull/14583) landed Stage2 inspection retention.
[Linux smoke run 47559366075](https://github.com/ormastes/simple/actions/runs/47559366075),
attempt 1, built against source `bab8430a93a08801e2a6bfd18aff3df48e13d06b`. The full-entry
`compiler_cli_build` task timed out with 124. Its last recognized progress phase was
`load_sources` done 7,208/7,208, cached 0, failed 0. This proves the recorded load phase
completed; it does **not** identify which subsequent phase stalled or whether one had started.
The new retention route produced diagnostic artifact ID 15958578208 instead of losing all
candidate evidence.

Local retained artifact root:
`C:/dev/wt-perf/remaining-host-bootstrap-20261202/remote-47559366075/rejected-stage2`.
`diagnostic.sdn` declares schema linux-smoke-stage2-diagnostic-v1, status REJECTED,
diagnostic_only true, task/status as above, source commit and source snapshot SHA-256
`1a4ffd0464636ed739a00e9b00c29f572330c977a848ba0ba5d6d46d83288d6e`,
seed SHA-256 `a52f0b189a6b13fd3d40dc63e42878fb2275d5b4bcdc9bff6a982461e225fb0a`,
capsule identity SHA-256 `5aa6970116abb9b1503d25ee267817535d32fe4006946fcea0879e616790e0f7`.
These are receipt identity claims; the retained payload contains only `simple.rejected`
and `diagnostic.sdn`, no runtime capsule payload. Candidate file length 186,451,336 bytes;
independent SHA-256 matched receipt
`3d0b4d31e9888e3d9a5c1f4fcb87d3a549e92e8bbfb961f13e55eb2b269aee44`.

A corrected fixed-path private WSL capability probe (controller
`C:/dev/wt-perf/rejected-stage2-probe-47559366075.sh`, child logs
`/dev/shm/rejected-stage2-probe-47559366075-unique/{version.log,help.log}`) confirmed
ELF64 little-endian x86_64 EXEC unstripped. The earlier private-copy attempt did not run the
child because of a transport/setup problem; the corrected probe actually ran both children.
Version and help each exited 0; version printed `simple-bootstrap 1.0.0-rc.1`,
help identified Simple Bootstrap Compiler v1.0.0-rc.1 built from Simple source via staged
bootstrap, listed `native-build <file>.spl` and opt levels none/basic/standard/aggressive.
A final outer-controller CRLF exit error did not change the recorded child statuses.
This confirms bounded bootstrap CLI capability only, not full CLI admission or actual
native-build success.

Three separate actual private object-only diagnostics using the exact rejected candidate
failed before an object or recognized compilation phase:

- A01 standard one-thread exact fixture, empty cache: child exit 132 (SIGILL), no object.
  Separate C/Rust original oracle controls gave four exact matching results; no Simple
  timing/output claim. Evidence `C:/dev/wt-perf/rejected-stage2-a01-oracles/{source.tar,run.sh,build.rc,build.log,c.out,rust.out}`.
- A14 object-only: child exit 132, no object. Evidence
  `C:/dev/wt-perf/a14-rejected-stage2-20261206/{provenance.txt,result.sdn,build.log,run.sh}`.
- Independent two-module object-only cache prime: 132 before output or phase; elapsed
  0.07 s and process peak RSS 26,056 KiB were failed-invocation diagnostics, not compiler
  performance. Fresh application was not invoked. Evidence
  `C:/dev/wt-perf/rejected-stage2-private-object-cache-47559366075/{prime.status,prime.timing.txt,prime.build.log,identity.log,run.sh}`.

Actual signal catch on the same A01 candidate identifies the failure:
`rejected-stage2-a01-oracles/{a01-signal.log,a01-pc.log,sigill-environment.log}`.
Child SIGILL code 2, PC `0x2dde178` in
`app__cli__environment_variant_policy_sources_v1___empty_layer+0x1a8`. Disassembly bytes
`62 f1 fd 38 db 1d 06` begin an EVEX `vpandq ...{1to4},%ymm0,%ymm3`
requiring AVX512F+VL. The actual host reports AVX2/BMI2, not AVX512F; the ELF
`NT_GNU_PROPERTY_TYPE_0` note declares x86-64-baseline. Thus this specific rejected
candidate violates its declared ISA floor and cannot execute this native-build path on
the tested host. This is not evidence of a Simple language-semantic bug or a proven
source owner; origin of the emitted instruction remains under investigation. Do not
repeat the same crash without new evidence or use a stronger ISA host to conceal the
mismatch.

Required verification: identify producer/target-option provenance for the offending
object and enforce the declared portable baseline (or an explicit qualified higher-ISA
lane), inspect actual emitted/disassembled instructions and run valid baseline-host
negative/positive target-policy controls. Preserve exact rejected diagnostics separately.
Obtain a normal source-aligned admitted full compiler and verify actual next phase,
object/exit/hash receipts; never promote the rejected candidate, import unproven
capsule/cache identity, or infer a warm full-entry speed result from these failures.

TODO725 remains open. Current full self-hosted compiler, Stage3 handoff, compiler/library/MCP/LSP
smoke, fresh-app 500ms and matched algorithm/JIT/loader qualification are still unverified.


**Subsequent source correction, not rebuilt admission:** [PR #14642](https://github.com/ormastes/simple/pull/14642)
merged at release commit `e966121bff606e56acaa829e1f92bdd76af8d438`. The seed owner identified
the default artifact target policy choosing host-aware x86-64 v4 (or built-in v3) even for
transferable native objects. The fix sets portable artifact defaults to x86-64-v1 (other
architectures retain Default), preserves explicit Native/tier/retarget intent and leaves
JIT settings unchanged. Native CLI, SMF and LLVM/Cranelift object paths bind this policy,
and native object keys/global target fingerprint and producer identity invalidate prior
artifacts. The source change provides the correction to the observed baseline failure
mechanism; it has not yet produced a rebuilt seed or a new Stage2 compiler.

Exact target policy native Rust components passed 26 controls; cache identity/hash
component passed one control covering explicit V4/features/reset isolation. Independent
Clang same-mask kernel disassembly contrasted baseline SSE2 `pand xmm` with v4 EVEX
`vpbroadcastq ymm`; it is not disassembly of a rebuilt seed. Full seed build, integrated
Rust tests, source-aligned Stage2/Stage3 admission, actual baseline host native-build
execution and normal object/cache/ABI qualification remain required. Preserve explicit
higher ISA opt-in and unqualified rejected candidate identity; no current compiler or
performance pass claim follows from source merge or these component controls.


## U02 input viewport boundary — 2026-12-06

The canonical input widget emitted one row even for zero or negative viewport height,
including both prompt-fit and truncated-prompt paths. This violates the U02 resize boundary:
a collapsed region must not emit a row into a neighbor's allocated area. The scoped fix returns
an empty row array before measuring/shaping text when height is nonpositive. Positive-height
output, cursor and focus state retain their existing contracts.

`test/01_unit/lib/nogc_sync_mut/tui/input_viewport_bounds_spec.spl` adds two step-based
acceptance scenarios: all four nonpositive-height/prompt-width combinations; positive-width
row and cursor oracle, collapse/focus transfer, then narrow reopen with exact padded rows and
cursor. The integrated current release SSpec runner is unavailable; the executable source is
not claimed as run.

Actual red/green native component receipts (historical Linux P1 producer SHA-256
`765d694965b856596ce25116f7609f4fa373f72aec81d6690592d984b4af143b`, source archive
from release `72771496a3ba7bf7f18f42f065e42624932f25f8`, normal historical
core-c-bootstrap runtime source `0420ce10`) are under
`C:/dev/wt-perf/u02-input-viewport-20261206`.

| Diagnostic | Actual output and exit | Interpretation |
|---|---|---|
| `before-complete-result.sdn` | `collapsed=1,1,1,1\n`, exit 1 | Red: all four forbidden rows observed |
| `after-result.sdn` | `collapsed=0,0,0,0\n`, exit 2 | Scoped fix succeeds; broader list component fails before later checks |
| `after-diagnostic-result.sdn` | `collapsed=0,0,0,0\nrows=2,offset=0,selected=-1\nrow0=[      ],row1=[      ]\n`, exit 2 | Actual historical list state differs from independent selection/viewport oracle |
| `after-narrow-result.sdn` | `collapsed=0,0,0,0\nvalue=[abc],cursor=3\ninitial_rows=1\nprompt=[> ],value=[abc ],col=5\nu02 input component exact\n`, exit 0 | Narrow input guard and all positive/focus/reopen oracle checks passed |

The initial `before-result.sdn` is a failed setup (missing exact simd_crypto module;
no artifact), corrected by adding its actual source to `source-complete.tar`. No
source stub or fallback was used. `control*.spl`, `build*.py`, logs and emitted
artifacts retain the exact separate boundaries. Historical red ELF SHA-256
`da848ec41f28c7cd3bbf167e31b28f011f119834237e1c89bff2e5d9e0c58caa`;
narrow green ELF SHA-256
`0dffca8a11297a2c3ea94c62b7a15f4a700687277694d55f26a1653b9f2fb0f0`.
The controller bounded compile time and sampled aggregate process-group RSS; this is
component-build diagnostics, not product startup or running application memory.

The separate historical list component failure is **not** a proven current compiler or UI
source defect; retain the exact control and repro with current admitted compiler before
attributing it. No list source was changed. The U02 combined scene, real input delivery,
terminal diff writes, resize presentation, restoration and useful frame/startup/memory
qualification all remain open. Do not substitute this component test for U02 system acceptance.

### Tiny GUI U03/U04 focus receipt component (2026-12-06)

The bounded native control used the exact common/gui/pane sources from
`0cae8438a15941b2604571b432cd639b9f34f6c8` and retained historical Linux P1
producer SHA-256 `765d694965b856596ce25116f7609f4fa373f72aec81d6690592d984b4af143b`.
With button focus established, pointer-down on the text input returned
unsupported (3), focus index 1, changed false; repeated click likewise returned
unsupported. In a one-input scene, repeated Tab incorrectly reported changed true.
The red executable exited 1. A scoped event-dispatch fix reports successful text
input focus and marks pointer/Tab focus changes only for real focus transitions.
Green executable exited 0 with exact output and empty stderr: first Tab success,
pointer selection success/changed true, typed A, repeat success/changed false,
outside invalid/unchanged, and single-input repeated Tab success/changed false.
No other component actions change.

Immutable control and receipts: `C:/dev/wt-perf/tiny-gui-focus-evidence-20261206`
(`source.tar`, `control.spl`, `build.py`, `event-after.spl`, `before-result.sdn`,
`after-result.sdn`, build logs and ELFs). Red ELF SHA-256
`065206d0e19eba04464ca072a1621297e88fdb716977b1a98e6a21bffdfc5fc0`;
green `2f41402aac9162ad4e165af2c1f31f28b34719895de4b6202bcd2fb2812ec1e2`.
Diagnostic component build durations 73.605 and 72.530 seconds, sampled group
peak RSS 454652 and 454448 KiB, respectively. These are not comparative performance
qualifications. The new SSpec is pending execution on the integrated admitted
runner. A changed bit is not proof of actual redraw or presentation. Actual OS
input, useful-frame delivery, startup, closure and memory qualification remain open.

### U03 bounded useful offscreen content control (2026-12-06)

Selected source at `0388c330e460270f586f3b3c72aa0b7186deafc5`, retained
historical native Linux P1 SHA-256
`765d694965b856596ce25116f7609f4fa373f72aec81d6690592d984b4af143b`, one worker;
17 source-closure files. Exact Tiny GUI state/event dispatch, draw writer/software
backend and existing `TinyMemoryPresent` adapter, no competing renderer or OS window.
The fixture manually authors a matching 8 x 6 ARGB label/button stream, delivers
the result to a bounded memory surface and dispatches a synthetic click. This
does not test automatic UI-to-draw conversion or OS presentation.

Actual native output and exit 0, empty stderr:

```text
frame=0,0,1,1,48
pixels=-16777216,-65536,-1,-65536,-1
click=0,0,true
offscreen component exact
```

Checksum equality was checked; two 48-word pixel buffers have a logical payload
of 384 bytes (not measured process memory). ELF file 114992 B, GNU size
text/data/BSS 73977/2012/537729 B; DT_NEEDED libc.so.6, ld-linux-x86-64.so.2,
libm.so.6. These are historical diagnostic artifact attributes, not product
deployment closure. Compile elapsed 82.932 s and sampled aggregate compiler
group peak 543104 KiB, not application startup or runtime RSS. ELF SHA-256
`d1dd36400d588f1b2955fff2f12a9ef53fb1678294e4d3685f090e729c98726b`.
Retained source/control/build/receipt/artifact:
`C:/dev/wt-perf/tiny-gui-offscreen-evidence-20261206/`
(`source.tar`, `control.spl`, `build.py`, `before.log`, `before-result.sdn`, `before`).
Modern SSpec covers the corresponding component scenario but awaits execution on
the integrated admitted runner. U03 real input, automatic widget drawing,
presentation, lifecycle startup, deployment and memory measurements remain open.

### Hosted SDL array owner blocker and correction (2026-12-06)

The U03 selected Tiny memory-present component passes, but the canonical hosted
`window_sffi.window_present_rgba` bridge prerequisite had a real descriptor
mismatch. Historical P1 source component `a7ab41bb6d9fd09070e73d2df49e46c55b682d05`
built three source-closure files; SDL dummy init/create/destroy/quit succeeded
while a valid 2 x 2 Simple integer-array submission returned false (exit 3).
Actual disassembly shows `rt_array_new` allocating a native core array and
passing that same value through the window wrapper to a legacy `SplArray`
reader. The independent C raw view on the same original runtime_sdl2 object
succeeded. Retained historical evidence:
`C:/dev/wt-perf/tiny-gui-hosted-seam-20261206/` (receipt, build, control, ELFs,
raw-control.c, raw-result.txt). This isolates descriptor ownership, not an SDL
driver shortage.

Exact-source C red/green against base `503015bb15ae9e7c1c47b6f151bd8499b003a3a0`:
the existing native producer array layout is registered/tagged, even though the
legacy SDL C view expects items/len/cap. The corrected provider uses an owner-
validated, synchronous i64 read view, selected explicitly for the SDL object
when its runtime composition contains runtime_native (GNU and MSVC). Its
registered array owner handles tagged generic and packed integer slots, refuses
invalid types/descriptors, bounds checks reads, and never treats the array as a
legacy C struct. The existing legacy C and Rust raw view paths stay separate.
A read failure aborts before the window surface update. No new renderer,
global registry or public Simple primitive is introduced.

Actual C red exit 1 (positive tagged-array submission); final green exit 0
with exact pixel parity for generic/packed, rejected malformed shape,
null/noninteger/nonarray, overflow, unregistered freed array and stale window.
Existing legacy/raw C check also passed. New canonical fixture runner
`--sdl-core` executes both live checks and returned exit 0. Exact artifact
SHA-256 red `9d17d9805734eaec5dca55e1331d9ac327586dcbafcb3eb70ba722cb862592c3`,
final green `5dd336b56bad9994a2a020200b94e476810149b2ab20beb49e89d629408d1879`.

A separate retained Linux P1 diagnostic applies the same anchored source
changes to historical runtime 0420ce10 and explicitly sets the owner define
only for the SDL C translation unit (private compiler wrapper, not current
compiler admission). Native result exit 0, empty stderr:
`submission=true,bad_shape=false,destroy=true,stale=false,quit=true`.
ELF SHA-256 `31c41c2b56ed6e2f5e6c5c114a8382ef61c25cc418951670a3b070e66f0285c2`;
original red `2964438a4d5f9014a5d8d2f2fea7d624ef31b2cfc1d197f25c8f35e4548342bd`.
Actual owner symbol is present in the corrected ELF. Native diagnostic
compile 73.527 s, sampled compiler-group RSS 530476 KiB; not runtime memory.
Retained exact C source/control and runner receipts plus historical native
controller and artifacts: `C:/dev/wt-perf/sdl-native-array-owner-evidence-20261206/`.
The initial historical replay unchanged ELF was a controller patch-path error,
not a negative test of this corrected source.

Next U03 hosted bridge uses existing `TinyPresentPortV1` and the checked
canonical no-GC window SFFI owner, explicitly opt-in, not a second GUI stack.
Validate TinyRenderedSurfaceV1 and capability bits, enforce dimensions and
bounded reusable RGBA staging, map ARGB and RGB565 with exact pixel oracles,
propagate backend refusal and preserve owner-thread generation/lifetime and
resize rules. Count conversion/staging and the existing SDL temporary RGBA
buffer; dummy submission is not a real presentation milestone. Qualify the
current compiler/runtime capsule and host adapter with actual useful-frame
presentation, OS input, startup/deployment/memory metrics. These remain open.

## Baseline-ISA diagnostic and remaining performance gate — 2026-12-06

At release checkpoint `351c78f34142217db4582014918ce3b5fd50fe4b`, retain the
existing TodoDB dependency and open/blocked status for every affected row.
A source merge, component test or rejected bootstrap executable is not a release
qualification. Source/evidence references below extend, not replace, prior receipts.

| Existing gate | Latest bounded evidence | Still required |
|---|---|---|
| TODO725/739 (producer) | Exact Linux smoke 47595713519 source `3be3083f`, rejected full CLI build timeout124, MIR done0/4252. Retained diagnostic SHA `d8bb13a0b0916711971208c3cea2474bbc2984f15163f8813e3e0060b227a985`: version/help and separate object-only prime/fresh passed, unlike prior SIGILL diagnostic. #14777 adds optional rejected runtime-capsule retention. Next smoke 47627857821 exact `676eb35f` in progress at this checkpoint. | Admitted current compiler, authenticated matching capsule and compiler/lib/MCP/LSP gates; no promotion of rejected Stage2. |
| TODO736/738 (fresh app, warm library <=500ms) | #14766 same-project prime24.968 s/fresh24.513 s; two modules rebuilt and zero reused, unchanged greeting bytes/MIR/deps/resolution/layout but configuration-only witness mismatch. Trace-only nine subterms and formatter component 47 controls passed; no cache-authority change. Earlier historical P1 fresh4.8615 s was warm runtime only. #14775/#14776 source changes landed. | Exact next-producer subterm traces and proven unchanged user-library reuse, app miss, matching runtime/toolchain, clean direct build samples vs C/Go/Rust. Neither diagnostic is a 500ms pass. |
| TODO727/728 (minimal size/startup/RAM) | Historical Linux and Windows diagnostic minimal binaries, #14783 virtual/resident-page attribution. | Independently built current M00-M30 with exact argv/output, deployment union, direct startup, named lifecycle memory, both release profiles. |
| TODO729/795 (A01-A16) | Scope-specific historical native matched controls and rejected baseline A14 guarded dense object evidence #14761, checked partition source/test #14787, hosted strict word access leaf #14756. | Actual current matched algorithm execution, checked bounds and runtime representation/family proof, task/kernel/steady separation, A16 real provider witness, memory and scaling. No unsafe omission of checks. |
| TODO730/739/742/760 (JIT/interpreter/loader) | #14746 records historical Windows fallback, not executed native JIT. | Actual generated-code witness, promotion/demotion/fallback receipt, persistent process warmup, provider admission/loader correctness; current interpreter and JIT results unavailable. |
| TODO734/737 (Tiny UI) | #14778 offscreen useful-content control, #14782 Unicode scene JSON escape, #14793 SDL canonical owner correction; see detailed UI evidence above. | Actual useful presented frame/input and resize/restore, UTF-8 semantics across engines, profile closure, named memory and first-use latency. Dummy/offscreen submission not actual presentation. |
| TODO755-758 (compile-hot) | 51-module rejected Stage2 trace has paired MIR module timings (top `dsl_profile_catalog` 3732ms, `policy` 3592ms); workload failed one module. #14780 timing evidence, #14772 first-completion source. #14750/14755 selected-manifest ownership evidence/tamper refusal SSpec. | Source-matched admitted before/after top-ten and next-ten rankings; no per-function timing, no measured macro expansion attribution, existing size/import/macro/aspect proxies remain hypotheses. |

Raw baseline probe: `C:/dev/wt-perf/baseline-stage2-object-cache-result-47595713519/`;
formatter controls: `C:/dev/wt-perf/native-config-subterms-controls-20261206/`;
new trace controller prepared (not executed):
`C:/dev/wt-perf/baseline-stage2-object-cache-controller-47627857821/`;
MIR diagnostic: `C:/dev/wt-perf/jit-route-attribution-20261206/mir-scale-47595713519/tmpfs-result/`.
Current integrated release targets remain unqualified. Do not infer duration or
success for next remote stages from prior component results.

### U03 optional hosted Tiny presentation adapter (2026-12-06)

The selected hosted adapter implements the existing TinyPresentPortV1 in
`os.compositor.host_services.tiny_sdl2_present`, without a Tiny-core dependency
on hosted SDL or a second renderer. It borrows the caller-owned canonical
Window/event-loop generation, binds bounded reusable i64 RGBA staging,
validates TinyRenderedSurfaceV1 and capability bits, and checks shape before
begin and finish. Full-frame submission is explicit, not partial damage.
It rejects an old shape after resize, requires a new bind, and propagates
the canonical checked SDL boolean. No eager provider is added to base profiles.

Exact current selected source base 0644d43c9b31d430f23a5c4f19701c123410e95a and staged adapter; retained
Linux P1 SHA-256 765d694965b856596ce25116f7609f4fa373f72aec81d6690592d984b4af143b,
historical runtime0420ce10 with the same anchored owner correction and final
private spl_array_i64_view_checked name from merged #14793. Only the SDL TU
gets the explicit native-array owner define through the private diagnostic
compiler wrapper. This is not current compiler admission. Selected closure
14 files, one worker, final build 78.550 s, sampled group peak 624496 KiB
(compile diagnostic, not application memory). Final ELF 122232 B, SHA-256
4a331fa1745aed28104a9edf48515dbe0b75e2d646bc2ff8577ddfda9b103c52;
DT_NEEDED libc.so.6, ld-linux-x86-64.so.2, libm.so.6. SDL2 is an on-demand
dependency in this fixture, not omitted from total deployment accounting.
Executed under SDL dummy, actual exit 0 and empty stderr:

`	ext
argb=0,0,305419904,305419904
rgb565=0,0,16711935,16711935
rejection=2,1,2,1,2,0,5,true
tiny hosted bridge exact
```

This checks exact RGBA conversion from real software-rendered ARGB and
RGB565, valid native submissions, unopened/duplicate transaction,
excessive damage, corrupt pixel count, resize mismatch, explicit rebind,
destroyed-window generation refusal and caller quit. The 2 x 2 staging
array holds four i64 words (32 logical bytes); renderer holds four i32
words (16 logical bytes), SDL owner has a temporary RGBA allocation.
No lifecycle RSS claim. Provider false is mapped to explicit failure,
but was not forced after a valid preflight; the earlier SDL prerequisite
control separately exercised provider rejection. Actual desktop
presentation and OS input remain open, and the previous useful offscreen
label/button control does not prove actual window scanout.

Retained exact source/control/adapter, actual build and receipt, ELF:
C:/dev/wt-perf/tiny-hosted-present-evidence-20261206/
(source.tar, adapter.spl, control.spl, history-edit.py, build.py, none-fixed.log,
none-fixed-result.sdn, none-fixed). Provider-free modern SSpec admission cases and
composition checks await the integrated admitted runner. Real host
lifecycle/startup/deployment/memory qualification stays open.
The first guarded push rejected four noncanonical return nil sites; these now
use the correct None optional return. The modified native fixture passed again.
Original failed guard is retained as failed-guard-nil.log.

### U03 native X11 drawable useful-frame and close lifecycle diagnostic (2026-12-06)

The merged optional hosted Tiny adapter now has a bounded native X11
drawable observation, clearly separate from SDL dummy submission. Exact
selected source base `f4a54aa8efae697111eb54e88b99849ab7c5bab5`, retained
Linux P1 SHA-256 `765d694965b856596ce25116f7609f4fa373f72aec81d6690592d984b4af143b`,
historical runtime0420ce10 with the anchored merged native-array owner
correction (final private name) and its explicit SDL TU define in the private
diagnostic compiler wrapper. Current compiler admission remains open.

The held first-frame fixture uses an 80 x 60 canonical Tiny GUI state with
one button labeled A, explicitly authored matching TinyDrawStream background,
rectangle and monochrome glyph, TinySoftware2D, and the existing hosted
adapter. It is not automatic widget-to-draw conversion. Actual independent
X11 observer (WSLg DISPLAY=:0; SDL_VIDEODRIVER=x11) identified only the
launched process PID, exact title, and IsViewable 80 x 60 window. Revalidated
identity and read only that drawable via XGetImage/XGetPixel; did not read
root or other windows' pixels. Exact observed RGB:

| Coordinate | RGB |
|---|---|
| (5,5) background | 0,0,0 |
| (12,12) button | 255,0,0 |
| (35,24) label glyph | 255,255,255 |

The server drawable observation occurred 48.646 ms after controller launch
timestamp (one diagnostic observation, observer and polling overhead,
uncontrolled cache state; not a startup qualification). The observer sent
only the window's advertised WM_DELETE_WINDOW protocol to that exact
window. Application observed the canonical host close event and exited
successfully, empty stderr:

```text
frame-submitted=red
host-close=true
cleanup=true,true
```

ELF 130240 B, SHA-256
`3c90a06bc33107d0fea0ec3ed26ccff608becc5c3626745084b07cced50f5678`,
17 source-closure files, build 87.773 s, sampled compiler-group peak 640100
KiB. Compile diagnostics are not runtime memory. This is actual native
X server drawable content and host close-event evidence, not physical
display scanout or external presentation timestamp.

Separate native click diagnostic retains the unmet input gate: same
source base and historical producer, 19 source-closure files, ELF 137416 B,
SHA-256 `0c7608f93c0e08ac31184fe57e363f5f1201bdac74e5eb8d456634c15cd412bc`.
Both targeted synthetic ButtonPress/Release attempts (selected event masks
and NoEventMask-to-creator) matched the owned window and returned send
success, but the application did not accept a click and no green update
was observed. Both showed the exact first red drawable and clean destroy/
quit yet exited 10 by the click fixture's contract. No actual host click
acceptance or current compiler defect is claimed; a component event is a
different observation. No global XTest/input or foreign window access.

Evidence `C:/dev/wt-perf/tiny-u03-x11-observer-20261206/`: source.tar,
control.spl and first-frame-control.spl, history-edit.py and build.py,
native and native-first-frame ELFs, native-result.sdn and
native-first-frame-result.sdn, observe-button-mask.py/observer-button-mask.sdn,
observe-noevent-mask.py/observer-noevent-mask.sdn,
observe-first-frame.py/first-frame-observer-receipt.sdn. Modern SSpec owns
the matching scene/frame/component-click oracle but awaits the current
integrated admitted runner. Actual click, automatic widget drawing,
physical presentation, current lifecycle startup/deployment/memory
qualification remain open.

## Integrated retained Stage2 continuation and next verification checkpoint — 2026-12-07

No current admitted release compiler. Linux smoke run `47656618817`, exact
source `3d830617f3b12c4a1a5bdb0c38fce6054ee97f5a`, original CLI124, same-run
continuation campaign deadline124 after 5285.84 s; retained candidate
`335c9cb830129a3139f10ae7a2dba1eb20176c5590f69e26f081c13aeca94821`
(187102832 B), exact matched runtime capsule, both **REJECTED diagnostic-only**.
No Stage3/4 handoff or test runner admission. Retained artifacts and receipts:
`C:/dev/wt-perf/remaining-host-bootstrap-20261202/remote-47656618817/`.
#14986 adds continuation progress reporting, not a passed gate.

The opt-in final-leaf V2 three-build controller (`C:/dev/wt-perf/post-mir-v2-stage2-result-47656618817/`)
validated exact executable and capsule lineage, version/help exit0; sole prime
failed exit1 in 6.1953605 s after HIR/MIR 2/2, weaving complete, and
`aot:native_session_open:ok`, effective release LLVM. Broad plain-route guard
refused; no executable, app-edit or library-edit run, no actual library hit.
#14987 (`c06f47a54f5f1bb0e6f45fe54e7b6db529fcc887`) corrects the ordinary
versioned builtin LLVM route using the live canonical loader origin, exact
owner/generation/token, normalized x86_64 request and canonical admitted
receipt. Dynamic/injected/closed/substituted providers remain refused.
The other 17 route conditions retain their rejection policy with bounded
reason codes. Exact independent source review and 16 local blocking guards
passed; actual new SSpec and integrated candidate hit remain **unrun**.

Independent strict V1 attribution on the same settled candidate image
(`C:/dev/wt-perf/stage2-3d830617-warm-image-47656618817/receipt.md`,
`roles.log`, `receipt.log`): prime fib 3030 ms (3 coordinator + 1 worker SHA
reads), independent fresh dot 2629 ms (2 coordinator + 1 worker SHA reads,
561308496 B counted), rebuilt1/reused0 each, object-only single observations,
not full-link or suite timing. #14989 (`f4750f2307436172f4bb7702d96512bb93f93b1a`)
implements same-caller digest handoff; ten component controls prove 2→1 reads
for that pair, fallback preserved. No additive speedup or integrated build
saving is asserted. Actual prior warm-C full application 6.0471 s still reused
zero user modules; C/Rust reference 124.782/123.136 ms from prior exact lane;
Linux Go unavailable there. The ≤500 ms fresh-app/warm-user-library gate
requires actual unchanged greeting object digest, inode, mtime, hit witness,
fresh app output, and edited-library invalidation on a rebuilt producer.

The A01–A16 plan baseline includes historical native components and normal
retained Stage2 applications (see primary plan §§8.7–8.20 and
`doc/09_report/compiler/a*_retained_stage2_application_2026-12-06.md`,
A09 native Stage2 report, A10 phase-isolation report); these modes must not
be merged into one release qualification. #14918 opt-in callback ABI
corrects A16: original retained program failed 8/36 sums; corrected
component relink passed 36/36. Both C providers and retained Rust control
validated their declared ABI behavior; no current integrated A16 timing.
#14925 hosted decimal component passed 50,125 controls; A10 normal
JSON/task and fixed grammar qualification remain target-specific.
#14928 six native startup variants, 1010 correct warm launches, report exact
bytes and completion latency only; no cold/useful-output qualification.

All prior TodoDB statuses unchanged. Next verification sequence: single
full-default Linux smoke from the integrated reviewed source with retention
of rejected candidate and matching runtime if necessary, established
same-run continuation and progress receipt; no simultaneous intermediate
smoke. Only an admitted product compiler qualifies SSpec, native/JIT/interp,
MCP/LSP, platform matrix, UI presentation/input, startup/memory and
≤500 ms warm-user-library target. Retained diagnostic artifacts can
exercise exact targeted controls but cannot establish that admission.

### Checked byte reads and writes remain open (TODO 759)

In the retained 676eb35f A03 sieve, the three marking sites call
`rt_array_set` with tagged integer arguments after a discarded bounds guard.
The summary calls `rt_bytes_u8_at` without a separate panic guard. A native
control linked the 53 individually SHA-256-verified C runtime objects from
the application's final link capture 10183. Across all 256 bytes, generic
tagged and typed raw writes agreed when each received its own argument
encoding. On packed byte storage the same argument 448 stored 56 via the
generic setter and 192 via the typed setter. The typed operations accept a
negative index and return zero for index 2 on a two-element array. On a
one-element packed f64 array at index 1, the bounds guard first exited 1
with the index/length panic. Entering the C typed setter first exited 70
with the element-type error.

Qualify reads and writes separately. Require a discarded dominating guard
on the same receiver, canonical length and index, with no intervening
effects. Confirm exact linked provider behavior, raw/tagged argument and
result conventions, fallback, mutation and first failure. Compiler-produced
controls must cover ordinary and packed layouts, aliases and lifetime,
negative/out-of-range indices, invalid handles, wrong kinds and noninteger
values. Preserve standalone lenient reads. Full application timing remains
pending these controls.

## A09 Adler32 native object-stage probe control (2026-12-07)

Run 47656618817 supplied diagnostic compiler
`335c9cb830129a3139f10ae7a2dba1eb20176c5590f69e26f081c13aeca94821`
from source `3d830617f3b12c4a1a5bdb0c38fce6054ee97f5a`. Each arm rebuilt
the same module from a fresh tmpfs project with a Linux-local PATH. The
configuration change set `SIMPLE_RT_OBJ_CACHE_DIR` to a new private writable
directory. The table counts traced child argv and uses the compiler's clock
from native session open through post-codegen collection.

| Runtime-object cache directory | clang-18 --version | clang-18 -c | Internal span |
|---|---:|---:|---:|
| No explicit directory | 2 | 1 | 172 ms |
| Private writable directory | 1 | 1 | 141 ms |

Both builds exited zero and produced the same 2,024-byte object, SHA-256
`26df4fd83ee6d774dbcea8c9976537f73532f20b0a39c8dc7a596a8b2c5183e2`.
The writable directory contained a `simple-tool-runs-stat-v2` entry for
`/usr/bin/clang-18` whose SHA-256 matched its separate seal. The single
traced observation per arm establishes one fewer version probe in this
object build. Whole-build latency, compiler admission and the 500 ms
fresh-application target remain open.

Local receipts under `C:/dev/wt-perf/` are
`stage2-3d830617-a05-native-phase/receipt.md` and
`stage2-3d830617-a05-native-phase-disk-memo/receipt.md`. Each directory
retains the child argv and emitted object. The second also retains the
memo and seal under `keys/`.

## Plan 3 TODO 759 Linux aarch64 native checked-array receipt (2026-12-11)

Audited the TODO 759 checked-byte contract in
`src/compiler/60.mir_opt/mir_opt/bounds_check_elim.spl`
(SHA-256 `737ffafedbfab55e5778de624126d718504a413037242de8047eb67a20e9aa92`,
base commit `7dfdc5d890bcc08165a690383caa75f53a71683d`; no source defect found)
and added 5 differentiating unit test cases to
`test/01_unit/compiler/mir_opt/bounds_check_elim_spec.spl` covering:
1. Dominated `rt_bytes_u8_at` after canonical `rt_array_len` + `bounds_check`
   (same-block, cross-block, and counted loop) rewriting to
   `rt_typed_bytes_u8_unchecked`.
2. Standalone unguarded `rt_bytes_u8_at` staying guarded (lenient `0` on OOB).
3. Intervening `rt_typed_bytes_u8_push`, foreign alias callback, receiver
   rebind, index mutation, and non-canonical `rt_string_len` invalidating the
   proof and keeping `rt_bytes_u8_at` guarded.
4. `rt_bytes_u8_set` never stripped of its dominating `bounds_check` (and
   loop versioning preserving the checked fallback loop order so exit `1`
   precedes `F64_PACKED` exit `70`).
5. Address-taken array (`MirInstKind.Ref`) suppressing unchecked byte rewrite
   in both block and loop paths.

### Compiler, artifact, and diagnostic test receipts

- **Host:** Linux `aarch64` (`Linux thor 6.8.12-1021-tegra`)
- **Stage-3 self-hosted native compiler:** `/home/yoon/dev/simple/bin/simple`
  (`48468984` B, SHA-256
  `ffd2e43618884402d13a46895a3d9c4369015f5a6ecba1900bdc92e72235f857`)
- **Diagnostic seed interpreter:** `/home/yoon/dev/simple/bin/local/simple`
  (`63760408` B, SHA-256
  `7822808ad2d75b965c97dd664b3e09a27851706bbff5c831641322e1e57ebe8d`)
- **Fixture source:** `test/03_system/app/compiler/feature/fixtures/checked_array_loop.spl`
  (SHA-256 `2c7b3a92727accd5f5cb1383821152c2fb1341301c4f4732ba7765afb88eb534`)
- **Native executable:** `/tmp/plan3_todo759/checked_array_loop` (`74920` B,
  SHA-256 `0b4c15d3db4e6ad94334fec5d28b40abec1a89e82c8f9407121d1f7c7a8c15e2`),
  built with `SIMPLE_LIB=/tmp/wt-plan3-todo759/src /home/yoon/dev/simple/bin/simple native-build --source /tmp/wt-plan3-todo759/src/lib --cache-dir /tmp/plan3_todo759/cache test/03_system/app/compiler/feature/fixtures/checked_array_loop.spl --output /tmp/plan3_todo759/checked_array_loop`

| Check / Mode | Result | Notes |
|---|---|---|
| `test/01_unit/compiler/mir_opt/bounds_check_elim_spec.spl` | `19 passed, 0 failed` | Diagnostic seed `--mode=interpreter` (includes 5 new TODO 759 cases) |
| `test/01_unit/compiler/backend/llvm_bounds_guard_spec.spl` | `2 passed, 0 failed` | Diagnostic seed `--mode=interpreter` |
| `test/01_unit/compiler/interpreter/mir_interp_bounds_check_spec.spl` | `6 passed, 0 failed` | Diagnostic seed `--mode=interpreter` |
| Native `checked_array_loop` `read ""` / `A` / `abc` / `é` | `0` / `65` / `294` / `364` (all rc `0`) | Empty stderr |
| Native `checked_array_loop` `grow ""` / `alias-grow ""` / `replace ""` | `6` / `6` / `1` (all rc `0`) | Empty stderr |
| Native `checked_array_loop` `oob` / `extreme-low` / `extreme-high` (`""` and `abc`) | `0` (all 6 rc `0`) | Empty stderr |
| Native `checked_array_loop` `negative abc` / `negative ""` | `99` / `0` (all rc `0`) | Empty stderr |
| Native `checked_array_loop` `word-oob ""` / `word-oob abc` | rc `1`, empty stdout | Stderr: `error: semantic: array index out of bounds: index is 0 but length is 0` / `index is 3 but length is 3` |
| Native `checked_array_loop` `word-negative ""` / `word-negative x` | `11` (rc `0`) / rc `1`, empty stdout | `x` stderr: `error: semantic: array index out of bounds: index is -1 but length is 3` |
| Native `checked_array_loop` no-args / `unknown ""` | rc `2`, empty stdout/stderr | CLI usage guard |

### Remaining qualification boundary

Full admitted Stage-4 `compiler_checked_array_loop_spec` execution and paired
A03/A11 timing/memory benchmarks remain open and still await TODO 725 host
compiler admission.
