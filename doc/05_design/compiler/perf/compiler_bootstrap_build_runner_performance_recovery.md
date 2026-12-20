# Simple — compiler, bootstrap and build-runner performance recovery

**Repository review:** 2026-11-29 · `ormastes/simple`, `release/1.0.0` source samples and repository-wide recent commit history.\
**Status:** Proposed architecture and execution plan. The baseline campaign is pending.\
**Objective:** Restore Go-like development iteration speed, bound clean self-hosting cost, eliminate silent fallback and redundant compilation, and make performance regressions reproducible.

## 1. Findings and evidence

The historical fast baseline must be recovered from a known-good revision and measured on the same hardware with the same workload. Do not claim a current speedup until the campaign runs. The following are source observations or historical commit reports, not measured current bottleneck percentages.

| ID | Observation | Evidence | Priority |
|---|---|---|---|
| PERF-01 | A MIR shard historically held the whole HIR closure. About 1,650 modules were priced at 25.2 GiB per worker; small CI hosts had to reduce parallelism. | [Worker price change](https://github.com/ormastes/simple/commit/528350d8e966781b4ae1a8e3ac493c956a443310), [CI ladder memory](https://github.com/ormastes/simple/commit/c549a2cff105c208ced33a393850198d519f5955) | P0 |
| PERF-02 | Interface-only HIR residency is implemented as an opt-in. Source comments describe persistent heap promotion and no reclamation; generic, const and inline bodies must be retained. | [HIR residency](https://github.com/ormastes/simple/blob/release/1.0.0/src/compiler/80.driver/driver_mir_shard_hir_residency_v1.spl) | P0 |
| PERF-03 | Forced one-job paths in Stage 3 resume and Stage 4 continuation were made loud; verify whether their underlying restrictions still apply. | [Serial diagnostic](https://github.com/ormastes/simple/commit/8a9a8a87affc81f7e6068f57985bdd04ce36d9fe) | P0 |
| PERF-04 | Warm `.fpc` read-back caused Windows worker access violations. Cache-disabled configuration is a workaround, not a recovery. | [Cache/sharding pass-through](https://github.com/ormastes/simple/commit/2bd7605562d4d82b97e969c59b021ce5365c88b3), [Stage 4 pass-through](https://github.com/ormastes/simple/commit/d1e6d502944b3f9bf03cce831a7691abe64a0e7b) | P0 |
| PERF-05 | Cache scope formerly depended on PID/time in source-less deployments; fixed to use executable identity. Prevent recurrence. | [Frontend identity fix](https://github.com/ormastes/simple/commit/3e5b52802822364d00f6edc072c84b9dcc90e7fa) | P0 |
| PERF-06 | Build/runner exit-code, environment and flag forwarding bugs were fixed recently; settings may diverge between entry paths. | [Runner fix](https://github.com/ormastes/simple/commit/3616eba520fa5a851013d86b195261adc84b7c71) | P0 |
| PERF-07 | Per-file route is now in release config (`stage3_file_workers: 1`), while the bootstrap options guide still contains an older `0`/shard-default statement. | [Config](https://github.com/ormastes/simple/blob/release/1.0.0/config/bootstrap.sdn), [Guide](https://github.com/ormastes/simple/blob/release/1.0.0/doc/07_guide/tooling/bootstrap_options.md), [Default route commit](https://github.com/ormastes/simple/commit/9a4883364226fa9e908dde10c6d97e39df99fd4b) | P0 |
| PERF-08 | `file_worker_inc_reuse_lookup_v1` reads the reuse file and `file_worker_reuse_find_v1` scans and splits it each lookup. If used per claimed unit over N entries, total work is O(N²) with large repeated I/O/allocation. Call frequency and contribution require profiling; not proven dominant. | [Reuse lookup](https://github.com/ormastes/simple/blob/release/1.0.0/src/compiler/80.driver/driver_build/native_file_worker_reuse_v1.spl) | P0 candidate |
| PERF-09 | `task_runner_ready` scans pending tasks and checks dependencies, with an existing indexed pending cursor. A blocked early task can still cause repeated scans. | [Scheduler](https://github.com/ormastes/simple/blob/release/1.0.0/src/lib/common/task_runner/scheduler.spl), [Execution schedule](https://github.com/ormastes/simple/blob/release/1.0.0/src/lib/common/task_runner/execution_schedule.spl) | P1 candidate |
| PERF-10 | `builder_cli_persist_v1` encodes the state and atomically writes `journal.sdn`; dispatch invokes it before process launch. If encoded state scales with tasks, N dispatches can incur quadratic serialized bytes. Measure encode/write/fsync separately; durability must remain intact. | [Build runner CLI](https://github.com/ormastes/simple/blob/release/1.0.0/src/app/buildrunner/cli.spl) | P0 candidate |
| PERF-11 | Unsharded MIR fallback was historically associated with a ~100-hour path; eligibility refusal reasons were added. | [Fallback diagnostics](https://github.com/ormastes/simple/commit/53f38813e71c8864be48d54b4e3b187db466953b) | P0 |

## 2. Recovery principles and acceptance metrics

- Optimize wall time on the critical path, useful work, memory per unit and warm rebuilds independently. Never treat fewer checks, omitted modules, disabled caches or skipped stages as a speedup.
- Default compiler remains low overhead. Heavy profiling, allocation tracing, static complexity analysis and exhaustive verification run in diagnostic/lint/CI mode. Required semantic safety, build correctness and authority checks remain in normal mode.
- Prefer per-file source-to-object as the ordinary lane, grouping by SCC/package only when needed for semantic cycles or to amortize cheap tasks. Cache reusable interfaces separately from bodies. Whole-program optimization is an explicit optimization profile, not a hidden default.
- Reuse existing MDSOC+ component boundaries and task runner. Do not create an independent build scheduler, cache, profiler or diagnostics framework.
- Build performance budgets below are proposed starting thresholds, to ratify after baseline capture; they are not claims about current timing.

| Metric | Proposed gate |
|---|---|
| Minimal native compilation | Existing `minimal_native_compile_perf.spl` p50/p95 and RSS budgets preserved; compare by producer/host/profile |
| No-change native build | Exactly zero parse/HIR/MIR/codegen/link tasks (existing work counter receipt), unless explicit verification requires work; fast-path p50 target <= 1 s for a warm representative local closure, <= 3 s for the full CLI closure subject to baseline |
| Private body-only edit | Rebuild owning unit, necessary body-sensitive consumers and link only; no unrelated units; p50 target <= 5 s for representative small edit |
| Interface edit | Work confined to actual reverse dependency closure; unaffected object digests unchanged |
| Phase 3 host-only clean | Initial recovery target <= 50% of current reproducible median, then <= 1.2× known-good normalized historical baseline on comparable workload |
| Phase 4 release/debug | Separate measurement of core, optimization, XRay, optional backends and tools; eliminate repeated identical frontend work where valid |
| Worker resident memory | Move from closure-sized duplication to shared interface + owned bodies; measured private-memory growth proportional to owned work, no swapping/OOM |
| Scheduler | Ready-queue graph operations near O(V+E) plus queue costs; no repeated full state encoding on ordinary dispatch; < 5% critical-path overhead on representative build |
| Scaling | N/2N/4N synthetic files; near-linear for sparse independent workloads; a 2× input should not routinely imply 4× work |
| Determinism | No stale hits; 0 corrupt or incorrectly admitted outputs; same canonical IR/object/output (or semantic-equivalence evidence where binary identity is not expected) |
| Diagnostics | Summary counters < 1% median overhead; trace level < 3% on benchmark; trace disabled path no per-node allocation/formatting |

## 3. Baseline campaign (first executable deliverable)

Pin known-good revision, current main and release SHA, toolchain, seed provenance, target triple/CPU features, optimization/debug settings, source closure, build route, available RAM and cache location. Use isolated worktrees, identical host, explicit cache namespaces and reproducible source snapshots. Record file count, LOC, AST nodes, HIR/MIR functions, compiler producer, object count and binary size. Compare an identical corpus across compiler versions where supported; if older compiler cannot build new syntax, use compatible corpus and separately report old/new compiler self-builds. Never compare seed-only time to complete self-host bootstrap time.

Run workloads: small hello; compiler subtree; full host CLI; Stage 2 from seed; Stage 3 from admitted Stage 2; Stage 4 dev and prod; Phase 5 tools; cold cache; warm cache; warm no change; one private body edit; one interface edit; macro/aspect edit; backend-only edit; deleted/renamed source; interrupted and resumed build. Run 5–10 repeats for short cases (report median, min/max, p95 only with sufficient repetitions), 3 or more expensive clean runs when feasible. Preserve partial traces for failures. Distinguish fresh process vs persistent worker, clean artifact cache vs OS filesystem cache, local vs remote.

Existing entry points: `scripts/bootstrap/bootstrap-from-scratch.sh`, `scripts/bootstrap/build-phase3-phase4.sh`, resume scripts, `scripts/bench/target_hir_bench.shs`, `scripts/perf/measure-native-build-worker-floor.shs`, `scripts/perf/measure-peak-rss.shs`. Read their current help and authority requirements; do not invent flags. Guide documents `--from-seed`/`--cold-bootstrap`, `--skip-seed`; default can skip phases 1/2 with an admitted native compiler. `--jobs` and host resource controls must be captured. Test `SIMPLE_FILE_WORKERS=1` and `0`, `SIMPLE_FRONTEND_CACHE=1` and `0` in isolated configurations (known cache-crash lane must be a controlled test, not default). Preserve admission, protected script digests, provenance and verification gates.

Suggested first four comparisons: current warm no-change vs cold; same build file vs shard; 1/2/4/8 jobs with memory limits; same producer with frontend cache on/off. Then bisect historical performance regressions using a short stable workload, fixed producer/cache policy, repeatability threshold, `git bisect run` wrapper returning 125 for unbuildable revisions. Treat correctness failures separately from performance results. Never seed a bisect from stale unrelated artifacts.

## 4. One-command diagnosis and performance telemetry

Proposed UX (new/extended commands, not asserted to exist):

```
simple perf bootstrap --baseline <revision> --workload host-stage3
simple perf last --top 20
simple perf last --critical-path
simple perf compare <run-id-a> <run-id-b>
simple build --explain --dry-run
simple build --explain-cache <unit>
simple build --verify-cache
simple buildrunner doctor
simple perf bisect --good <sha> --bad <sha> --workload minimal-native
```

Expose through existing CLI, perf and MCP tooling; names are illustrative. Return stable machine-readable SDN/JSON, human summary, Perfetto/Chrome trace export. Each invocation records `run_id`, `parent_run_id`, `stage_id`, `task_id`, `attempt`, `unit_id`, `producer_digest`, `route`, `event_kind`, `start_ns`, `duration_ns`, `cpu_ns`, `bytes`, `rss/private_bytes`, `reason_code`, `dependency_ids`. Use monotonically increasing clocks per process; map time domains or show uncertainty when joining remote traces. No environment secrets, raw source or uncontrolled path dumps in shared traces. Trace output is bounded and off critical path.

Levels: OFF (no instrumentation beyond existing essential receipts), SUMMARY (phase times and counters, default for bootstrap), TRACE (per-task/spans, queue, cache, I/O, lock wait; opt-in), DEEP (sampled CPU stacks, allocations, syscalls, GC/no-GC leases, lock/heap diagnostics; explicitly enabled). Reuse `stage_trace_v1.spl`, `driver_mem_snapshot.spl`, `compiler_work_counters.spl`, `src/app/profiling`, existing profile/aspect/log/spy infrastructure. Add per-thread counters and merge at phase boundary; do not share a contended atomic per AST node. Avoid mixing profiling data with admission authority.

Summary report: stage wall & CPU time; critical path; runnable vs blocked vs resource-wait; CPU utilization; queue delay; scheduler/cache/provenance overhead; per-process RSS, aggregate process-tree peak, private memory and shared pages; page faults, swap; units scheduled/completed/reused; source bytes read; filesystem lookups; worker launches; repeated parse/HIR/MIR count; cache hit/miss/reject/store reasons by tier; link duration; top modules and worst fanout; execution route and fallback reason. Critical path is longest dependency chain weighted by observed durations; scheduler wait/resource constraints should be shown separately. Distinguish inclusive time and exclusive time to prevent double counting.

Triage mapping:

| Observation | Likely cause / next experiment |
|---|---|
| CPU low, runnable tasks high | Scheduler, locks, journal, process spawn, or resource admission; inspect queue and wait spans |
| CPU low, runnable tasks zero | DAG serialization, unnecessary barriers, full-closure dependency, or actual critical path |
| CPU high, useful work low | Repeated scans, hashing, parse, serialization, allocations, compiler fallback; sample CPU stacks |
| RSS grows with closure × workers | HIR replica retention, persistent heap; inspect body promotions, private pages, worker lifecycle |
| Warm cache high hit rate but slow | Cache lookup/deserialize/digest/validation cost; compare work counters and cache time |
| Warm no-change still compiles | Identity instability or invalidation bug; explain first changed key component |
| Slow after changing one leaf | Excess invalidation, blanket source scan, link work or metadata churn |
| Long linker tail | Object fanout, symbol/relocation complexity, repeated archive/materialization, linker choice |
| CPU time rises faster than node count | Complexity issue; synthetic N/2N/4N and aggregated operation counts |
| Build hangs | No-progress watchdog, active process evidence, stack snapshot; do not confuse slow valid work with hung work |

External tools: Linux `perf stat` / `perf record`, `strace -f -c` for I/O debugging, cgroups and `/proc` PSS/RSS; macOS Instruments Time Profiler, Allocations, `sample`, `vmmap`; Windows WPR/WPA (ETW CPU, file I/O, heap), process/job-object evidence; FreeBSD DTrace/pmcstat where available. Keep host-native performance tools behind adapters. Do not require them to build Simple. Trace viewer is diagnostic only.

## 5. Compiler execution redesign: shared immutable interfaces, local bodies

The existing driver is already modular. Keep the semantic pipeline as a reference and isolate execution policies. A single coordinator constructs an immutable source snapshot and import graph; module/file IDs and SCCs are indexed once. Interfaces (types, exports, imports, generic templates, macro/aspect dependencies, const evaluation and inline bodies where relevant) become immutable, versioned capsules. Worker receives its own module body plus direct/required interface references, not a private copy of the entire HIR world. Cross-file lookup uses stable qualified IDs; collision-safe equality and scope. Preserve canonical endian/serialization for portability. Read-only mmap where supported; offset-indexed flat data, bounded lazy decoding otherwise. Arena/lease per compilation unit; reset only after all consumers finish, never dangling references. Read-only shared persistent state may remain across jobs; mutable local state is discarded/reset.

```
Source snapshot + effective configuration
  -> import/index scan + SCC graph
  -> interface / body-sensitive dependency summaries
  -> ready queue (file or required SCC)
       -> Parse / load -> HIR -> MIR -> native object + receipt
       -> release private body arena
  -> admitted object set -> link -> validate -> publish
```

Prioritize `driver_mir_shard_hir_residency_v1.spl`: qualify `SIMPLE_MIR_SHARD_INTERFACE_HIR=1` for eligible workers; test its explicit restrictions (strict no-GC effect rows, shard/fork/file queue combinations, flat-row stores). Extend safely to file workers using a shared abstraction rather than force-enable the flag on unsupported lanes. Preserve generic templates, trait defaults, constants and inline definitions; dependency-specific body retention is a correctness concern. Validate HIR effect/borrow/type-check evidence after loading; never omit required check. Compare ordinary and optimized IR/objects via differential tests. Existing designs under `doc/05_design/compiler/perf/` (`hir_import_replica_residency_v1.md`, `mir_fork_workers_cow_v1.md`, `per_module_stream_to_object_v1.md`, `demand_driven_smf_compile_pipeline.md`) are starting points.

Process worker reuse: pool by producer/target/semantic profile, one task or bounded batch at a time initially, reset arenas, retire on RSS threshold or crash, preserve per-task isolation and attempt ownership. Use shared read-only capsules portable across Linux, Windows, macOS, BSD. Fork/COW may optimize Linux but is not a cross-platform requirement and may fail with multithreaded parents; do not depend on it. Avoid spawning a process for each tiny file if overhead dominates. Batch by measured cost without changing cache granularity. Limit global optimization to explicit profiles. Link with only required host providers, keep optional CPU/GPU/VHDL backend libraries independently buildable and versioned.

## 6. Cache and incremental build recovery

Existing `80.driver/cache/` includes CAS, action keys, native no-op admission, package indexes, dirty module planning, semantic summaries, persistent code cache, HIR leases, native object witnesses, shared generation store, and remote cache. Consolidate them behind the existing owner; do not build a new competing cache.

Separate immutable `ArtifactDigest` (content) from `ActionKey` (all semantic inputs). Key fields: schema and producer identity, normalized logical file ID/content digest, target triple and CPU features, effective semantic/profile/backend version, imported interface digests, body-sensitive dependencies (generic/inline/const/macros/aspects), generated files and actual tool/library/link inputs as applicable. Record route/worker count/host memory as execution policy unless proven to change semantics; key separately if they do. No PID, timestamps, output-directory names or incidental cwd in semantic keys. Normalize paths carefully with negative dependency witnesses; symlinks, case sensitivity and path-dependent macros/debug info cannot be ignored. Use existing hashing and admission rules; xxh3-128 for fast candidate lookup, authoritative content digest (existing SHA-256 where required) and collision-safe verification. Do not weaken existing trust/seals to save time. Compute each digest once per validated revision; use batched stats/file watches as hints, not sole authority after gaps or on untrusted filesystem changes.

Invalidation matrix:

| Change | Recompute |
|---|---|
| No change | Validate root/index/output receipt; zero compiler tasks |
| Private body only | Owning body/object + actual body-sensitive consumers; relink if object changes |
| Public interface | Reverse dependency graph until interface hashes stabilize |
| Macro/aspect | Matched dependent units and scope witnesses |
| Backend-only | Target/backend object tier and link; frontend only if actually dependent |
| Link flags/library | Link/action receipt, not unrelated HIR/MIR |
| Compiler producer/version | Affected tiers; cross-stage sharing only with explicit compatibility proof, never blindly |
| Missing/generated/renamed file | Recompute negative witnesses and relevant dependency closure |

Implement early cutoff: if recomputed interface has same digest, stop propagation. No-op path must prove all dependencies, outputs and executable modes, then return before parse/HIR/MIR/codegen/link. Existing `native_noop_admission.spl` is the owner. Benchmark filesystem hashing and generation ancestry validation; avoid traversing all ancestors on each action without a verified compact index. CAS atomic publication, concurrent single-flight, leases, corrupt artifact quarantine, revalidation on restore and deterministic admission must be exercised with concurrent agents. Cache metrics: hit rate by tier, rejected reason, bytes read/written, lookup duration, decompression/deserialize time, saved work, duplicate actions and cache evictions. Verify cache by independent rebuild on representative samples; do not verify all normal hits at full compiler cost.

Fix Windows `.fpc` AV with reproducer from affected warm artifact and exact producer; validate schema, lengths/offsets, bounds, alignment, backing mapping lifetime and string/slice ownership before use; fuzz malformed/truncated entries; run ASan/UBSan or platform equivalents where supported, fresh-process differential tests, cold/warm same-object checks. Keep cache off only for documented affected lanes until fixed. Bug closure requires executable regression test; retain bug-linked workaround and remove on qualification.

## 7. Build runner: correctness first, then O(V+E) scheduling

Existing `src/app/buildrunner/runner.spl` delegates to `std.common.task_runner`. Keep one parent owner for scheduling, journal, publication and process ownership. `src/app/build/scheduler/` remains distributed execution transport/admission, not a second competing graph. Existing bootstrap strategy remains authority owner during transition; the canonical runner schedules its approved actions, not bypasses its verification or provenance. Integrate via adapters and versioned contracts.

- Compile dependency graph into stable task IDs, indegrees, reverse adjacency, ready priority queue. Update on predecessor completion rather than scan all pending tasks each poll. Use critical-path remaining cost, fairness/aging, memory fit and data locality. Preserve deterministic publication/ordering where required; detect cycles and blocked dependencies explicitly. SCC condensation for permissible source cycles, not for arbitrary build cycles.
- `runner` must reserve resources before launch, keep RUNNING/REAPED reservations until verified termination, collect and admit receipts before publishing output, and release slots only once. Never mark a missing observation as process death. Parent/child jobserver tokens prevent nested oversubscription. Resource vectors CPU, RAM/private bytes, disk I/O, optional GPU, link slots. OS hard limits distinct from accounting; avoid virtual address cap as RAM proxy (mold reserves large virtual space). If capacity zero, do not launch; show why and timeout with diagnosable status if resource never becomes available.
- Memory budget from effective available/cgroup/job constraints and user reserve; model per action/closure cost and update using observed peaks, conservative floor. Reclaim worker arenas, evict idle workers, throttle before swapping. On memory unknown use safe fallback with explicit reason; platform adapters. Never fake free memory to gain fanout.
- Journal: retain durable dispatch intent before process spawn; replace repeated whole-state writes with append-only bounded transition records and periodic compacted snapshot. Add sequence/checksum/atomic replace, fsync policy, replay/idempotence, crash points between intent/spawn/collect/publish and compaction. Batch only where every intent is durable before its corresponding process starts. Verify compatibility/migration of existing `journal.sdn`; fault injection on kill/power-loss simulations. Measure bytes encoded per task, fsync count, and wall time before changing.
- Single-flight cache claims per action key; use `analysis_single_flight.spl` and negative witnesses. Separate cache lookup, execution, receipt validation and publication; no duplicate source scan or hash per caller. Remote workers use only pinned inputs and authenticated result receipts. Local is first recovery target; add remote only after local work and invalidation are correct. Latency-aware offload only for large independent tasks; shared immutable cache storage.
- Use structured typed configuration with one resolver (CLI > validated environment > host config > project config > defaults; exact precedence align with current contracts). Serialize effective configuration to receipt for child processes, with semantics/operational settings distinguished. Tests for env-i pass-through, worker count, stage options, backend, cache, memory, timeouts, return status, Windows quoting/paths, Linux/macOS/BSD shell semantics, source authority and output locking. No implicit fallback from file to full program. Fail-fast with reason unless explicitly requested diagnostic continuation.
- `buildrunner doctor` should report resolved producer, source snapshot, route, cache path and writable status, worker transport, available CPU and memory, selected jobs, effective reserves, lock ownership, journal health, last progress, and declared fallback restrictions. Distinguish expected resource wait from lost work/hang; no-progress detector uses heartbeat and work counters, captures evidence before bounded termination of owned process tree.

### Complexity candidates and proposed implementation

`native_file_worker_reuse_v1.spl`: load and validate manifest once per worker/generation, index by stable module ID/path with `HashMap` or compact sorted index and binary search. Read immutable file once; validate object existence/digest on admission, not by blind trust. For N reuse entries and N lookups this reduces O(N²) text processing to O(N) expected hash build/lookup or O(N log N) sorted lookup. Test 100/1,000/5,000 rows, hit/miss/corruption, duplicate paths, missing object. Confirm actual call frequency via counters before prioritizing.

`task_runner_ready` and `execution_schedule.spl`: existing cursor/index reduces some scans but can repeatedly traverse dependency-blocked rows. Use indegree and reverse-edge event updates. Test chain, star, diamond, disconnected, early blocked vertex, cache hit, resume, repeated retries. Count edge visits and queue pops. Verify no lost wakeup and fair memory admission.

`builder_cli_persist_v1`: report bytes of state encoding and journal flush per dispatch, then introduce bounded durable log/checkpoint. This is a candidate quadratic cost only if snapshots scale with task count; confirm empirically.

## 8. Bootstrap plan and stage separation

Keep existing phase/authority names, including required tests, manifests, protected script seals and stage promotion rules. Do not redefine a partial bootstrap as successful full bootstrap. `bootstrap_options.md` documents Phase 3 native-host-only and Phase 4 prod/debug plus Stage 5 essentials; current config differs from some older guide text. Resolve documentation and verify effective path in real executions.

| Stage | Fast development policy | Full qualification policy |
|---|---|---|
| Phase 1 seed | Reuse authenticated seed when compatible; use Rust cache/toolchain pin | Cold seed build when requested; measure separate from Simple work |
| Phase 2 native compiler | Reuse admitted Stage 2; incremental object/cache where valid | Build from pinned seed and run required admission and compiler tests |
| Phase 3 self-host | Default local CPU + OS only, file-oriented worker pool, fast debug build, dynload optional backends already present | Full host Stage 3 and required self-host evidence; no unverified provider shortcuts |
| Phase 4 product | Reuse unchanged frontend/interface/IR only under proven identity; independently schedule prod and debug/XRay | Optimized release and debug-XRay products, and configured backend matrix as distinct actions; explicit compatibility/packaging tests |
| Stage 5 essentials | Build affected runner/MCP/LSP/test tools only | Complete required tools and release checks; share reusable host libraries |

User request is speed, not changed safety semantics. Do not remove Stage 2 qualification, Stage 3 self-host checks or Phase 4 verification. Existing `bootstrap-strategy.shs` already overlaps parent qualification and Stage 3; continue only under valid provisional rules and do not admit descendant until required parent gates pass. Separate developer fast path from release full path. Use current resume scripts after a failure; don't repeat successful stages or delete caches indiscriminately. Preserve generation receipts, attempt IDs, source/toolchain pins and rollback publication. If the stage graph can prove multiple independent backend builds, schedule them after host compiler available, with shared IR only when semantically compatible; no full backend matrix on Stage 3 critical path. Where backend ABI changes affect host/compiler core, invalidate precisely and verify plugin version.

## 9. Detect and prevent algorithmic performance regressions

Introduce existing lint/perf analyzer extensions rather than expensive compiler default passes. Tier 0 always-on summary counters for pass calls, visits, units and bytes. Tier 1 fast local lint: loop-in-loop, linear search or repeated sort in loop, `file_read`/path/hash/serialize inside per-file loops, repeated immutable collection copies, full closure clone, string accumulation, per-node locks and allocation patterns; warnings with evidence not blanket errors. Tier 2 diagnostic lint: interprocedural summaries of argument cardinality, cost, allocation and I/O effects; propagate through call graph and SCCs with bounded depth, widen unknowns, incremental cache. Tier 3 deep dynamic campaign: empirical scaling, differential trace, CPU/alloc/lock profiles. For true quadratic algorithms with justified need, annotate reason and bounded inputs (proposed policy, syntax to be aligned with existing attribute system). Do not equate nested loop with quadratic cost automatically; sparse edge traversal is O(V+E), some loops constant bounded.

Suggested counters: parse_invocations, source_open/stat_calls, bytes_read, hash_bytes, AST/HIR node_visits, lookup_comparisons, HIR_promoted_bodies, private_arena_bytes, MIR_functions_lowered, repeated_module_lowerings, dependency_edge_visits, ready_scans, journal_bytes, cache_rejections, process_spawn_count. Instrument at phase or operation boundaries; compile out deep counters or use per-thread local aggregation. Complexity budget uses work counts and scaling, not only wall time. Benchmark warm and cold independently. Static analyzer can suggest a hashmap/index or grouped batch, but automatic fix requires preserving ordering, side effects, errors and memory constraints; validate with regression tests.

Integrate existing `src/app/perf/static_complexity_cli.spl`, `src/compiler/80.driver/perf/compiler_work_counters.spl`, diagnostics/autofix infrastructure, sspec tests, MCP agent tooling, and bug traceability. Add reproducible fixture for each bottleneck. Attach source site, affected input cardinality, expected complexity, actual operation count, baseline run and verification run. Reject closing perf bug without reproducer/ratchet or explicit exception.

## 10. Verification / CI ratchets

Test layer A: unit/property tests on scheduler graph, action key, ready updates, cache hits, invalidation, negative witnesses, config and receipts. Layer B: small executable fixtures using actual compiler, clean and warm repeats, differential file/shard mode, worker reuse, forced fail/retry/resume, early symbol/link validation. Layer C: representative compiler subtree and full host CLI, Phase 3 from admitted Stage 2, Phase 4 both profiles. Layer D: cross-platform nightly full bootstrap and release qualification with required backend/tool matrix. Pin stable benchmark hosts, avoid unrelated workloads, record machine fingerprint and thermals. Use stable ratio relative to baseline and absolute budget, repeat regression before gating. Per-PR deterministic work-count gates and cheap minimal compile; nightly long timing and memory comparisons; release mandatory full qualification. Regression severity proposal: >10% median wall/RSS regression warn, >20% sustained block after rerun on stable benchmark; any wrong output, stale hit, missing mandatory phase or zero-work violation block immediately. Existing minimal benchmark gate may be stricter; retain stricter contract. Preserve historical data and regression evidence in `doc/10_metrics/bootstrap/` and machine-readable CI artifacts. Keep source review/measurement status distinct.

Test matrix: local/remote (after local qualification), Linux x86-64/ARM64, Windows MSVC/GNU where supported, macOS ARM64/x86-64, FreeBSD; small/large memory; 1 and N workers; no-cache, warm cache, damaged cache; debug and release, native host and optional plugin. Include multiple simultaneous agents, cancellation, lock contention, disk full, timeouts, child signal, partial receipts, stale compiler, deleted output and executable-bit change. Ensure no new worker is launched after failed dependency; cancelled build does not publish; resume only admits valid receipts. Do not lower validation quality to pass performance gates.

## 11. Implementation sequence / deliverables

| Milestone | Work | Exit gate |
|---|---|---|
| M0 — capture baseline | Pin historical/current SHA, producer, workload; run minimal, no-op, edit, file vs shard and Phase 3 campaigns | Reproducible timings and work counts, top critical path available |
| M1 — observability | Extend existing stage trace, counters, memory snapshot and perf CLI; effective config and cache reason; CI artifacts | One-command report for success and failure; profiling overhead measured |
| M2 — low-risk P0 fixes | Reuse manifest indexing; hash once; cache identity and Windows warm cache AV; fix env propagation, forced serial route and stale doc/config as proven | Red-to-green regression fixtures; no false hits; no silent fallback |
| M3 — runner reliability/scaling | Ready queue, durable delta journal, single flight, memory reservation, nested job budget, crash/resume test | DAG/receipt correctness; linear sparse graph work; no leaked workers |
| M4 — compiler memory | Qualify interface-only HIR, owned body arenas, bounded worker reuse, reduce repeated frontend and whole-program loads | Same semantic outputs; private memory per task reduced; scaling improves |
| M5 — bootstrap graph | Phase 3 host-only file lane, remove avoidable barriers; Phase 4 dev/prod + configured plugin tasks; Phase 5 affected-only tools | Required admission passes; clean and incremental budgets met |
| M6 — ratchets | Static complexity checks, N/2N/4N benchmarks, perf bisect, MCP reports, CI gates and bug traceability | Prevent demonstrated regressions; reproducible known-good baseline tracked |

M0/M1 first; M2 cache/scheduler evidence can proceed in parallel after fixtures exist. Do not start broad HIR or MDSOC+ restructuring before traces show the dominant cost. Every change is a small PR with before/after evidence and rollback. If a candidate fix fails performance or correctness, revert it and retain the reproducer.

## 12. Source ownership and documentation changes

Extend existing source rather than introduce parallel implementations: `src/app/compiler_perf/minimal_native_compile_perf.spl`; `src/app/perf/`; `src/app/profiling/`; `src/compiler/80.driver/perf/`; `driver_mem_snapshot.spl`; `driver_build/native_file_worker_*`; `driver_mir_shard_hir_residency_v1.spl`; `80.driver/cache/`; `src/lib/common/task_runner/`; `src/app/buildrunner/`; `src/app/build/scheduler/`; `scripts/bootstrap/bootstrap-graph.sdn`, `bootstrap-jobs.shs` and strategy/resume adapters. Update `doc/07_guide/tooling/bootstrap_options.md`, existing `doc/05_design/compiler/perf/` designs, plans and metrics; maintain existing sealed manifests using authorized tooling. Integrate with sspec, MCP, LSP and traceability rather than create another diagnostics system.

External references: [Go build/test cache](https://pkg.go.dev/cmd/go#hdr-Build_and_test_caching); [Go diagnostics](https://go.dev/doc/diagnostics); [Ninja manual](https://ninja-build.org/manual.html); [Bazel JSON trace](https://bazel.build/advanced/performance/json-trace-profile); [Rust compiler profiling](https://rustc-dev-guide.rust-lang.org/profiling.html); [Salsa red-green algorithm](https://github.com/salsa-rs/salsa/blob/master/book/src/reference/algorithm.md); [Build Systems à la Carte, ICFP 2018](https://www.microsoft.com/en-us/research/publication/build-systems-la-carte/).

## 13. Limitations and decisions

Repository inspection was selective and used branch-relative source references (the branch can move); recent commits may come from different branches. No full checkout execution, CI artifact measurement, flame graph, known-good historical speed measurement, or end-to-end proof of fixes was performed. Candidate quadratic paths are source-level hypotheses and must be validated with call-frequency and operation counters. Targets and CLI syntax are proposed, not existing capabilities or guarantees. The source review preceded any implementation. Default per-file, host-only Phase 3, shared interface/local body policy and developer-vs-release distinction are recommended design decisions; verify against current stage contracts before adoption.
