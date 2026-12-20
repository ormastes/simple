# Design – Carbon Architecture for Build Performance to Beat Go and Bun (v1)

**Date:** 2026-12-07 (KST)  
**Status:** Active  
**Branch / Audited Head:** `release/1.0.0` at `afa23c9799ae`  
**Source Proposal:** [build_performance_to_beat_go_and_bun_2026-12-07.md](../../../03_plan/compiler/perf/build_performance_to_beat_go_and_bun_2026-12-07.md)  
**Carbon Review & Replan:** [build_performance_to_beat_go_and_bun_carbon_review_replan_2026-12-07.md](../../../03_plan/compiler/perf/build_performance_to_beat_go_and_bun_carbon_review_replan_2026-12-07.md)  
**Carbon Agent Tasks:** [build_performance_to_beat_go_and_bun_carbon.md](../../../03_plan/agent_tasks/build_performance_to_beat_go_and_bun_carbon.md)

---

## 1. End-to-End Architecture

Build performance is partitioned into five composable Carbon components sharing one immutable generation handle, one versioned 16-pack Carbon library graph (`config/build/carbon_lib_packs.sdn`), one compiler service API (supporting both direct in-process dispatch and full buildrunner scheduling), and one factorial profiling/verification harness (`scripts/check/profile-cross-language-full-matrix.shs`).

```mermaid
flowchart TD
    A["SCV Generation Handle (W1: src/lib/scv + source_authority)"] --> B{"Early Exact Hit?"}
    B -- "Yes (0 compile/link)" --> Z["Atomic Artifact Restore / Publish"]
    B -- "No" --> C["Carbon Prebuilt Pack Resolver (W2: libver + parse CAS + native_dependency_inputs)"]
    C --> D["Direct Fast Path / Variant Selector (W3: driver_build + package_scc_scheduler + linker)"]
    C --> E["Shared Compiler Service API (W4: buildrunner + task_runner bounded async pipeline)"]
    D --> F["Application Objects + Cached Link Recipe"]
    E --> F
    C --> F
    F --> Z
    Z --> G["Factorial Go & Bun Matrix Harness (W5-W6)"]
```

---

## 2. Component 1 — Lockless SCV Near-Zero Admission (`BP-W1-SCV`)

**Owners:** `src/lib/scv/`, `src/app/compiler_entrypoint/source_authority.spl`, `src/app/cli/native_build_warm_receipt.spl`

1. **Single Generation Handle Reuse:** Acquire one immutable generation handle per invocation and thread its path index, logical-file index, and memoized compiler/runtime/tool manifest identity through closure discovery, receipt checks, and publication revalidation without re-invoking Git or re-hashing unchanged trees.
2. **Witness & Negative-Lookup Journal:** Track changed-path digests, directory membership, symlink retargets, untracked additions/deletions, and negative lookups; reconcile automatically after watcher overflow or checkout reset; preserve `commit-only` isolation from uncommitted edits.
3. **Early Exact-Artifact Return:** Perform exact output validation before initializing worker pools, task graphs, or backends; restore missing outputs cleanly when the exact artifact is cached.
4. **Structured Admission Telemetry:** Count Git execs, stat/open/read/hash/decode calls, directory visits, generation reuse hits, lock waits, and retries (preserving lockless publication invariants — zero refresh file locks).

---

## 3. Component 2 — Default Prebuilt Carbon Libraries (`BP-W2-PREBUILT`)

**Owners:** `src/compiler/80.driver/libver/`, `src/compiler/10.frontend/frontend_shared_parse_cas_v1.spl`, `scripts/build/build-carbon-libs.shs`, `src/app/build/targets/{artifact_receipt,target_executor}.spl`, `src/app/io/_CliCompile/native_dependency_inputs.spl`

1. **Layered Cache Key Separation:** Enforce distinct identity keys across:
   - Parse CAS (`frontend_shared_parse_cas_v1.spl`)
   - Typed public semantic interface + indexed exports (`pack_plan.spl` / `.lib.sdn`)
   - Body-sensitive specializations (keyed by type/layout/effect facts, generic args, inline/macro/AOP facts)
   - Native archive / shared library (`lib<pack>.a`)
   - Final linked executable and runtime package cache
   A parse HIT never implies or substitutes for an object or archive HIT.
2. **Zero-Recompile Normal App Imports:** Resolve unchanged Carbon library manifests read-only from normal app builds so library `parsed=0, typed=0, lowered=0, emitted=0` and prebuilt archives link directly.
3. **Fine-Grained Invalidation:** Private body edits in a library do not invalidate unrelated consumers; public API, generic/inline body, macro/AOP expansion, target, or flag edits invalidate the exact affected downstream set.

---

## 4. Component 3 — Direct Fast Path, Worker Profiling & Variant Retention (`BP-W3-FASTPATH`)

**Owners:** `src/compiler/80.driver/driver_build/`, `src/compiler/80.driver/cache/`, `src/compiler/70.backend/linker/`

1. **Auto Direct Dispatch:** Route exact hits and tiny closures directly in-process after cache lookup without starting worker pools, while preserving explicit `SIMPLE_FILE_WORKERS` / pool controls.
2. **O(V+E) Package SCC Scheduling:** Wire indexed Tarjan SCC discovery (`package_scc_scheduler.spl`) and `package_tldr_metadata.spl` into the normal build path with deterministic canonical wave ordering.
3. **Correlated Phase Spans & Link-Recipe Caching:** Emit monotonic begin/end spans across startup, resolution, parse, type/borrow/effect, macro/AOP TLDR, HIR, MIR, codegen, object write, and link (targeting `<=5%` unattributed time), and cache complete link recipes with archive indexes and section GC.
4. **Retained Optimization Variant Registry:** Register optimization strategies with stable IDs, `ON`/`OFF`/`AUTO` modes, measured crossover thresholds, hysteresis, and selection reason codes so slower-on-default strategies remain testable and selectable where beneficial.

---

## 5. Component 4 — Runner-Independent Service API & Bounded Async Pipeline (`BP-W4-RUNNER`)

**Owners:** `src/app/buildrunner/`, `src/lib/common/task_runner/`

1. **Orthogonal Compiler Service API:** Separate service request contracts from direct vs buildrunner adapters so runner enablement is independent of per-file workers, threads, and I/O concurrency, and short-circuits exact repeats before graph/journal setup.
2. **Append-Only Batched Durable Journal:** Replace full-state per-dispatch journal rewrites with append-only durable event/checkpoint batching preserving crash recovery and idempotent retry semantics.
3. **Bounded Byte-Token Async Pipeline:** Overlap bounded async file reads, parse/interface extraction, ready-SCC semantic work, HIR/MIR/codegen, and async object writes with backpressure tokens, adaptive stage concurrency, and guaranteed cancellation resource cleanup.

---

## 6. Component 5 — Factorial Matrix & Go/Bun Comparator Harness (`BP-W5-BUN-WEB`, `BP-W6-CARBON-VERIFY`)

**Owners:** `scripts/check/profile-cross-language-full-matrix.shs`, `scripts/check/lib/cross_language_hello_build.py`, `test/05_perf/build_go_bun/`, `doc/09_report/perf/build_performance_go_bun_results_2026-12-07.md`, `doc/08_tracking/check/cold_application_warm_library_acceptance_20261203.md`

1. **Factorial Factors & Paired Stats:** Support runner (`OFF`/`ON cold`/`ON warm`), SCV mode (`incremental`/`prepared`/`commit-only`/`full-refresh`), library state (`cold`/`prebuilt-warm`/`changed`), pipeline (`sequential`/`async`), correlated parent/child spans, median/p95/max + paired confidence intervals.
2. **Matched Peer Contracts:**
   - **Go (`go build`):** Native compiled binary comparator (measured when `go` is installed on host; explicitly `unavailable` when absent).
   - **Bun (`bun 1.4.5`):** Separate equivalent contracts for `bun build` (bundle), `bun build --compile` (standalone executable), `bun run` (fresh script-to-first-output), and full web app build-to-first-200 response.
3. **Cold-App / Warm-Library Acceptance & Consolidated Report:** Record real executed receipts with compiler/Bun SHA-256 digests, verified stdout checksums, peak memory, and artifact/cache bytes.
