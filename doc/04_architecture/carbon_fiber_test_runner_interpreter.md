# Architecture: Carbon Multi-Fiber Interpreter Test Runner & Shared Process-Fiber Pool

**Date:** 2026-12-08
**Plan:** [carbon_fiber_test_runner_interpreter_plan_2026-12-08.md](../03_plan/compiler/perf/carbon_fiber_test_runner_interpreter_plan_2026-12-08.md)
**Research:** [carbon_fiber_test_runner_interpreter_2026-12-08.md](../01_research/local/carbon_fiber_test_runner_interpreter_2026-12-08.md)

---

## 1. Architectural Principle: Single Shared Process-Fiber Infrastructure

Both **BuildRunner** (`src/app/buildrunner`) and **TestRunner** (`src/app/test_runner_new`) execute bursty CPU+IO workloads across a pool of OS worker processes, each capable of running multiple cooperative fibers. Rather than duplicating fiber-count sizing, process-slot packing, memory/byte-token admission, crash quarantine, or parent-authoritative commit logic, **both runners share one pure-Simple module in `simple_common`**:

```
  src/app/buildrunner/*                 src/app/test_runner_new/interp_fiber_runner_v1.spl
   (role = "compiler",                   (role = "test",
    tier = "compiler_default" -> 2)       tiers: unit_pure=4, integration=2, isolated_process=1)
                \                                      /
                 v                                    v
        src/lib/common/task_runner/process_fiber_pool_v1.spl   [pack: simple_common, deps: none]
                 |                                    |
                 v                                    v
        fiber_scheduler.spl (CarbonProcessPoolV1)   memory_admission.spl (task_memory_*)
```

### Why `simple_common` (`deps = none`)?
1. `simple_common` is wave `0` in `config/build/carbon_lib_packs.sdn` with zero dependencies on `nogc_*`, `gc_*`, or `compiler_*`.
2. Pure value-in / value-out state transitions (`ProcessFiberPoolV1`) require zero `rt_*` FFI calls, zero lazy module-global arrays, and zero blocking IO — making them 100% deterministic, unit-testable in both interpreter and native builds, and compliant with `direct-env-runtime-guard.shs` and `compiler-sync-io-audit.shs`.
3. Keeps `src/app/cli/main.spl` and `default_composition.spl` slim-core closures completely untouched.

---

## 2. Parallel-Ownership & Isolation Boundaries

Following `.agents/skills/parallel-ownership/SKILL.md`:

1. **Canonical Mutable Owner:**
   - The **parent coordinator** is the sole mutable owner of `ProcessFiberPoolV1`, `commit_log`, `memory_reserved_bytes`, `byte_tokens_inflight`, and the test/build output manifest.
   - Worker processes and their in-process fibers own **disjoint, newly allocated** per-fiber contexts (`InterpFiberContextV1`, `SpecCollectorV1`, `VirtualIoCaptureV1`) and return an immutable outcome value (`InterpFiberOutcomeV1`) to the parent.
2. **Boundary Classification:**
   - Inputs sent to a fiber (`spec_path`, `source_digest`, `tier`, `fuel_budget`, `strict_mode`) are immutable copies (`copy` / `frozen share`).
   - Fiber outputs (`InterpFiberOutcomeV1`) are child-created value payloads sealed with `payload_digest` and validated by the parent before committing.
3. **Deterministic Parent-Authoritative Commit:**
   - Fibers inside a process may finish in any order (`fiber 2`, then `fiber 0`, etc.).
   - The parent records `commit_seq` in arrival order for auditability, enforces idempotency (`item_committed[item_index]`), and publishes final results sorted deterministically by manifest `item_index`.
4. **No-Global-State Rule Inside Pooled Fibers:**
   - No pooled interpreter test fiber may mutate process-global `std.spec` arrays (`test_passed`, `current_test_errors`, `_expect_helper_slots`), process env (`env_set`), CWD, signals, or `SIMPLE_TEST_RESULT_FILE`.
   - Specs that touch process-global state are classified as `isolated_process` (`requires_isolation = true`) and pinned to dedicated `1 process = 1 fiber` slots.

---

## 3. Multi-Tier Sizing & Crash-Quarantine State Machine

```
                      +------------------------------+
                      | Classify Spec / Unit Tier    |
                      +------------------------------+
                        |             |             |
               unit_pure (4)   integration (2)  isolated_process (1)
                        |             |             |
                        v             v             v
                 [Pooled Queue (K procs x M fibers)]   [Isolated Queue (1 proc x 1 fiber)]
                        |
        process crash on slot s
                        |
                        v
        +-------------------------------------------+
        | Keep already-committed fibers in slot s;  |
        | Quarantine remaining in-flight batch      |
        | -> dedicated_queue (1 proc = 1 fiber)     |
        | Restart slot s (up to max_pool_restarts)  |
        +-------------------------------------------+
```

- **Bounded Memory & Byte-Token Admission:** Every dispatch checks `task_memory_fits_v1(memory_budget_bytes, memory_reserved_bytes, est_bytes)` and `byte_tokens_inflight + tokens <= max_byte_tokens`. If full while work is active, admission pauses (`backpressure_pauses += 1`) without deadlock (progress rule admits when nothing is in flight).
- **Quarantine & Sequential Retry:** A process crash never kills healthy sibling processes and never loses already-committed fiber results. Remaining in-flight fibers from the crashed process re-run sequentially in dedicated `1 x 1` processes (bounded by `max_item_retries`) so flaky/crashing specs are isolated cleanly.
