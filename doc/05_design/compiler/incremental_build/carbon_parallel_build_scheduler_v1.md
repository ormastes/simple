# Carbon Parallel Build Scheduler & Compiler Sync-IO Audit (v1)

## 1. Goal

Turn Simple's incremental & native build fiber pipeline into a **Carbon/Sorbet
Data-Oriented Design (DOD)** multi-lane asynchronous scheduler covering all
major build work classes — **file read, cache check, remote/net fetch, parse,
lowering, and heavy files** — without adding a single module to `main.spl`'s
closure, while auditing and ratcheting blocking `nogc_sync_mut.*` /
`std.io_runtime` access across the compiler, interpreter, and CLI.

Related plans & designs:
- `doc/05_design/compiler/incremental_build/build_runner_fiber_scheduler_v1.md`
- `doc/03_plan/agent_tasks/release_1_0_0_perf_carbon.md`
- `doc/03_plan/compiler/frontend/slim_core_1000_replan_2026-12-05.md`
- `doc/08_tracking/bug/native_generic_future_await_refused_2026-11-29.md`

## 2. Architecture: Carbon DOD 6-Lane Fiber Scheduler

### 2.1 Dense Flat SoA Representation (`src/lib/common/task_runner/fiber_scheduler.spl`)

`FiberSchedV1` stores all per-fiber and per-lane state in parallel integer
arrays indexed by dense fiber IDs (`0..N-1`) and dense lane IDs (`0..5`),
with zero per-lookup hash maps:

| Lane Constant | ID | Workload | Default Cap (`workers = W`) |
|---------------|----|----------|-----------------------------|
| `FIBER_WORK_IO_FILE` | `0` | Async `FiberIoReactorV1` open/read/close | `max(32, W * 8)` |
| `FIBER_WORK_IO_CACHE` | `1` | Async local cache / TLDR lookup | `max(16, W * 4)` |
| `FIBER_WORK_CPU_PARSE` | `2` | Frontend parse (normal files) | `W` |
| `FIBER_WORK_CPU_LOWER` | `3` | HIR / MIR lowering & codegen dispatch | `W` |
| `FIBER_WORK_HEAVY` | `4` | Heavy files (`est_bytes >= heavy_threshold_bytes`) | `max(1, W / 2)` |
| `FIBER_WORK_NET` | `5` | Remote cache / network fetch | `max(8, W * 2)` |

Key scheduling properties:
- **Explicit record updates**: Fixes `BUG-ASYNC-FIBER-RESERVED-NATIVE-20261028`
  by constructing `FiberSchedV1(...)` explicitly on every scalar-field
  transition (`reserved`, `overcommits`, `lane_inflight`, `lane_peaks`,
  `lane_completed`, `error`).
- **Non-starving multi-lane admission**: `fiber_sched_admit` scans `pending`
  so a capped `HEAVY` or `NET` lane never blocks `IO_FILE`, `IO_CACHE`,
  `CPU_PARSE`, or `CPU_LOWER` fibers behind it.
- **Longest-Processing-Time-First (LPT)**: `fiber_sched_sort_pending_lpt` and
  `parse_fiber_claim_lpt_window_v1` dispatch the largest source files first
  (tie-broken deterministically by smaller index/ID) to eliminate tail
  stragglers.
- **Stage reclassification**: `fiber_sched_reclassify` transitions a live
  fiber across lanes (`IO_CACHE -> NET -> IO_FILE -> CPU_PARSE/HEAVY ->
  CPU_LOWER/HEAVY`) while maintaining exact inflight and peak counts.
- **SDN telemetry**: `fiber_sched_carbon_receipt_sdn` emits
  `schema: simple-carbon-fiber-sched-v1` with per-lane caps, peaks, and
  completed counts.

### 2.2 Full Async FileFiber Pipeline (`src/compiler/80.driver/driver_build/file_fiber_v1.spl`)

```
FILE_FIBER_CACHE_CHECK (IO_CACHE)
   |-- hit  -------------------------------------------------> FILE_FIBER_PUBLISH
   |-- miss (net enabled) -> FILE_FIBER_NET_FETCH (NET)
   |                             |-- hit  -------------------> FILE_FIBER_PUBLISH
   |                             |-- miss -> OPEN/READ/PARSE
   |-- miss (local only)  -> FILE_FIBER_OPEN/READ (IO_FILE) -> FILE_FIBER_PARSE (CPU_PARSE / HEAVY)
                                                                      |
                                                                      v
FILE_FIBER_DONE <--- [FILE_FIBER_LOWER (CPU_LOWER / HEAVY)] <--- FILE_FIBER_DEPS <--- FILE_FIBER_PUBLISH
```

- **Zero-regression compatibility**: `file_fiber_begin_v1` delegates to
  `file_fiber_begin_carbon_v1` with `carbon_file_fiber_options_default()`,
  keeping all existing callers and specs 100% unchanged.
- **Driver integration (`driver_parse_shard_entry.spl`)**:
  - Claims windows in Carbon LPT order (`parse_fiber_claim_lpt_window_v1`).
  - Configures Carbon lane caps via `SIMPLE_CARBON_HEAVY_FILE_BYTES` (default 64 KiB).
  - Applies Carbon lane caps & LPT sorting to both the standard and
    `SIMPLE_FILE_TLDR_ASYNC=1` (`AsyncRef` TLDR bridge) paths.
  - Supports opt-in real async `FiberIoReactorV1` disk reads via
    `SIMPLE_PARSE_FIBER_ASYNC_IO=1` (passing `content: ""` so `OPEN` -> `READ`
    runs through `io_uring`/IOCP and feeds `run.source[i]` to both full parse
    and skeleton warming).

### 2.3 Shared Carbon Multi-Process Pool + Multi-Fiber Crash Failover (`CarbonProcessPoolV1`)

Shared by **both the build runner and the test runner** inside
`src/lib/common/task_runner/fiber_scheduler.spl` (0 closure bloat):

- **Multi-process pool (`pool_size` processes) × multi-fiber concurrency
  (`fibers_per_process` fibers per process):** Parent launches pooled worker
  processes and feeds each idle process an LPT-ordered batch of up to
  `fibers_per_process` items executed asynchronously through `FiberSchedV1`.
- **Automatic crash failover to dedicated isolated processes:**
  1. When pooled process `slot` crashes (`carbon_pool_process_crashed`), any
     items in its batch that already committed `DONE`/`FAILED` remain committed.
  2. Every still-in-flight item from the crashed batch is atomically reclaimed,
     escalated to `CARBON_MODE_DEDICATED`, and dispatched onto its own
     **dedicated single-item process** (`1 process = 1 fiber = 1 item`) so a
     crashing test or compile unit cannot take down healthy sibling fibers.
  3. The crashed pool slot is automatically restarted (`CARBON_DISPATCH_RESTART_POOL`,
     bounded by `max_pool_restarts`) to heal pool capacity for remaining
     pending work.
  4. If an isolated dedicated process crashes again and exhausts
     `max_item_retries`, the item is marked `CARBON_ITEM_EXHAUSTED` with exact
     crash attribution (no infinite restart loop).
- **Wired into both runners:**
  - **Test runner (`src/lib/nogc_sync_mut/test_runner/test_runner_async.spl`):**
    `test_runner_carbon_pool_begin_v1` + automatic dedicated-process crash
    failover inside `run_tests_parallel_with_monitoring` (`SIMPLE_TEST_CRASH_FAILOVER`,
    default `"1"`, and `SIMPLE_TEST_POOL_FIBERS`, default `4`).
  - **Build runner (`src/compiler/80.driver/driver_build/native_file_worker_v1.spl`,
    `driver_parse_shard_entry.spl`):** `native_build_carbon_pool_config_v1`,
    `native_build_carbon_pool_begin_v1`, `native_build_exit_is_crash_v1`, and
    `SIMPLE_BUILD_POOL_FIBERS` (default `4` fibers per pooled parse process).
  - **SDN receipt:** `carbon_pool_receipt_sdn` emits
    `schema: simple-carbon-process-pool-v1`.

## 3. Compiler & Interpreter `sync_*` Library Audit & Ratchet

### 3.1 Baseline Inventory (`scripts/audit/compiler_sync_io_baseline.sdn`)

Auditing all 2,550 `.spl` files across `src/compiler/`, `src/app/cli/`, and
`src/app/io/` established the current blocking sync-library footprint:

- **Total `nogc_sync_mut.*` / `gc_sync_mut.*` imports:** `1,213`
- **Total blocking `std.io_runtime` / `nogc_sync_mut.io_runtime` imports:** `488`
- **Total `nogc_sync_mut.concurrent.thread` imports:** `8`
- **Largest sync-IO surfaces:** `80.driver` (434), `70.backend` (218),
  `app.cli` (195), `app.io` (150), `10.frontend` (64), `99.loader` (47),
  `20.hir` (35), `35.semantics` (25), `00.common` (22), `50.mir` (11),
  `95.interp` (11), `60.mir_opt` (1).
- **Interpreter (`95.interp`):** Blocking sync IO is concentrated in
  `interpreter/llvm/tools.spl` (9 imports) and `interpreter/llvm/target.spl`
  (`process_run`), while `mir_interpreter.spl` and `execir.spl` only read
  environment variables and fault-detection state.

### 3.2 Enforcement (`scripts/audit/compiler-sync-io-audit.shs`)

1. **Pure Carbon/Async Core Hard-Fail Gate**: Forbids blocking
   `nogc_sync_mut.io*`, `nogc_sync_mut.concurrent.thread`, `gc_sync_mut.*`,
   and `std.io_runtime` imports in:
   - `src/lib/common/task_runner/fiber_scheduler.spl`
   - `src/compiler/80.driver/driver_build/parse_fiber_claim_window_v1.spl`
   - `src/compiler/80.driver/driver_build/file_fiber_tldr_bridge_v1.spl`
   - `src/lib/nogc_async_mut/fiber/io_reactor.spl`
   - `src/lib/nogc_async_mut/fiber/work_queue.spl`
2. **Shrink-Only Per-Layer Ratchet**: Fails CI if any compiler, interpreter,
   or CLI layer increases its `sync_lib_imports`,
   `blocking_io_runtime_imports`, or `sync_thread_imports` above
   `scripts/audit/compiler_sync_io_baseline.sdn`.

## 4. Remaining Follow-Up Milestones

1. **Frontend `ParseContext` (remove ~603 frontend globals)**: Required before
   in-process multi-threaded parsing is safe alongside process-level parse
   fibers (`10.frontend/core/{types,lexer,parser}.spl`).
2. **Native generic `Future<T>` codegen fix**: Resolve
   `native_generic_future_await_refused_2026-11-29` so `stage_async_v1.spl`
   can flip `StageAwaitLaneV1` from `Direct` to `Awaited` in AOT-native builds.
3. **Wire host callbacks for `CACHE_CHECK`, `NET_FETCH`, and `LOWER` in
   `native-build`**: Connect `FileFiberRunV1`'s new async cache/net/lower
   callbacks to the CAS daemon and HIR/MIR worker pool so a single Carbon
   scheduler orchestrates the entire build DAG end-to-end.

## 5. Carbon Versioned Library Packs (`nogc_*` / `gc_*` / `common` + Compiler Layers)

Instead of recompiling individual `.spl` files on every edit or running full
monolithic rebuilds, Simple packages libraries into **16 versioned domain/layer
packs** declared in `config/build/carbon_lib_packs.sdn` (`schema: simple.carbon-lib-packs/v1`):

- **Stdlib packs (10):** `simple_common`, `simple_nogc_sync_immut`,
  `simple_nogc_async_immut`, `simple_nogc_sync_mut`, `simple_nogc_async_mut`,
  `simple_nogc_noalloc`, `simple_gc_sync_immut`, `simple_gc_async_immut`,
  `simple_gc_sync_mut`, `simple_gc_async_mut`.
  *(Transition note: while `src/lib` retains cross-category SCC edges,
  `config/build/stdlib_static.sdn` stays the umbrella link group until those
  cross-edges are severed; `carbon_lib_packs.sdn` defines the target 16-pack
  boundary and enforces version checks locally.)*
- **Compiler packs (6):** `compiler_front`, `compiler_hir`, `compiler_mir`,
  `compiler_codegen`, `compiler_interp`, `compiler_driver`.
- **DOD incremental planner (`src/compiler/80.driver/libver/pack_plan.spl`):**
  `CarbonLibPackPlanV1` tracks dense integer-indexed parallel arrays for
  source/interface digests, semver/ABI versions, dependency edges, topological
  waves, and actions (`UP_TO_DATE`, `REBUILD_LIB`, `RELINK_ONLY`,
  `REBUILD_AND_RELINK`, `VERSION_BUMP_REQUIRED`).
  - **Body-only lib edit** (`source_digest` changed, `iface_digest` unchanged):
    rebuilds **only** that single pack (`REBUILD_LIB`); unchanged library
    dependents remain `UP_TO_DATE`; binary/exe consumers perform `RELINK_ONLY`
    through `DEPENDENCY_MANIFEST_SCHEMA_V2` reverse-topological archive linking
    (`target_executor.spl`, `native_dependency_inputs.spl`).
  - **Public interface edit** (`iface_digest` changed): requires a `semver` or
    `abi_major` bump (`scripts/build/build-carbon-libs.shs --check-versions`)
    and marks downstream dependents `REBUILD_AND_RELINK`.

## 6. Host-Signed CI Check Attestation v2 (`simple.ci-host-attest/v2`)

Local hosts can attest specific CI check items (`compile`, `test`, `lint`,
`check`, `audit-env`, `audit-sync-io`, `audit-primitive-api`, `version-check`,
`lib-pack-selftest`) without weak self-attestation or LLM mimicry:

- **Trust registry (`config/check/ci_trusted_hosts.sdn`):** SDN table listing
  each approved `host_id`, `principal`, `pubkey_sha256`, `ssh_pubkey`,
  `salt_commit_sha256`, `require_ci_salt`, `allowed_checks`, `max_age_hours`,
  and `status` (`active`|`revoked`), read strictly from the **BASE** branch in
  `.github/workflows/ci-host-attest-verify.yml` (`pull_request_target`).
- **Closed execution-only signer (`scripts/check/ci-host-attest.shs`):** Has
  **no** `--results`, `--skip-run`, `--force-pass`, `--status`, or `--mock`
  flags. Requires clean committed git state, private key + 32-byte salt
  outside the repo at `0600`, executes every requested allowlisted check from
  `config/check/ci_attest_checks.sdn`, hashes stdout/stderr into
  `transcript_sha256`, binds `commit` + `tree` + `checks_digest` +
  `salted_binding`, and signs via `ssh-keygen -Y sign -n simple-ci-host-attest-v2`.
- **Anti-LLM-mimic salt:** Generated out-of-repo by
  `scripts/setup/setup-ci-host-key.shs`. Only `salt_commit_sha256` lives in git;
  the raw salt never enters git so an LLM reading the repo cannot forge
  `salted_binding`. CI verifies against `CI_HOST_SALT_<HOST_ID_UPPER>` when
  `require_ci_salt: true`.
- **Fail-closed verifier (`scripts/check/verify-ci-host-attest.shs`):** Rejects
  any PR touching trust/attest/workflow files, tampered payloads, expired
  timestamps, disallowed checks, swapped `cmd_sha256`, or missing/wrong salt.
- **Consumer (`.github/workflows/build-binaries.yml`):** the base-run workflow
  publishes its answer with `scripts/check/signed-build-decision.shs decide`;
  the build workflow accepts it with `import`, using the copy at the merge's
  base parent. A valid `stage2-linux-x86-64` check excuses the Linux Stage 2
  lane and its smoke test. Seeds and MinGW are always built. A missing, expired,
  revoked, wrongly signed or wrong-commit receipt, a head that does not contain
  the live base, a PR that edits `.github/`, `scripts/` or `config/`, a re-run,
  an API error, or a newest
  decision run that is not a success of the same label event, all mean the full
  remote build. `Build report` fails on any
  skipped, cancelled or failed job that no decision covers. An excused lane
  uploads no binary, so it is not a distribution PASS.
- **Using it:** on a host whose trust row allows `stage2-linux-x86-64`, run
  `sh scripts/check/ci-host-attest.shs --checks stage2-linux-x86-64 --note --push-note`
  on the PR head, then add the `ci:full` label. The note must be there before
  the label: the decision is made once, on the label event. GitHub takes the
  verify workflow from the default branch, so it must be on `main` too.
