# BuildRunner Local Scheduler: 6 GiB Cgroup Clamps, Authenticated Loopback TCP IPC & P1/P2 Proof

**Date:** 2026-12-30  
**Branch:** `work/rel100-bls-6gb-unixipc-p1p2-20261230` (base `release/1.0.0` @ `0215c938967`)  
**Host:** Linux `aarch64` (14 CPUs, systemd-scope / cgroup v2)  
**Compiler:** `/tmp/w21-stage2-fresh/simple` (`file -> obj`, `SIMPLE_FILE_WORKERS=1`)

## Summary

This follow-on completes Items 1, 2, and 3 on top of Milestone 4 (PR #22371):

1. **Item 1 — Compiler-side `<= 6 GiB` cgroup batch clamps:** Raised `NATIVE_FILE_WORKER_LOW_TREE_CAP_KIB_V1` from `4 GiB` to `6 GiB` and wired cgroup v2 `memory.max` / `SIMPLE_PROCESS_TREE_RSS_CAP_KIB` into staged-codegen low-memory batching. Verified with interpreter unit/integration specs and sequential `simple check`. (An unwired `batch_mir_reclaim_enabled_for_cap_v1` helper was removed during PR #22436 review because the `6 GiB` build still OOMed on `sha512` alone.)
2. **Item 2 — Low-latency authenticated loopback TCP IPC (`scheduler.ipc`) + `scheduler-bench`:** Added `src/lib/nogc_async_mut/net_service/local_framed_tcp_v1.spl` (owning all loopback socket/frame I/O per `local-net-access-owner`) and `src/app/buildrunner/local_scheduler_ipc_v1.spl` (`127.0.0.1:0`, owner-only `<dir>/ipc/scheduler.ipc` with `random_hex(32)` token and `constant_time_compare` from `0ef3d1d34d7`, bounded `65536`-byte line-framed codec with single frame deadline) with transparent `std.daemon_sdk` file-spool fallback. Live `scheduler-bench` cut grant+release **pair** latency from **`208 ms` p50 / `209 ms` p95** (file-spool) to **`11.6 ms` p50 / `15.9 ms` p95** (`~5.8 ms` p50 / `~7.9 ms` p95 per single RPC; **17.9x faster** p50 than file-spool and **28.9x faster** than Milestone 4's `336 ms` CLI baseline), and cut live **`COMPETE N=4`** from **`843 ms`** to **`72 ms`** (**11.7x faster**) with **`0` spool responses written**.
3. **Item 3 — Live OS proofs & `buildrunner/main.spl` check probe:**
   - Live `6 GiB` swapless cgroup `native-build` diagnostic recorded (`126/133` modules compiled at `379–1270 MiB` resident under `batch=4`; `lib.common.crypto.sha512` alone and `fork-m27` still hit `6 GiB` — honestly documented below).
   - Live `simple_local_scheduler` native ELF built cleanly (`132` modules, `114` objects, SHA-256 `2213458ffb821c2fe9c18bcca8229e8a49e6c310e5cd58d5cd6a7c71f478c83f`, `BuildID[sha1]=15f78f4c7fdd7d9f4c92297a8205ab5c42c5cfba`).
   - Live P1 (`rust_seed`), P2 (`bootstrap_coarse`), `phase2_resume`, and oversized (`4096 MiB` -> `exit 2`, `structural_ram`) bootstrap lifecycle verified against the live daemon (`active_grant_count: 0`, `queued_action_count: 0`, `IPC_CLEANED=1`).
   - Parallel isolated-worktree `simple check src/app/buildrunner/main.spl` probe (`timeout 900`) recorded honestly (`RC=124`, `900612 ms`, `137/1097` HIR modules lowered, `0` errors seen, cgroup peak `9.09 GiB`).

> Note: Windows Job Object and macOS `vm_stat` live host qualification runs remain out of scope on this Linux host.

## Item 1: Compiler-Side `<= 6 GiB` Cgroup Clamps

| File | Change |
| --- | --- |
| `src/compiler/80.driver/driver_build/native_file_worker_v1.spl` | Raised `NATIVE_FILE_WORKER_LOW_TREE_CAP_KIB_V1` from `4194304` (4 GiB) to `6291456` (6 GiB) so `<= 6 GiB` cgroup/tree caps clamp fork batch from `16` to `4` while keeping `7,800,000 KiB` at `16`. |
| `src/compiler/80.driver/driver_build/native_staged_codegen.spl` | Added `NATIVE_STAGED_CODEGEN_LOW_MEM_TREE_CAP_KIB_V1 = 6291456`, `native_staged_codegen_low_memory_for_cap_v1`, and `_native_staged_enforced_tree_cap_kib_v1`, wired into `native_staged_codegen_batch_size_for_mode_v1`. |
| `test/01_unit/compiler/driver/tight_6gb_cgroup_batch_clamp_spec.spl` | New unit spec covering `<= 6 GiB` fork/staged clamp boundaries (`2/2 PASS` after removing unwired MIR reclaim helper). |

### Unit & Integration Spec Verdicts (Interpreter Mode)

| Spec | Result |
| --- | --- |
| `test/01_unit/compiler/driver/tight_6gb_cgroup_batch_clamp_spec.spl` | `2/2 PASS` (unwired MIR reclaim case removed) |
| `test/01_unit/app/cli/build_parallel_perf_mem_regression_spec.spl` | `17/17 PASS` |
| `test/01_unit/compiler/driver/native_staged_codegen_spec.spl` | `16/16 PASS` |
| `test/01_unit/compiler/memory/batch_memory_reclaim_spec.spl` | `5/5 PASS` |
| `test/01_unit/app/buildrunner/local_scheduler_ipc_v1_spec.spl` | `7/7 PASS` (after `0ef3d1d34d7` + `net_service` extraction) |
| `test/01_unit/app/buildrunner/local_scheduler_providers_v1_spec.spl` | `4/4 PASS` |
| `test/01_unit/app/buildrunner/local_scheduler_milestone4_bench_spec.spl` | `4/4 PASS` |
| `test/01_unit/app/buildrunner/local_scheduler_admission_spec.spl` | `8/8 PASS` |
| `test/02_integration/app/buildrunner/local_scheduler_daemon_multi_client_spec.spl` | `3/3 PASS` (re-run after daemon wakeup loop update) |

**Total:** `66/66 PASS`, `0` failed, `0` stubs.

### Live `6 GiB` Swapless Cgroup `native-build` Diagnostic (`task-760`)

Run with pinned `/tmp/w21-stage2-fresh/simple` inside `systemd-run --user --scope --property=MemoryMax=6442450944 --property=MemorySwapMax=0 --property=OOMPolicy=continue`, passing the clamped knobs (`SIMPLE_LOW_MEMORY=1 SIMPLE_FILE_WORKER_BATCH=4 SIMPLE_BATCH_MIR_RECLAIM=1 SIMPLE_RC_RAW_GRAPH=1 --threads 1`):

- **Result:** `RC=1`, `ELAPSED_MS=1555740` (25m56s)
- **Peak:** `CG_PEAK_BYTES=6442450944` (hit `6 GiB` cap)
- **Events:** `low 0 high 0 max 387346 oom 3 oom_kill 2 oom_group_kill 0`
- **What improved:** `126/133` modules compiled under `batch=4` with typical fork-worker resident memory of **`379–1270 MiB`** (down from `3,185 MiB` at `batch=8` in Milestone 4).
- **What still exceeded `6 GiB`:**
  1. `fork-m18` crashed with `SIGKILL` compiling **`lib.common.crypto.sha512` alone** (`mir_claimed=1`) alongside the coordinator.
  2. `fork-m27` crashed with `SIGKILL` on a 4-module batch (`local_scheduler_pressure_v1`, `local_scheduler_core_v1`, `resource_contract_v1`, `convert`).
  3. `fork-m29` caught the initial `local_scheduler_ipc_v1.spl` HIR error (`wt.written` instead of `wt.accepted_bytes`), fixed immediately after.
- **Takeaway:** Clamping batch size to `4` eliminates the multi-module `3.2 GiB` batch blowup, but fitting the entire `simple_local_scheduler` native build inside a hard `6 GiB` swapless cgroup additionally requires reducing single-module MIR/codegen peak on `lib.common.crypto.sha512` and coordinator memory (`1.29 GiB` in `task-760`).

## Item 2: Authenticated Loopback TCP IPC (`scheduler.ipc`)

### Design Discovery

Initial live testing used `std.nogc_sync_mut.io.local_ipc_v1` (`AF_UNIX` + `SO_PEERCRED`), which surfaced two runtime constraints:

1. `src/runtime/runtime.c:1053` (`spl_file_exists`) uses `fopen(path, "r")`, which returns `false` for Unix-domain sockets (`S_IFSOCK`) on Linux.
2. `src/runtime/runtime_local_unix_v1.h:585-586` (`lu_accept_impl_v1`) explicitly **forbids same-UID clients** (`(uid_t)expected_uid == slot->service_uid` returns `-1`, enforcing cross-user gateway isolation only).

Rather than modifying `src/runtime/` and weakening gateway isolation, `local_scheduler_ipc_v1.spl` switched to **authenticated loopback TCP** via `std.nogc_async_mut.net_service.local_framed_tcp_v1` (owning all `rt_io_tcp_*` access per `local-net-access-owner`):

- Daemon binds `127.0.0.1:0` and atomically writes owner-only `<dir>/ipc/scheduler.ipc` (`addr`, `random_hex(32)` `token`, `pid`; mode `0o600` inside an owner-only `ipc` directory, hardened in `0ef3d1d34d7`).
- Bounded (`65536`-byte) line-framed `REQ_V1`/`RESP_V1` codec fails closed on malformed, truncated, oversized, or wrong/missing-token frames (using `constant_time_compare`) and enforces a single total frame deadline (`500 ms` server, `timeout_ms` client).
- Daemon drains queued connections non-blockingly (`wait_ms=0`) and waits inside `io_tcp_accept_timeout(fd, <= 20 ms)` for immediate wakeup instead of `thread_sleep`.
- Clients fall back transparently to `std.daemon_sdk` file-spool when `<dir>/scheduler.ipc` is absent, malformed, or unreachable.
- `scheduler-bench` probes live transport directly (never relying on `file_exists`) and reports exact `transport`, `min/p50/p95/max` in `us` and `ms`.

### Live Benchmark Comparison (`50` Grant + Release Iterations = `100` RPCs)

| Transport / Run | `p50` (pair) | `p95` (pair) | `min` / `max` | Est. per-RPC `p50` / `p95` | `COMPETE N=4` | Spool responses |
| --- | --- | --- | --- | --- | --- | --- |
| Milestone 4 CLI (file-spool) | `336 ms` | — | — | — | `843 ms` | all |
| File-spool `scheduler-bench` (same host) | `208 ms` (`208,637 us`) | `209 ms` (`209,841 us`) | `206` / `212 ms` | `~104` / `~105 ms` | — | `101+` |
| **Authenticated `loopback_tcp` (`scheduler.ipc`)** | **`11 ms` (`11,620 us`)** | **`15 ms` (`15,879 us`)** | **`10` / `18 ms`** | **`~5.8` / `~7.9 ms`** | **`72 ms` (`4/4 OK`)** | **`0`** |

- **Pair speedup vs file-spool:** `17.9x` faster at `p50`, `13.2x` faster at `p95` (`28.9x` faster than Milestone 4's `336 ms` CLI baseline).
- **Per-RPC latency:** `~5.8 ms` p50, `~7.9 ms` p95 (within the `max(10 ms, 5%)` single-RPC guardrail; remaining floor is the two atomic `leases.sdn` journal persists per grant+release pair).
- **`COMPETE N=4`:** `4/4 OK` (`g-1-51..54`, `rrc=0`) in **`72 ms`** (`11.7x` faster than Milestone 4's `843 ms`); daemon `VmHWM` = **`49,984 kB` (`48.8 MiB`)**; post-run `active_grant_count: "0"`, `queued_action_count: "0"`.

## Item 3: Native Build, P1/P2 Bootstrap Proof & `simple check`

### Native ELF Artifact (`task-933`)

- **Command:** `native-build --threads 4 --source src/lib --source src/app --entry-closure --entry src/app/buildrunner/local_scheduler_main.spl`
- **Closure:** `132` modules (`114` objects, `18` objectless), zero `src/compiler/**` deps
- **Elapsed:** `1,285,230 ms`
- **SHA-256:** `2213458ffb821c2fe9c18bcca8229e8a49e6c310e5cd58d5cd6a7c71f478c83f`
- **Format / BuildID:** `ELF 64-bit LSB pie executable, ARM aarch64`, `BuildID[sha1]=15f78f4c7fdd7d9f4c92297a8205ab5c42c5cfba`

### Live P1 / P2 Bootstrap Coordination Proof

Dry-runs (`exit 0`):
- `scripts/bootstrap/bootstrap.shs --dry-run --from=1 --to=2 --local-scheduler-dir=...` -> `PHASE_PLAN|phase=1|product=all|--backend=llvm`, `PHASE_PLAN|phase=2|product=all|--backend=llvm`
- `scripts/bootstrap/phase1.shs --dry-run` -> `PHASE1_PLAN|backend=llvm|win_config=mingw|abi=gnu|...`
- `scripts/bootstrap/phase2.shs --dry-run` -> `PHASE2_PLAN|backend=llvm|win_config=mingw|abi=gnu|...|composition=core-host-slim`

Live `scripts/bootstrap/bootstrap-local-scheduler.shs` (`SIMPLE_LOCAL_SCHEDULER_REQUIRED=1`, against `loopback_tcp` daemon with `2048 MiB` / `4` CPU slots):

| Step | Class | Request | Result |
| --- | --- | --- | --- |
| `phase1` | `rust_seed` | `2` CPU, `512 MiB` | `P1_ACQ_RC=0`, `grant_id=g-1-55`, `P1_RECEIPT=OK`, `P1_REL_RC=0` |
| `phase2` | `bootstrap_coarse` | `2` CPU, `768 MiB` | `P2_ACQ_RC=0`, `grant_id=g-1-56`, `P2_RECEIPT=OK`, `P2_REL_RC=0` |
| `phase2_resume` | `bootstrap_coarse` | `2` CPU, `768 MiB` | `P2R_ACQ_RC=0`, `grant_id=g-1-57`, `P2R_REL_RC=0` |
| `phase2_oversize` | `bootstrap_coarse` | `2` CPU, `4096 MiB` | `P2O_ACQ_RC=2` (`structurally_impossible`, `structural_ram`), `HELD=0` |

Final state: `active_grant_count: "0"`, `queued_action_count: "0"`, `SPOOL_RESPONSES_TOTAL=0`, `STOP_RC=0`, `DAEMON_EXITED=1`, `IPC_CLEANED=1` (`scheduler.ipc` deleted cleanly).

### Sequential `simple check` & Bounded `buildrunner/main.spl` Probe

| Target | Result | Elapsed / Peak |
| --- | --- | --- |
| `native_file_worker_v1.spl`, `native_staged_codegen.spl`, `batch_memory_reclaim_v1.spl` | **PASS** (`3 file(s)`) | `178.5s` / `610.8s` / `949.8s` (`task-787`) |
| `src/app/buildrunner/local_scheduler_main.spl` | **PASS** (`1 file(s)`) | `461.4s` (`task-787`) & re-verified after TCP IPC edit (`task-933`) |
| `src/app/buildrunner/main.spl` (isolated detached worktree, `timeout 900`) | **TIMEOUT (`RC=124`)** | `900,612 ms`, `137/1097` HIR modules lowered (`0` errors seen), cgroup peak `9,763,164,160` bytes (`9.09 GiB`) |

## Remaining Follow-On Items

1. Reduce single-module MIR/codegen peak (`lib.common.crypto.sha512`) and coordinator RSS (`1.29 GiB`) so a standalone `native-build` of `simple_local_scheduler` completes inside a hard `6 GiB` swapless cgroup with `oom 0 oom_kill 0`.
2. Optional: move `leases.sdn` journal flush off the hot `grant+release` path (or batch fsyncs) if sub-`10 ms` *pair* latency is desired.
3. Run live Windows Job Object and macOS `vm_stat` qualification on native Windows/macOS hosts.
