---
id: stage2_one_module_build_276s_vs_10s_first_object_2026-11-19
status: VERIFICATION-PENDING (2026-12-06)
severity: high
discovered: 2026-11-19
discovered_by: xc phase-2 WSL rebuild (release/1.0.0 eb20b33db6a)
related: scripts/bootstrap/bootstrap-from-scratch.sh (COMPILER_BUILD_TIMEOUT_SECONDS, default 180, line ~2340)
related: src/compiler/bootstrap_admission/p2_add.spl
---

# Stage 2 compiler needs 276 s to build a 1-module program (target: first object in 10 s)

## Symptom
Phase-2 bootstrap (WSL Ubuntu-24.04, 64 GB, 12 jobs) built Stage 2 in 2584 s, then
Stage 2 sanity aborted: `sanity FAIL - frontend smoke exited 124`, log
`bounded-log-error: timeout`, `timeout_seconds=180`. The abort message pointed at
`bootstrap_stage2_empty_mir_bodies_2026-07-05` — misleading.

## Diagnosis (not a hang, not empty MIR)
Running the rejected stage2 binary directly on `p2_add.spl`
(`native-build ... --backend llvm`, 1500 s timeout) finished rc=0 in **276 s**,
~2.4 GB peak RSS, one core busy. The output binary printed `5` (correct), so MIR
bodies are real. The 180 s sanity timeout is simply below the real cost.

## Measured breakdown (1 module)
- ~16 s source loading (`phase=load_sources`) on EVERY worker re-entry
  (`[coordinator-route]`/`[positional-route]` restarts), repeated per child.
- HIR/MIR for the single module: ~13 s / <1 s (`elapsed_ms` 16-30 s).
- ~200+ s in native compile + link after `phase=native_compile`, with the log idle.
Owner target: first object within 10 s per file (memory: first-object-in-10s).

## Workaround
`COMPILER_BUILD_TIMEOUT_SECONDS=900` (env knob) — used for the rerun.

## To do
- Profile native_compile/link for a 1-module build; remove per-re-entry source reload.
- Repro/regression: perf budget spec for p2_add native-build (target <=10 s first object).
- Also: abort pointer in bootstrap-from-scratch.sh corrected (this PR).

## Windows Stage 2 Diagnosis & Root-Cause Fix (2026-12-06, Lane 5)

### Pinned Stage 2 Failure Evidence (`pinned-2c9b421caa60`, `x86_64-pc-windows-gnu`)
- Pinned Stage 2 binary `5ba0a4cd...` (`C:\dev\wt\dlbin\stage2-rejected-5ba0\simple.exe`, built in `3722.6s`: `3238.5s` compile + `484.1s` link).
- `terminal.stage2-sanity.env` / `frontend-bootstrap-0.status.env`:
  - `scv_prime_raw_status=124` (timeout at `timeout_seconds=1800`)
  - `p2_add_raw_status=0` (~`1356s`: `8:53:31 AM` -> `9:16:07 AM`)
- `stage2-sanity.env.frontend-bootstrap-0.log.scv-prime`:
  - SCV cold-init + cold-apply + `[parse-closure]` + `[cache-scope] published source=orchestrator` completed in `347s` (`8:23:31 AM` -> `8:29:18 AM`).
  - The remaining `1,453+s` compiled only 26 of 45 runtime C TUs serially (`stage2-tmp/simple_rt_220076_*.o`, `8:29:48 AM` -> `8:53:18 AM`, 30-83s per TU including `runtime_alloc_observer.o` 66s and `runtime_simd_case.o` 70s) until hitting the `1800s` timeout.

### Live Profiling on `stage2-rejected-5ba0\simple.exe`
- **No `--source` closure (`probe1`, 90s cap):** spent all 90s inside `scv_compile_snapshot_acquire_cost_v2` materializing 6,992 files (~78 files/s) for full `src/`.
- **One-module `--source src/compiler/bootstrap_admission` + `SIMPLE_RT_OBJ_CACHE=1` (`probe2`/`probe5`/`probe6`):**
  - Worker completed parse+HIR in `1.07s`, MIR in `0.23s`, LLVM codegen (first `.o`) in `4.38s` (`5.68s` total after worker startup/SCV validate), then stalled `14-23s` per runtime C TU inside `driver:link`.
  - Raw tool microbenchmarks on this Windows host: `llvm-nm.exe runtime_native.o` = `7,729 ms`; `clang.exe` on `runtime_native.c` (`5.58 MB` / `101,964` preprocessed lines) took `-E=596ms`, `-c=7,403ms`, `-###=561ms`; `clang.exe` on `runtime_alloc_observer.c` took `-E=867ms`, `-c=154ms`, `-###=109ms`.
- **Same fixture with `SIMPLE_RT_OBJ_CACHE=0` (`probe4`, 120s cap):** exited `rc=0` in `110.27s` and emitted working `p2_add.exe` (prints `5`): coordinator SCV `46s`, worker startup + SCV validate `12.07s`, LLVM codegen `8.20s`, `driver:link` (45 C TUs via `runtime_c_compile_parallel_batch_v1`) `39.74s`.
- **SCV trace (`probe7`, `SIMPLE_INVENTORY_TRACE_ATTEMPT`):** `inventory-trace-v1 ... phase=cost inventory_ns=76433025500 snapshot_ns=732867100` (`76.43s` on `cold=false`, `events=111`, `published=false`), caused by `check_windows_bytes = not cold_init and host_os() == "windows"` in `src/app/compiler_entrypoint/inventory_events.spl:1030,1120` re-hashing tracked `src/` bytes on every warm Windows invocation.

### Root Causes Fixed in `src/compiler/70.backend/backend/` (Lane 5)
1. **Serial Windows runtime C caching & redundant subprocess/hashing work (`runtime_compiler.spl`, `runtime_object_cache_windows.spl`, `runtime_c_compile_pool_v1.spl`):**
   - `runtime_compiler.spl` previously serialized all 45 runtime C TUs through `runtime_windows_cached_compile_v1`, spawning 4 serial `clang.exe` processes (`-E`, `-###`, `-c`, `-###` = 180 serial spawns) on a cold cache miss, parsing 5.5 MB `.i` linemarkers char-by-char via `substring(pos, pos + 1)`, and re-hashing ~200+ shared headers per TU in both `_runtime_windows_collect_dep_hashes_v1` and `runtime_windows_cache_publish_batch_v1`.
   - Added `runtime_c_run_parallel_jobs_v1` and `runtime_windows_cached_compile_batch_v1` / `runtime_windows_cached_compile_batch_with_runner_v1`, wired into `runtime_compiler.spl`, so Windows runtime C compilation runs `-E` and `-c` across a bounded multi-process pool, deduplicates `-###` driver plan checks once per unique normalized flag template, adds slice + `raw_seen` fast-path parsing in `runtime_windows_extract_linemarker_headers_v1`, and shares verified dependency digests within the batch and `runtime_windows_cache_publish_batch_v1`.
2. **7.7 s external `llvm-nm.exe` spawn (`runtime_tagged_callback_owner_v1.spl`):**
   - Added an in-process PE/COFF symbol check via `coff_scan_symbols_only` (`file_read_bytes_result`), eliminating the `~7.7s` `llvm-nm.exe` spawn on Windows while retaining `nm` fallback for non-COFF objects.

### Verification Status (`VERIFICATION-PENDING (2026-12-06)`)
- Unit, integration, and SPipe acceptance regressions (`windows_runtime_cache_batch_perf_spec.spl`, `windows_runtime_cache_parallel_integration_spec.spl`, `stage2_one_module_windows_build_perf_spec.spl`) pass on the seed runner; end-to-end Windows Stage 2 native-build latency improvement awaits Wave 3 Stage 2 rebuild.
- Secondary host-side bottleneck (`src/app/compiler_entrypoint/inventory_events.spl:1030,1120` `check_windows_bytes`, `76.43s` on warm `inventory_ns`) remains outside `src/compiler/**` and is left for Wave 3 / entrypoint follow-up.
