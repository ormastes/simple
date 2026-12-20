# Formal Carbon Review: Carbon Fiber-Launchable Compiler + CPU/IO/Wait Profiler & Fibers-Per-Process Sizer

**Date:** 2026-12-08  
**Branch:** `work/carbon-fiber-compiler-20261208` (`origin/release/1.0.0` @ `8ff97f856139`)  
**Implementation:** [`src/app/buildrunner/compiler_fiber_launcher_v1.spl`](../../../src/app/buildrunner/compiler_fiber_launcher_v1.spl)  
**SPipe Spec & Manual:** [`test/03_system/compiler/build_perf/carbon_fiber_launchable_compiler_spec.spl`](../../../test/03_system/compiler/build_perf/carbon_fiber_launchable_compiler_spec.spl) | [`carbon_fiber_launchable_compiler_spec.md`](../../06_spec/03_system/compiler/build_perf/carbon_fiber_launchable_compiler_spec.md)  
**Plan & Design:** [Plan](../../03_plan/compiler/perf/carbon_fiber_launchable_compiler_plan_2026-12-08.md) | [Architecture](../../04_architecture/carbon_fiber_launchable_compiler.md) | [Detail Design](../../05_design/carbon_fiber_launchable_compiler.md)

---

## 1. Review Verdict

**STATUS: PASS — APPROVED FOR MERGE TO `release/1.0.0`**

---

## 2. Carbon 16-Pack DAG, Semver & ABI Compliance Check

| Check | Result | Evidence |
|---|---|---|
| **Pack placement** | **PASS (`0` pack edits)** | `src/app/buildrunner/compiler_fiber_launcher_v1.spl` resides in the BuildRunner application layer (`app.buildrunner`), outside all 16 packs in `config/build/carbon_lib_packs.sdn`. |
| **Dependency DAG / Cycles** | **PASS (`0` new cycles)** | Imports only downward from `app.io.env_ops`, `std.common.task_runner.compiler_service`, and `std.common.task_runner.fiber_scheduler` (`simple_common`). |
| **Semver & ABI stability** | **PASS (`0` unintended bumps)** | Zero `pub` symbols added to or modified in any `simple_*` or `compiler_*` library pack. |
| **Zero duplication** | **PASS** | Composes `ByteTokenPipelineV1`, `PipelineUnitV1`, `CarbonProcessPoolConfigV1`, and `CompilerServiceUnitV1` directly without duplicating `compiler_service_adapter.spl` or `async_build_compiler_linker_v1.spl`. |
| **Direct `rt_*` / env guard** | **PASS** | `0` `extern fn` / `rt_*` declarations; env reads use `app.io.env_ops.{env_get}` (`scripts/audit/direct-env-runtime-guard.shs` PASS). |
| **Lazy global arrays** | **PASS (`0` globals)** | Pure structs, functions, and instance-owned `CompilerFiberLauncherV1` state; zero module-level `var` arrays. |

---

## 3. Slim-Core Closure Impact Check

- `src/app/cli/main.spl` and `default_composition.spl` are **untouched** (`0` new imports, `0` new transitive modules).
- `DEFAULT_COMPOSITION_CLOSURE_CEILING` (`26`) and `CLI_MAIN_CLOSURE_CEILING` (`1669`) receive **`0` closure growth** from this change.

---

## 4. `parallel-ownership` & Transient-Scope Safety Audit

| Invariant | Status | Verification |
|---|---|---|
| **Immutable input + fiber-created output** | **PASS** | Each fiber receives immutable `CompilerServiceUnitV1` + isolated `CompilerFiberContextV1` (`fiber_id`, `arena_budget_bytes`, `transient_scope_paused = true`, `parse_ctx_isolated = true`) and returns a fresh `CompilerFiberStageOutcomeV1`. |
| **Bounded transport & backpressure** | **PASS** | Executed through `ByteTokenPipelineV1` (`pipeline_new_v1`, `pipeline_poll_ready_v1`, `pipeline_complete_stage_v1`) honoring `mem_budget_bytes`, `max_byte_tokens`, and SCC/macro/AOP dependency barriers. |
| **Deterministic parent-authoritative commit** | **PASS** | Parent aggregates `unit_cpu`, `unit_io`, `unit_wait`, and `unit_arena`, sorts `artifacts`, `diagnostics`, and `unit_profiles` canonically by `unit_id`/`output_path`/`code`, and emits a deterministic SDN receipt (`schema: "simple-compiler-fiber-launch-v1"`). |
| **Cancellation / error cleanup** | **PASS** | Any stage `Err(reason)` immediately invokes `pipeline_cancel_cleanup_v1(pipeline, reason)` and returns a fail-closed `CompilerFiberLaunchResultV1` (`ok: false`, SDN receipt recorded). |
| **Transient-scope safety** | **PASS** | Launcher enforces `transient_scope_paused = true` and `parse_ctx_isolated = true` on every `CompilerFiberContextV1` dispatch boundary; no process-global `rt_transient_array_scope` mutation occurs inside `compiler_fiber_launcher_v1.spl`. |

---

## 5. Configurable Fibers-Per-Process Policy Check

| Mode | Trigger | Observed Probe / Spec Behavior | Status |
|---|---|---|---|
| **`default`** | Flag & env omitted, or `"default"` | Resolves to **`DEFAULT_COMPILER_FIBERS_PER_PROCESS_V1 = 2`** (`mode = "default"`, `reason_code = "conservative-default-2"`), protecting hosts until per-fiber arena shrinking lands. | **PASS** |
| **`explicit`** | `--fibers-per-process=<N>` or `SIMPLE_COMPILER_FIBERS=<N>` | CLI flag overrides env; positive integers (`N = 6`) honored (`ram_clamped = false`); optional RAM clamp (`6 -> 3` on `4 GiB - 1 GiB` reserve / `1 GiB` per fiber) sets `ram_clamped = true`; invalid inputs (`"0"`, `"-4"`, `"abc"`) fail closed (`ok = false`). | **PASS** |
| **`auto`** | `--fibers-per-process=auto` or `SIMPLE_COMPILER_FIBERS=auto` | Evaluates `compute_optimal_fibers_per_process_v1(...)` over `cores`, `avail_ram_bytes`, `reserve_ram_bytes`, `per_fiber_peak_bytes`, `cpu_us`, `io_us`, and `wait_us`. | **PASS** |

---

## 6. Fibers-Per-Process Sensitivity Matrix (`auto` Mode, Executed via Compiled Probe)

Executed directly through the compiled `probe_carbon_fiber_launcher.exe` binary (`simple-stage2-native.exe native-build`) using the Windows `phase3-a` Hello CPU/IO/wait profile (`cpu_us = 120,000`, `io_us = 35,000`, `wait_us = 461,000`; `reserve = 2 GiB` on `16 GiB` hosts, `8 GiB` on `64/128 GiB` hosts), comparing **Before** (`per_fiber_peak_bytes = 14 GiB`, matching observed `P3a` commit `14.3 GiB` / probe build worker commit `10.23 GiB`) vs. **After** target arena shrinking (`per_fiber_peak_bytes = 256 MiB`):

| Cores (`C`) | Host RAM | Reserve | Before (`14 GiB`/fiber) `N_compile` | Before Reason | After (`256 MiB`/fiber) `N_compile` | After Reason | `N_io_fibers` |
|---:|---:|---:|---:|---|---:|---|---:|
| `4` | `16 GiB` | `2 GiB` | **`1`** (`mem_cap=1`) | `ram-clamped` | **`8`** (`2*C`) | `cpu-2x-capped` | `16` (`4*C`) |
| `4` | `64 GiB` | `8 GiB` | **`4`** (`mem_cap=4`) | `ram-clamped` | **`8`** (`2*C`) | `cpu-2x-capped` | `16` (`4*C`) |
| `4` | `128 GiB` | `8 GiB` | **`8`** (`mem_cap=8`) | `cpu-2x-capped` | **`8`** (`2*C`) | `cpu-2x-capped` | `16` (`4*C`) |
| `8` | `16 GiB` | `2 GiB` | **`1`** (`mem_cap=1`) | `ram-clamped` | **`16`** (`2*C`) | `cpu-2x-capped` | `32` (`4*C`) |
| `8` | `64 GiB` | `8 GiB` | **`4`** (`mem_cap=4`) | `ram-clamped` | **`16`** (`2*C`) | `cpu-2x-capped` | `32` (`4*C`) |
| `8` | `128 GiB` | `8 GiB` | **`8`** (`mem_cap=8`) | `ram-clamped` | **`16`** (`2*C`) | `cpu-2x-capped` | `32` (`4*C`) |
| `20` | `16 GiB` | `2 GiB` | **`1`** (`mem_cap=1`) | `ram-clamped` | **`40`** (`2*C`) | `cpu-2x-capped` | `80` (`4*C`) |
| `20` | `64 GiB` | `8 GiB` | **`4`** (`mem_cap=4`) | `ram-clamped` | **`40`** (`2*C`) | `cpu-2x-capped` | `80` (`4*C`) |
| `20` | `128 GiB` | `8 GiB` | **`8`** (`mem_cap=8`) | `ram-clamped` | **`40`** (`2*C`) | `cpu-2x-capped` | `80` (`4*C`) |

**Sizing Insight:** Until per-fiber arena shrinking cuts per-fiber memory from `~10–14 GiB` down toward `256 MiB`, `128 GiB` 20-core workstations remain strictly RAM-clamped (`8` fibers max, matching the empirical `4–7` safe worker range on `P3a`), which directly justifies keeping `DEFAULT_COMPILER_FIBERS_PER_PROCESS_V1 = 2` for safety.

---

## 7. Live Probe & Host Telemetry Evidence

- **Compiled Probe Build (`simple-stage2-native.exe native-build`):** `90/90` modules compiled and linked (`completed_workers=2 failed_workers=0 failed_modules=0`, `overlap_proven=true`, measured worker peak commit `10,234,080 kB`).
- **Executed Probe Output (`probe_carbon_fiber_launcher.exe`):**
  - `PROBE_DEFAULT mode=default resolved=2 reason=conservative-default-2`
  - `PROBE_EXPLICIT resolved=6 clamped=3 bad_rejected=true`
  - `PROBE_AUTO cpu=9/16 io=16/32 ram=8/40`
  - `PROBE_LAUNCH_OK spawns=0 fibers_launched=4 active_peak=4`
  - Emitted `schema: "simple-compiler-fiber-launch-v1"` SDN receipt with deterministic `u_a`, `u_b`, `u_m`, `u_z` unit profile rows (`cpu_us_total: 48000`, `file_io_us_total: 10000`, `wait_us_total: 3200`, `wall_us_total: 61200`, `arena_peak_bytes: 32768`).

---

## 8. Risk Register

| Risk | Likelihood | Impact | Mitigation |
|---|---|---|---|
| **User enables `auto` or high explicit `N` before per-fiber arena shrinking lands** | Medium | High (commit exhaustion) | Conservative default stays `2`; `auto` and optional RAM clamp bound fibers by `floor((RAM - reserve) / arena_peak_per_fiber)`. |
| **Compiler-internal `ParseContext` / `ParseEnvState` / `rt_transient_array_scope` still global during full compiler passes** | High (until compiler-pack lane lands) | Medium (limits true parallel OS threads in compiler packs) | `CompilerFiberLauncherV1` provides the BuildRunner orchestration, sizer, profiler, and `CompilerFiberContextV1` contract now; follow-up compiler-pack lanes migrate `199` AST pools and `ParseEnvState` without changing the BuildRunner API. |
| **Missing live `Stage 4b` release per-phase `cpu_us`/`file_io_us`/`wait_us` capture** | High (blocked on Stage 2->3 ABI) | Low (documented) | Explicitly flagged as awaiting live capture in research and review; profiler and sizer accept live microsecond tuples once `Stage 4b` is unblocked. |
