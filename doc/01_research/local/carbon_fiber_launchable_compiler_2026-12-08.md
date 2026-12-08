# Local Research: Carbon Fiber-Launchable Compiler + CPU/IO/Wait Profiler & Fibers-Per-Process Sizer

**Date:** 2026-12-08  
**Branch:** `work/carbon-fiber-compiler-20261208` (off `origin/release/1.0.0` @ `8ff97f856139`)  
**Scope:** Process-global concurrency blockers inside the Simple compiler, CPU vs. File-I/O vs. Wait profile baseline, Fibers-Per-Process sizing model (`default=2` / `explicit N` / `auto`), and BuildRunner integration seams.

---

## 1. Exact Inventory of Process-Global Blockers

Auditing `src/compiler/` and `src/lib/` inside `C:\dev\wt-bp\carbon-fiber-compiler` identifies six concrete process-global mechanisms preventing concurrent or overlapping compiler fibers inside a single process:

| # | Blocker / Seam | Exact Location | Observed Mechanism & Concurrency Impact |
|---|---|---|---|
| 1 | **199 module-level AST/type pool arrays** | `src/compiler/10.frontend/core/{_Ast/decl_nodes.spl, _AstExpr/nodes.spl, ast_stmt.spl, types.spl}` | `rg -n "^(pub )?var "` counts **199** module-level mutable pool globals across these 4 files (66 in `FlatPoolState` in `core/types.spl`). `scripts/check/check-flat-ast-codec-complete.shs` checks `203` pools across `10.frontend/core/` and flags `6` un-roundtripped pools (`expr_extra`, `expr_i_val`, `expr_s_val`, `par_error_records`, `par_nil`, `par_state`). Every cross-reference is an integer index into active module globals. |
| 2 | **`ParseContext` non-TLS cooperative swap globals** | `src/compiler/10.frontend/parse_context.spl` (`L1-108`), `core/parser.spl` | `ParseContext` aggregates 22 owner states (`pools`, `lexer`, `parser`, `lexer_slots`, `stmts`, `pending_attrs`, `exprs`, `decls`, `capture`, `env`, `impl_target`, `expr_nest`, `preprocessor`, `representation`, `extend_decls`, `file_generic_constraints`, `fn_struct_generic_constraints`, `core_token_slots`, `placeholder_lambda`, `pending_defers`, `collection_feedback`, `capture_write_check`). `parse_context_take()` / `parse_context_install()` move globals cooperatively (safe only for single-carrier fiber yield at boundaries, **not** thread-safe). |
| 3 | **`SIMPLE_PARSER_*` / `SIMPLE_BOOTSTRAP_*` env channels & env memo caches** | `src/compiler/10.frontend/parse_env_state.spl` (`L15-48`), `core/parser.spl` (`L246, 269-271, 346-374, 506-510`) | 30 process-environment keys (`SIMPLE_PARSER_HAD_ERROR`, `SIMPLE_PARSER_FIRST_ERROR`, `SIMPLE_BOOTSTRAP_PAR_*`, `SIMPLE_BOOTSTRAP_LEX_*`, `SIMPLE_BOOTSTRAP_CORE_TOKEN_*`, `SIMPLE_BOOTSTRAP_{EXPR,STMT,DECL,MODULE_DECL}_COUNT`) mirror scalar parser/lexer state through OS process env (`env_get`/`env_set`). Additionally, `par_env_save_cached` (`SIMPLE_BOOTSTRAP_PAR_ENV_SAVE`) and `par_prof_enabled_cached` (`SIMPLE_PARSE_PROFILE`) memoize env lookups globally outside `ParseContext`. |
| 4 | **Process/thread-global `rt_transient_array_scope` & HIR cache globals** | `src/lib/nogc_sync_mut/sffi/{transient.spl, runtime.spl}`, `src/compiler/80.driver/driver_hir_cache.spl` (`L113-219, 1304-1898`) | `rt_transient_array_scope_{begin,pause,end,state_v1,identity_v1}` and `rt_session_heap_{begin,end}` manage one active transient/session heap scope (`state`: `0=inactive`, `1=running`, `2=paused`). Yielding a fiber mid-scope mixes allocations into the next fiber, and `_hir_cache_scratch_sha256_warm` (`_SHA256_K_CACHE` in `std.common.crypto.sha256`) corrupts freed memory if warmed inside a transient scope. `driver_hir_cache.spl` also holds ~38 module-level `var`s (`_hir_cache_hits`, `_hir_cache_misses`, `_hir_cache_stores`, `_hir_cache_disk_total`, `_hir_cache_cap_refused`, `hir_closure_all_neutral`, `hir_source_text_hash_cache`, `_hir_shard_memo`, `_g_hir_visit_*`). |
| 5 | **Private `_aop_match_driver_state_v1` global** | `src/compiler/80.driver/cache/aop_match_cache_driver_v1.spl` (`L336-341`) | `var _aop_match_driver_state_v1 = AopMatchDriverStateV1.create()` holds `PointcutMatchCacheV1`, `CacheSingleFlightV1`, `selector_plans`, and `PluginInstancePoolV1` assuming single-threaded driver event loop ownership (`aop_weave_forward_advice_cached_v1`). |
| 6 | **Child-process-forced per-file worker loop** | `src/compiler/80.driver/driver_build/native_file_worker_v1.spl` (`L64, 620-715, 987-1007`) | `NATIVE_PER_FILE_PIPELINE_DEFAULT_V1 = "1"` routes each unit through `SIMPLE_FILE_WORKER_UNIT=1` (`--file-worker=i/n`) spawning child OS processes. Every unit child re-runs `load_sources`, SCV decode, and whole-inventory surface loading (`~450-550 s` fixed per child on 4,207-module CLI unit; `adaptive_batch <= 64`; `SIMPLE_BUILD_POOL_FIBERS` defaults to `4` in `native_build_carbon_pool_config_v1`). |

---

## 2. Existing Telemetry, Routing & Scheduling Seams

- **`phase_span_profiler_v1.spl` (`src/compiler/80.driver/driver_build/phase_span_profiler_v1.spl`):** Records monotonic `begin_us`/`end_us` spans correlated by `trace_id` across 10 compiler stages (`startup`, `resolution`, `parse`, `type_borrow_effect`, `macro_aop_tldr`, `hir`, `mir`, `codegen`, `object_write`, `link`) with merged-interval wall coverage (`<= 500 bps` / 5% unattributed budget). **Gap:** Tracks wall duration only (`duration_us`); does not decompose `cpu_us` vs `file_io_us` vs `wait_us` or track `arena_peak_bytes`.
- **`direct_fast_path_v1.spl` (`src/compiler/80.driver/driver_build/direct_fast_path_v1.spl`):** Routes exact cache hits (`0` workers) and small closures (`<= 4` modules, `<= 256 KiB`) in-process while preserving canonical compiler flags (`direct_fast_path_canonical_flags_v1`).
- **`fiber_scheduler.spl` (`src/lib/common/task_runner/fiber_scheduler.spl`):** Provides pure SoA `FiberSchedV1` (7 Carbon lanes: `IO_FILE`, `IO_CACHE`, `CPU_PARSE`, `CPU_LOWER`, `HEAVY`, `NET`, `IO_WRITE`), `ByteTokenPipelineV1` (bounded byte-token backpressure, SCC/macro/AOP barriers, cancellation cleanup), and `CarbonProcessPoolV1` (multi-process pool + crash failover).
- **`compiler_service_adapter.spl` (`src/app/buildrunner/compiler_service_adapter.spl`):** Bridges `CompilerServiceRequestV1` to direct execution, `CarbonProcessPoolV1`, append-only WAL journaling, and `ByteTokenPipelineV1`.
- **`config/build/carbon_lib_packs.sdn`:** Defines the 16-pack Carbon library DAG (`10` stdlib packs + `6` compiler packs: `compiler_front`, `compiler_hir`, `compiler_mir`, `compiler_codegen`, `compiler_interp`, `compiler_driver`). `src/app/buildrunner/` sits in the application runner layer above the 16 library packs, so adding `compiler_fiber_launcher_v1.spl` there requires `0` pack edits and `0` slim-core closure impact.

---

## 3. Honest Observed CPU vs. File-I/O vs. Wait Profile Data

| Workload / Environment | Observed Breakdown | Memory / Concurrency Limit | Source / Provenance |
|---|---|---|---|
| **Windows `phase3-a` Hello trace** | `load_sources` / closure: **`35 ms`**, init / setup wait: **`461 ms`**, `parse + surface + hir`: **`120 ms`** | Single-unit Hello trace; `phase3-a\simple.exe` (`107,082,752 B`) later hits `rt_core_as_array_checked` ABI mismatch on live `native-build` / `run` (`build_performance_go_bun_results_2026-12-07.md`). | Recorded Windows `phase3-a` Hello trace + `doc/09_report/perf/build_performance_go_bun_results_2026-12-07.md` |
| **1,685-module `P3a` bootstrap (20C/40T Xeon, 128 GiB)** | Parse shards: **`< 6 min`**; HIR/MIR/LLVM: **`~2h49m` CPU-bound once cached** (`2h47m56s` completed across 6 workers in `build_performance_go_bun_results_2026-12-07.md`) | Worker peak WS **`8–13.2 GiB`** / commit **`14.3 GiB`** capping safe concurrency at **`4–7` workers** (`--threads=80` / 14 workers hit `17.84 GB` commit and `0xC0000005`; `--threads=6` peaked at `11,781,114 KiB` and completed `1,685/1,685`). | `P3a` Xeon 128 GiB telemetry + `doc/09_report/perf/build_performance_go_bun_results_2026-12-07.md` |
| **WSL x86-64 tracked Hello (historical)** | Outside worker (`SCV`/admission/spawn): **`11.697 s`** (`81.1%` of `14.430 s`); inside worker: **`2.733 s`** (`~2.451 s` compile + `0.282 s` link) | `2` workers; exact-repeat restore `2.3 ms` after `2.25 s` admission + `0.89 s` receipt prep. | `doc/09_report/perf/3_scv_issues.md` |
| **`Stage 4b` release per-phase telemetry** | Per-phase `cpu_us` vs `file_io_us` vs `wait_us` across all 10 stages **awaits live capture** | Blocked on resolving the Stage 2 -> Stage 3 `rt_core_as_array_checked` immortal-registry/transient-scope ABI mismatch (`P3a -> P3b -> P4b`). | `doc/08_tracking/check/cold_application_warm_library_acceptance_20261203.md` |

**Key Profile Conclusion:** Small-closure builds are **setup/wait- and spawn-dominated** (`461 ms` init/setup wait vs `120 ms` parse+surface+hir; `0` child process spawns in 1-process fiber mode eliminates per-unit process startup and duplicate `load_sources` / surface decodes). Large 1,685-module cold/cached builds are **CPU-bound once cached** (`~2h49m`) and **memory-constrained** by per-worker arena/surface residency (`8–13.2 GiB` WS / `14.3 GiB` commit), which caps safe concurrency far below `2 * C` unless per-fiber arenas shrink.

---

## 4. Mathematical Fibers-Per-Process Sizing Model & Modes

### 4.1 Sizing Equations

Let `C >= 1` be available CPU cores (`cores`), `RAM_avail = RAM_process - RAM_reserve` be available memory after reserving host/runtime headroom (`avail_ram_bytes - reserve_ram_bytes`, or passed directly as `avail_ram_bytes`), `A = per_fiber_peak_bytes` be peak arena/resident memory per compiler fiber, and `(cpu_us, file_io_us, wait_us)` be observed or estimated phase microseconds:

1. **I/O+Wait-to-CPU Ratio (`r_io`):**
   $$r_{io} = \frac{\text{file\_io\_us} + \text{wait\_us}}{\max(\text{cpu\_us}, 1)}$$
   - Integer fixed-point computation (`scaled = r_io * 1000` in milli-units) ensures deterministic zero-float execution across interpreter and native targets:
     `cpu_plus_io_target = ceil(C * (1 + r_io)) = ((C * (cpu_us + file_io_us + wait_us)) + cpu_us - 1) / cpu_us` (when `cpu_us > 0`; if `cpu_us <= 0` and `file_io_us + wait_us > 0`, treat as maximally I/O-bound and hit the `2 * C` CPU-oversubscription cap).
2. **CPU Oversubscription Ceiling:** `2 * C`.
3. **Memory Ceiling:**
   $$N_{\text{mem}} = \left\lfloor \frac{\max(\text{RAM}_{\text{avail}}, 0)}{\max(A, 1)} \right\rfloor$$
   If `avail_ram_bytes > 0` and `per_fiber_peak_bytes > 0` and `N_mem == 0`, fail-safe floor clamps to `1` fiber with `ram_clamped = true` (progress rule: a process must be able to execute at least `1` fiber or report memory exhaustion).
4. **Compile Fibers Per Process (`N_compile_fibers`):**
   $$N_{\text{compile\_fibers}} = \min\!\left(\lceil C \cdot (1 + r_{io}) \rceil,\; 2 \cdot C,\; \left\lfloor \frac{\text{RAM}_{\text{process}} - \text{RAM}_{\text{reserve}}}{\text{arena\_peak\_per\_fiber}} \right\rfloor\right)$$
5. **I/O Fibers Per Process (`N_io_fibers`):**
   - Scaled from `2 * C` up to `4 * C` based on `r_io`: `2 * C` when CPU-bound (`r_io < 0.25`), `3 * C` when balanced (`0.25 <= r_io < 1.0`), `4 * C` when I/O/wait-bound (`r_io >= 1.0`), matching `FiberLaneCapsV1` high-concurrency `io_file` / `io_cache` / `io_write` prefetch/writeback lanes.

### 4.2 Configurable Fibers-Per-Process Modes (`default = 2`, `explicit N`, `auto`)

Until per-fiber arena shrinking lands across HIR/MIR/surface decoding, `default` MUST stay conservative (`2`) so multi-fiber execution never replicates the `14`-worker OOM observed at `17.84 GB` commit:

| Mode | Trigger (`--fibers-per-process` / `SIMPLE_COMPILER_FIBERS`) | Resolution Rule |
|---|---|---|
| **`default`** | Flag omitted / `"default"` and env unset | **`DEFAULT_COMPILER_FIBERS_PER_PROCESS_V1 = 2`** (`mode = "default"`, `resolved_fibers = 2`). Conservative safe default until per-fiber arena shrinking lands. |
| **`explicit`** | `--fibers-per-process=<N>` or `SIMPLE_COMPILER_FIBERS=<N>` | Uses explicit integer **`N >= 1`** (`mode = "explicit"`). Fails closed with explicit error on `N <= 0` or non-numeric input. Optional RAM clamp applies when `clamp_explicit_to_ram = true` and `avail_ram_bytes > 0`, setting `ram_clamped = true` and reporting both `requested_fibers` and `resolved_fibers`. |
| **`auto`** | `--fibers-per-process=auto` or `SIMPLE_COMPILER_FIBERS=auto` | Calls `compute_optimal_fibers_per_process_v1(...)` using `cores`, `avail_ram_bytes`, `per_fiber_peak_bytes`, and `cpu_us` / `io_us` / `wait_us` telemetry (`mode = "auto"`). |

### 4.3 Topology Recommendation: 1-Process Multi-Fiber vs. `K x M` Pool

- **1-Process Multi-Fiber (`1 x N_compile_fibers`):** Default for normal builds and small/medium closures (`unit_subprocess_spawns == 0`). Eliminates child startup overhead, shares immutable SCV/surface tables once in memory, and overlaps async I/O (`N_io_fibers`) with compile fibers via `ByteTokenPipelineV1`.
- **`K x M` Hybrid Pool (`K` processes × `M` fibers/process):** Used via `CarbonProcessPoolV1` when total concurrency exceeds single-process safe fault/arena isolation (e.g., `K = 2..4` processes × `M = 2` default fibers on 20C/128 GiB today -> `4..8` total concurrent units within the `4–7` worker RAM envelope), or when a pooled slot crashes and escalates to a dedicated `1 x 1` process.