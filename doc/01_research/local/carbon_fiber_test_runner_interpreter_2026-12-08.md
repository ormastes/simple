# Local Research: Carbon Multi-Fiber Interpreter Test Runner & Shared Process-Fiber Pool (2026-12-08)

**Branch Base:** `origin/release/1.0.0` (`4c18dc23bdb8`)
**Scope:** Plane 5 — Shared BuildRunner + TestRunner multi-fiber process pool, interpreter (`95.interp` + `core.interpreter`) and `std.spec` global-state barrier inventory, and tier-aware test-fiber sizing.

---

## 1. Audited Codebase Inventory

### 1.1 Existing Shared TaskRunner & BuildRunner Infrastructure
- `src/lib/common/task_runner/fiber_scheduler.spl`:
  - `FiberSchedV1` (lines 141–249): immutable-step DOD scheduler with 7 dense work classes (`IO_FILE`, `IO_CACHE`, `CPU_PARSE`, `CPU_LOWER`, `HEAVY`, `NET`, `IO_WRITE`), byte-bounded queue backpressure (`max_queued_bytes`, `queued_bytes`, `backpressure_pauses`), and a deadlock-free progress rule.
  - `CarbonProcessPoolV1` (lines 902–1369): LPT-ordered multi-process pool (`pool_size` x `fibers_per_process`) with `carbon_pool_poll_dispatch`, `carbon_pool_item_done`, `carbon_pool_process_crashed`, `carbon_pool_dedicated_crashed`, and `carbon_pool_receipt_sdn`.
- `src/lib/common/task_runner/memory_admission.spl`:
  - `task_memory_charge_v1`, `task_memory_add_v1`, `task_memory_fits_v1` (lines 5–19): pure overflow-checked reservation accounting.
- `src/lib/common/task_runner/compiler_service.spl` & `src/app/buildrunner/compiler_service_adapter.spl`:
  - `CompilerConcurrencyPolicyV1` (`file_workers`, `compiler_threads`, `io_concurrency`, `coalesce_bytes_threshold`, `coalesce_max_tasks`) and `compiler_service_buildrunner_execute_v1` driving `CarbonProcessPoolV1` + `ByteTokenPipelineV1`.
- `src/app/buildrunner/host_slots_v1.spl`:
  - `build_runner_dynamic_host_slots_v1` (lines 13–50): live CPU/cgroup/RAM slot cap.
- **Gap:** `CarbonProcessPoolV1` lacks unified sizing (`default` | `explicit N >= 1` | `auto`), tier-aware `isolated_process` pinning, integrated byte-token/memory admission (`memory_admission.spl`), and deterministic parent-authoritative commit logs usable identically by `buildrunner` and `test_runner_new`.

### 1.2 Current Test Runner Architecture (`src/app/test_runner_new/` & `src/lib/nogc_sync_mut/test_runner/`)
- `src/app/test_runner_new/execution_strategy.spl`:
  - `categorize_test_file` (lines 93–118) classifies paths into `qemu`, `baremetal`, `database`, `integration`, `unit`, `system`, `shared`, `other`.
  - `strategy_auto_select` (lines 124–212) picks process/safe/native modes (`memory_mb: 256` for unit, `512` for integration/system/database/qemu), with 1 spec per process.
- `src/app/test_runner_new/inprocess_probe.spl`:
  - Runs a single spec via `core_interpret(source, path)` (line 33), setting `SIMPLE_NO_JIT=1` and `SIMPLE_TEST_RESULT_FILE` keyed by `getpid()` (`simple_inprocess_result_{getpid()}.txt`, line 29). Running two specs concurrently in one PID collides on `SIMPLE_TEST_RESULT_FILE` and evaluator globals.
- `src/app/test_runner_new/runner_lifecycle.spl` & `src/app/test_runner_new/process_tracker.spl`:
  - Module-level arrays (`_tracked_pids`, `_protected_pids`, `_tracked_containers`) and heartbeat state (`_heartbeat_interval_ms`, `_last_heartbeat_time`). Safe only in the parent coordinator process.
- `src/app/test_runner_new/test_daemon_lane_main.spl`:
  - Dispatches one spec path per `--path=...` invocation (`test_submit_and_wait` / `test_submit_native_and_wait`).
- `src/app/test_runner_new/test_runner_worker_admission.spl`:
  - `test_runner_auto_worker_budget_v1` (lines 35–67) sizes **process worker count** (`worker_kib = 524288` default), not **fibers per worker process**.
- `src/lib/nogc_sync_mut/test_runner/test_runner_async.spl`:
  - `test_runner_carbon_pool_begin_v1` (lines 68–86) initializes `CarbonProcessPoolV1` with `SIMPLE_TEST_POOL_FIBERS` (default `4`), LPT file-size weights, and `_test_exit_is_crash_v1` failover, but still dispatches 1 OS child per item without tier-specific fiber counts (`4`/`2`/`1`) or in-process fiber context isolation.

---

## 2. Exact Inventory of Process-Global Interpreter & `std.spec` Mutable State Barriers

Running multiple interpreter test fibers concurrently inside one worker process is blocked today by the following **process-global mutable surfaces**:

### 2.1 `src/compiler/95.interp/` & Supporting Runtime Barriers
| Module | Exact Symbols / Lines | Barrier Type | Impact on Concurrent Fibers |
|---|---|---|---|
| `95.interp/execution/tiered_jit_manager.spl` | `_tj_active_nonempty`, `_tj_any_exec_unit_registered`, `_tj_any_backedge`, `_tj_mru_name`, `_tj_mru_slot`, `_tj_mru_calls`, `_tj_mru_count`, `_tj_mru_tier`, `_tj_mru_is_fast`, `_tj_mru_failed`, `_tj_mru_shared_bc_done`, `_tj_mru_no_cooldown` (L82–94); `rt_jit_*` (L20–32) | Module-global MRU cache + runtime FFI | `_tj_active_nonempty == 1` fast path corrupts if two fibers mutate MRU without per-fiber isolation or clearing MRU; `rt_jit_cleanup` can race on shared handles. |
| `95.interp/execution/mod.spl` | `set_jit_backend` / `get_jit_backend` -> `rt_set_jit_backend` / `rt_get_jit_backend` (L171–177) | Process-global JIT backend flag | One fiber switching backend (`auto`/`cranelift`/`llvm`) mutates sibling fibers. |
| `95.interp/mir_interpreter.spl` | `MirInterpreter` class fields (`locals`, `globals`, `blocks`, `dense_*`, `function_table`, `call_stack`, `heap_cells`, `runtime_arrays`, `array_slots`, `string_table`, `last_error`, `execir_*`, `simd_state`, L94–168) | Instance-scoped (GOOD), but calls process-global `fault_detection` & `log_get_level` (L17, 25–31, 176) | `MirInterpreter` instance state is already fiber-local if never shared across fibers, **provided** `fault_detection` and `env_get_opt` are moved into `InterpFiberContextV1`. |
| `95.interp/execir.spl` | Imports `loop_safety_fast_ok`, `get_max_recursion_depth`, `is_stack_overflow_detection_enabled` (L31–35) | Process-global fault counters | Recursive depth & timeout exceed flags bleed across fibers. |
| `95.interp/mir_interp_runtime.spl` | `rt_actor_spawn`, `rt_actor_try_send`, `rt_actor_recv`, `rt_thread_yield` (L12–18); `eprint`/`print` (L81–82) | Process-global actor mailbox & stdio | Interleaved stderr/stdout and cross-fiber actor messages. |
| `95.interp/interpreter/llvm/tools.spl` | `_TOOL_RUNS_MEMO_OK_V1` (L63), `_find_tool_cache_lock_handle`, `_find_tool_cache_keys`, `_find_tool_cache_paths`, `_find_tool_cache_misses`, `_find_tool_cache_transient_misses`, `_find_tool_cache_diagnostics`, `_last_tool_probe_diagnostic` (L264–270) | Process-global tool-probe cache + lock | `_last_tool_probe_diagnostic` races across fibers; cache arrays require lock discipline. |
| `lib/nogc_sync_mut/fault_detection.spl` | `timeout_exceeded`, `timeout_limit`, `timeout_start_nanos`, `timeout_poll_count` (L32–35); `recursion_depth`, `max_recursion_depth`, `stack_overflow_detection_enabled`, `fault_execution_limit` (L109–112) | Process-global scalar counters | One fiber resetting or tripping `recursion_depth` or `timeout_exceeded` breaks or falsely faults sibling fibers. |

### 2.2 `10.frontend/core/interpreter/` (Used by `inprocess_probe.spl`)
| Module | Exact Symbols / Lines | Barrier Type | Impact on Concurrent Fibers |
|---|---|---|---|
| `core/interpreter/eval_state.spl` | `eval_toplevel_owner`, `eval_entry_file`, `eval_returning`, `eval_return_value`, `eval_breaking`, `eval_continuing`, `eval_had_error`, `eval_error_msg`, `eval_break_label`, `eval_continue_label`, `eval_label_stack`, `eval_defer_*`, `eval_errdefer_*`, `eval_yield_stack`, `eval_current_decl_id`, `eval_implicit_new_stack`, `eval_warnings`, `match_stmt_memo_found`, `eval_fuel_*`, `eval_depth_overflow`, `eval_runtime_trap`, `eval_call_depth`, `eval_trace_enabled` (L19–81) | 21+ `pub var` process-global evaluator registers | Immediate data race / control-flow corruption if two fibers execute `core_interpret` concurrently in one process. |
| `core/interpreter/env.spl` | `scope_hm_keys`, `scope_hm_vals`, `scope_hm_buckets`, `scope_hm_nexts`, `scope_dirty_buckets`, `env_depth` (L16–21); `gl_keys`, `gl_vals`, `gl_buckets`, `gl_nexts` (L24–27) | Process-global scope stack & global symbol table | Variable scopes and global definitions overwrite across fibers. |

### 2.3 `src/lib/nogc_sync_mut/spec.spl` (`std.spec`)
| Surface | Exact Symbols / Lines | Barrier Type | Impact on Concurrent Fibers |
|---|---|---|---|
| Runtime BDD counters | `rt_bdd_executed_total`, `rt_bdd_failed_total`, `rt_bdd_record_result` (L43–45); `_bdd_counter_mode`, `_bdd_hir_exec_cell`, `_bdd_hir_fail_cell` (L47–49) | Process-global atomic/FFI tally | Aggregates pass/fail across all fibers into one global counter instead of per-spec tally. |
| Suite & example state | `current_suite`, `current_context`, `suite_stack`, `test_passed`, `test_failed`, `test_pending`, `test_skipped`, `_expectations_evaluated`, `test_errors`, `indent_level`, `before_hooks`, `after_hooks`, `after_all_hooks`, `current_test_errors` (L219–242) | 14 module-global mutable variables | Concurrent `describe`/`it`/`before_each`/`expect` corrupts suite nesting, hook lists, and pass/fail counts. |
| Aggregate & case depth | `_aggregate_*` (18 arrays, L246–270), `_case_depth`, `_skipped_in_case` (L265–267) | Module-global arrays | Aggregate ledger and `_case_depth` collide across concurrent specs. |
| Dir prevention & matcher slots | `_dir_prevention_*` (L1441–1444), `_expect_helper_slots`, `_expect_provisional_len` (L1486, 1495) | Module-global matcher slot & policy arrays | An `expect(x)` in fiber A can have its matcher slot overwritten by fiber B before `.to_equal(...)` runs. |
| Panic & evidence IO | `_native_fallback_*` (L1960–1961), `_spec_panic_*` (L2023–2029), `SIMPLE_TEST_RESULT_FILE` via `_write_test_result_evidence` (L508–526), `print` stdout | Shared env var + shared evidence path + raw stdout | Fibers overwrite each other's `simple_inprocess_result_{pid}.txt` and interleave stdout lines. |

**Conclusion:** Multi-fiber interpreter execution in 1 worker process is safe ONLY when:
1. Each fiber owns an isolated `InterpFiberContextV1` (containing its own `MirInterpreter` or isolated eval/env table, fault counters, `SpecCollectorV1`, and `VirtualIoCaptureV1`) and never mutates process-global `std.spec` or `env` state.
2. Any spec that mutates process-wide state (`env_set`, `cwd`, filesystem fixtures, signal handlers, `rt_jit_backend`, `/qemu/`, `/database/`, `/system/`, `# @serial`) is classified as `isolated_process` and pinned to `1` fiber/process.

---

## 3. Proper Test-Fiber Counts Per Process Across Spec Tiers

### 3.1 Configurable Modes (`default` | `explicit N >= 1` | `auto`)

| Spec Tier | Default Fibers/Process | Peak Mem / Fiber (Est.) | Rationale |
|---|---:|---:|---|
| `unit_pure` | **`4`** | `128 MiB` | Pure-Simple unit specs have low heap footprint, zero external IO blocking, and high startup/stdlib-load amortization (`4x` fewer process spawns without exceeding `1 GiB` per worker process). |
| `integration` | **`2`** | `256 MiB` | Matches the compiler fiber default (`2`); leaves headroom for compiler/loader/IPC memory and moderate IO waits. |
| `isolated_process` | **`1`** | `512 MiB` | Specs mutating env/cwd/FS/signals/process-global state, QEMU/baremetal/DB/system specs, or `# @serial` specs cannot share a process safely (`1 process = 1 fiber`). |
| `compiler_default` (shared BuildRunner) | **`2`** | `512 MiB` | Preserves BuildRunner compiler fiber default (`2`) through the exact same shared `ProcessFiberPoolV1` sizing & dispatch engine. |

### 3.2 `auto` Sizing Formula
For non-isolated tiers (`unit_pure`, `integration`, `compiler_default`):
$$\text{fibers}_{\text{auto}} = \max\!\Bigl(1,\;\min\!\Bigl(\lceil C_{\text{proc}} \cdot (1 + r_{\text{io}})\rceil,\; 2 \cdot C_{\text{proc}},\; \left\lfloor \frac{\text{RAM}_{\text{proc}} - \text{reserve}}{\text{per\_test\_fiber\_peak}} \right\rfloor\Bigr)\Bigr)$$
- $C_{\text{proc}}$: cores budgeted per worker process (integer $\ge 1$).
- $r_{\text{io}} \in [0, 4]$: expected IO/wait fraction (`io_wait_ratio_pct / 100`).
- $2 \cdot C_{\text{proc}}$: anti-thrashing upper cap so interpreter/JIT fibers do not oversubscribe CPU caches.
- $\lfloor (\text{RAM}_{\text{proc}} - \text{reserve}) / \text{per\_test\_fiber\_peak} \rfloor$: hard memory safety cap (`reserve = 256 MiB` default).
- For `isolated_process`: **always clamped to `1`**, regardless of `default`, `explicit N`, or `auto`.

### 3.3 Crash Blast-Radius & Quarantine Trade-Off (`K processes x M fibers` vs `1 x N`)
Let $N_{\text{total}}$ specs run across $K$ worker processes with $M$ fibers per process (where total concurrency $= K \cdot M$), and per-spec crash probability $p$:
- **1 x N (all fibers in 1 process):** Maximal startup amortization, but **blast radius $= N$**. A single native crash / `SIGSEGV` / abort / OOM kills all $N - 1$ sibling fibers in flight and forces $O(N)$ re-execution.
- **K x M (pooled multi-process x multi-fiber, e.g. $K=4, M=4$ for `unit_pure` or $K=4, M=2$ for `integration`):**
  - Startup overhead is cut by $M\times$ ($4\times$ or $2\times$ fewer process launches than $M=1$).
  - **Blast radius is bounded to $\le M$** in-flight items on the crashed slot `s`.
  - **Already-committed fibers** in slot `s` before the crash remain durably committed in the parent (`commit_log`), never re-run.
  - **Quarantine & sequential retry:** Only the un-committed in-flight items in slot `s` are quarantined into `dedicated_queue` and retried sequentially (`1 process = 1 fiber = 1 item`) with bounded `max_item_retries`, while slot `s` restarts (`max_pool_restarts`) to keep healthy throughput across the remaining $K-1$ processes.
  - Expected wasted work per crash drops from $\approx N/2$ (under `1 x N`) to $\le M$ ($4$ for `unit_pure`, $2$ for `integration`).
