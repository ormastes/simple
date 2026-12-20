# Detail Design: Shared `ProcessFiberPoolV1` & Interpreter Fiber Runner (`interp_fiber_runner_v1`)

**Date:** 2026-12-08
**Architecture:** [carbon_fiber_test_runner_interpreter.md](carbon_fiber_test_runner_interpreter.md)

---

## 1. Shared Core: `src/lib/common/task_runner/process_fiber_pool_v1.spl`

### 1.1 Sizing Contract (`default` | `explicit N >= 1` | `auto`)

- **Constants:**
  - `FIBER_SIZING_DEFAULT = "default"`, `FIBER_SIZING_EXPLICIT = "explicit"`, `FIBER_SIZING_AUTO = "auto"`
  - `POOL_ROLE_COMPILER = "compiler"`, `POOL_ROLE_TEST = "test"`
  - `FIBER_TIER_UNIT_PURE = "unit_pure"` -> default `4`
  - `FIBER_TIER_INTEGRATION = "integration"` -> default `2`
  - `FIBER_TIER_ISOLATED_PROCESS = "isolated_process"` -> always `1`
  - `FIBER_TIER_COMPILER_DEFAULT = "compiler_default"` -> default `2`
  - Peak fiber memory defaults: `128 MiB` (`unit_pure`), `256 MiB` (`integration`), `512 MiB` (`isolated_process` / `compiler_default`), reserve `256 MiB`.

- **`process_fiber_resolve_count_v1(input: ProcessFiberSizingInputV1) -> ProcessFiberSizingResultV1`:**
  1. If `input.tier == FIBER_TIER_ISOLATED_PROCESS`: return `fibers_per_process = 1`, `clamped_reason = "isolated_process_tier"`.
  2. If `input.mode == FIBER_SIZING_EXPLICIT`:
     - If `input.explicit_fibers < 1`: clamp to `1`, `clamped_reason = "explicit_min_1"`.
     - Else: use `input.explicit_fibers`, `clamped_reason = "none"`.
  3. If `input.mode == FIBER_SIZING_AUTO`:
     - `c_proc = max(1, input.cores_per_process)`
     - `io_scaled = (c_proc * (100 + max(0, input.io_wait_ratio_pct)) + 99) / 100` (exact integer `ceil(C_proc * (1 + r_io))`)
     - `cpu_bound = 2 * c_proc`
     - `avail = max(0, input.ram_per_process_bytes - max(0, input.reserve_bytes))`
     - `mem_bound = avail / peak` (when `ram_per_process_bytes > 0`, else `cpu_bound`)
     - `fibers = max(1, min(io_scaled, cpu_bound, mem_bound))`
  4. Otherwise (`default`): return tier default (`4`, `2`, `1`, or `2` for `compiler`).

### 1.2 Shared Pool State & Operations

- **Data Structures (Dense Flat Arrays, Zero Module Globals, Zero `rt_*`):**
  - `ProcessFiberWorkItemV1`: `item_id`, `tier`, `est_bytes`, `weight`, `requires_isolation`
  - `ProcessFiberPoolConfigV1`: `role`, `pool_size`, `fibers_per_process`, `sizing`, `memory_budget_bytes`, `max_byte_tokens`, `max_dedicated_procs`, `max_pool_restarts`, `max_item_retries`, `heavy_threshold_bytes`
  - `ProcessFiberSlotAssignmentV1`: `dispatch_kind` (`CARBON_DISPATCH_*`), `slot_index`, `process_generation`, `item_indices`, `fiber_indices`, `reserved_bytes`, `byte_tokens`
  - `ProcessFiberCommitRecordV1`: `item_index`, `item_id`, `commit_seq`, `slot_index`, `fiber_index`, `attempt`, `ok`, `mode`, `payload_digest`, `error_msg`
  - `ProcessFiberPoolV1`: embeds `carbon_pool: CarbonProcessPoolV1` (reusing `fiber_scheduler.spl` directly!), plus `isolated_queue`, `isolated_active`, `slot_generations`, `memory_reserved_bytes`, `memory_peak_bytes`, `byte_tokens_inflight`, `byte_tokens_peak`, `backpressure_pauses`, `item_reserved_bytes`, `item_committed`, `commit_log`, `quarantined_items`, `sequential_retries_total`.

- **Functions:**
  - `process_fiber_pool_config_default_v1(role, tier, pool_size, sizing_input)` -> `ProcessFiberPoolConfigV1`
  - `process_fiber_pool_new_v1(cfg, items)` -> `ProcessFiberPoolV1`
  - `process_fiber_pool_poll_dispatch_v1(pool)` -> `ProcessFiberDispatchResultV1`:
    1. Processes `CARBON_DISPATCH_RESTART_POOL` when a crashed pooled slot heals (`slot_generations[slot] += 1`).
    2. Dispatches `isolated_queue` items (`1 process = 1 fiber`, bounded by `max_dedicated_procs`, memory budget, and byte-token cap).
    3. Polls `carbon_pool_poll_dispatch`: checks memory (`task_memory_fits_v1`) and byte tokens (`byte_tokens_inflight + batch_tokens <= max_byte_tokens`); if both `memory_reserved_bytes == 0` and `byte_tokens_inflight == 0`, progress rule admits at least 1 batch/item.
    4. Assigns `fiber_indices = [0, 1, ..., batch.len() - 1]` so BuildRunner and TestRunner know exact per-process fiber IDs.
  - `process_fiber_pool_commit_item_v1(pool, item_index, slot_index, fiber_index, ok, payload_digest, error_msg)` -> `ProcessFiberPoolV1`:
    - Parent-authoritative idempotent commit: releases `item_reserved_bytes[item_index]` & byte tokens, forwards pooled/dedicated completions to `carbon_pool_item_done`, updates `isolated_active`, appends `ProcessFiberCommitRecordV1`.
  - `process_fiber_pool_process_crashed_v1(pool, slot_index, reason)` -> `ProcessFiberPoolV1`:
    - Releases reserved memory/byte-tokens for still-in-flight items on `slot_index` (already-committed items stay committed!), increments `quarantined_items` and `sequential_retries_total`, and calls `carbon_pool_process_crashed` so un-committed items escalate to `dedicated_queue` for sequential `1 x 1` retry.
  - `process_fiber_pool_dedicated_crashed_v1(pool, item_index, reason)` -> `ProcessFiberPoolV1`:
    - Handles crash of a dedicated/isolated process, releasing reservations and retrying sequentially up to `max_item_retries` before marking exhausted.
  - `process_fiber_pool_ordered_commits_v1(pool)` -> `[ProcessFiberCommitRecordV1]`:
    - Returns commits sorted deterministically by `item_index` regardless of asynchronous fiber completion order.
  - `process_fiber_pool_all_done_v1(pool)` -> `bool`
  - `process_fiber_pool_receipt_sdn_v1(pool)` -> `text` (`schema: simple-process-fiber-pool-v1`)

---

## 2. TestRunner Adapter: `src/app/test_runner_new/interp_fiber_runner_v1.spl`

### 2.1 Tier Classifier
- `interp_test_classify_tier_v1(file_path: text, content: text) -> text`:
  - Returns `FIBER_TIER_ISOLATED_PROCESS` if path matches `/qemu/`, `/emulator/`, `/baremetal/`, `/kernel/`, `/database/`, `/lib/database/`, `/system/`, or source contains `# @serial`, `# @isolated_process`, `tag: "serial"`, `tag: "isolated"`, `env_set(`, `env_remove`, `rt_env_set`, `dir_set_cwd`, `install_signal_handlers`, `aggregate_registry_begin`.
  - Returns `FIBER_TIER_INTEGRATION` if path matches `/integration/`, `/02_integration/`, `/shared/`, or `tag: "integration"`, `# @integration`.
  - Otherwise returns `FIBER_TIER_UNIT_PURE`.

### 2.2 Per-Fiber Interpreter Isolation Structures
- `SpecCollectorV1`: per-fiber suite/context stack, `passed`, `failed`, `skipped`, `pending`, `expectations_evaluated`, `errors`, `case_names`, `case_outcomes`. Zero references to `std.spec` module globals.
- `VirtualIoCaptureV1`: per-fiber `stdout_lines`, `stderr_lines`, `bytes_captured`, `max_bytes`, `truncated`.
- `InterpFiberContextV1`: `fiber_id`, `item_index`, `slot_index`, `process_generation`, `spec_path`, `tier`, `strict_mode`, `execir_enabled`, `fuel_budget`, `max_call_depth`, `timeout_ms`, `collector: SpecCollectorV1`, `io_capture: VirtualIoCaptureV1`.
- `InterpFiberOutcomeV1`: sealed immutable summary (`item_index`, `spec_path`, `tier`, `passed`, `failed`, `skipped`, `pending`, `expectations_evaluated`, `stdout`, `stderr`, `error`, `crashed`, `payload_digest`).

### 2.3 Runner Execution & Crash-Quarantine Retry
- `InterpFiberRunnerConfigV1`: `pool_size`, `sizing_mode`, `explicit_fibers`, `cores_per_process`, `io_wait_ratio_pct`, `ram_per_process_bytes`, `reserve_bytes`, `per_fiber_peak_bytes`, `memory_budget_bytes`, `max_byte_tokens`, `max_dedicated_procs`, `max_pool_restarts`, `max_item_retries`.
- `interp_fiber_runner_plan_v1(specs, cfg)` -> `InterpFiberPlanV1`:
  - Classifies each spec, groups non-isolated specs by resolved tier fiber count (or unified pool when `explicit N` / `auto` resolves identically), pins `isolated_process` specs with `requires_isolation = true`, and builds `ProcessFiberPoolV1` instances.
- `interp_fiber_runner_execute_v1(specs, cfg, exec_fn)`:
  - Drives `process_fiber_pool_poll_dispatch_v1` across pooled multi-fiber batches and isolated slots.
  - On `exec_fn(ctx)` returning `crashed == true` for a pooled fiber, triggers `process_fiber_pool_process_crashed_v1` (preserving prior committed fibers in the same process slot and quarantining remaining in-flight fibers for sequential `1 x 1` retry!).
  - Commits all outcomes through `process_fiber_pool_commit_item_v1`, merges outcomes into deterministic input-manifest order (`results` indexed `0..specs.len()-1`), and emits `schema: simple-interp-fiber-runner-v1` SDN receipt.
