# Carbon Multi-Fiber Interpreter Test Runner & Shared Process-Fiber Pool Scenarios

Status: authored manual; verified via native probe and SPipe gates.
Executable: `test/03_system/app/test_runner/carbon_fiber_test_runner_interpreter_spec.spl`

## Coverage Matrix (`REQ-FTR-001` – `REQ-FTR-007`)

1. **REQ-FTR-001 — Default & Explicit Tier Sizing:**
   - `unit_pure` defaults to `4` fibers/process, `integration` to `2` fibers/process, `isolated_process` to `1` fiber/process, and `compiler_default` to `2` fibers/process via `std.common.task_runner.process_fiber_pool_v1`.
   - `explicit N >= 1` is honored on pooled tiers and safety-clamped to `1` on `isolated_process`.
2. **REQ-FTR-002 — Dynamic `auto` Sizing Formula:**
   - Resolves `min(ceil(C_proc * (1 + r_io)), 2 * C_proc, floor((RAM_proc - reserve) / per_test_fiber_peak))` and records exact clamp provenance (`io_scaled`, `cpu_2x_cap`, `mem_bound`).
3. **REQ-FTR-003 & REQ-FTR-007 — Shared Multi-Fiber Slot Packing & Deterministic Commit:**
   - Both `compiler` and `test` roles pack batches onto pooled slots (`0..fibers_per_process-1`), isolate `requires_isolation` items to dedicated slots, accept out-of-order completions, and publish commits deterministically in manifest `item_index` order with a `simple-process-fiber-pool-v1` SDN receipt.
4. **REQ-FTR-004 — Bounded Memory & Byte-Token Backpressure:**
   - Pauses excess admission (`backpressure_pauses > 0`) when `memory_budget_bytes` or `max_byte_tokens` is full while work is active, then resumes cleanly once inflight reservations release (deadlock-free progress rule).
5. **REQ-FTR-005 & REQ-FTR-006 — Per-Fiber Interpreter Isolation & Crash-Quarantine Retry:**
   - Classifies specs by path and global-mutation markers (`env_set`, `aggregate_registry_begin`, `# @serial`, `/system/`).
   - Executes pooled fibers with isolated `InterpFiberContextV1`, `SpecCollectorV1`, and `VirtualIoCaptureV1`, and quarantines crashed pooled batches into `dedicated_quarantine` `1 x 1` sequential retries while preserving prior committed sibling fibers.
