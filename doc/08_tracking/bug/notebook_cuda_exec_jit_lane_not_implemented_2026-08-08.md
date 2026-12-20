# CudaExec cannot back `jit(remote(cuda(...)))` cells yet — no per-cell PTX compile path
**Status:** OPEN (P3) — honest feature gap; blocked on CUDA hardware + a generalized per-cell PTX pipeline

Reviewed in the 2026-09-16 bug-ledger normalization pass; no resolution
evidence found in the body. This is bookkeeping, not verification.

**Triage 2026-11-25:** classification confirmed — this is a feature gap, not
a silent-wrong-result defect (the jit lane returns explicit `blocked:` /
`cell_result_error(...)` diagnostics naming this doc; see the 2026-08-17
verification below). Closing it needs (a) a generalized Simple-source →
validated-PTX compile path (a large compiler-pipeline program, not a bounded
fix) and (b) CUDA hardware to exercise it — neither is available to the
pure-Simple P3 lanes on this host. Left OPEN, no code change.

Date: 2026-08-08
Found by: Task K5 (`CudaExec` notebook lane)

## Summary

`doc/05_design/app/tools/notebook_lanes_architecture.md` §4.4 says
`jit(remote(cuda(...)))` cells are "allowed; each cell body must be a
complete kernel program" — implying each cell's Simple `@gpu("cuda")` source
is lowered (frontend → HIR → MIR → `CudaBackend`) and launched fresh per
cell, with state sharing only through explicit arena reads/writes.

The only landed JIT-lane executor, `src/lib/gc_async_mut/gpu_lane/cuda_jit_lane_executor.spl`
(Task B2), does implement that real compile pipeline (`lower_vector_add_ptx`
→ `validate_ptx_artifact` → `CudaLaneSession.load_entry` → `launch_once`),
but it is hardcoded to ONE fixed kernel (`vector_add_kernel_source()`), not
the caller's cell text — `run_program(blob)` only varies the numeric vector
length, never the compiled program. There is no landed path that takes an
arbitrary notebook cell's Simple source and produces a validated PTX
artifact + launch for it.

## Impact

`src/app/gpu_lane/notebook/cuda_exec.spl`'s `CudaExec` only implements
the `interpreter(remote(cuda(...)))` SVM-G lane (Tasks B3/B4, which K5
explicitly depends on). For a `jit(remote(cuda(...)))` mode spec,
`CudaExec.probe()` and `CudaExec.execute_cell()` both return an honest
`blocked:`/error diagnostic pointing at this file rather than silently
running the fixed vector_add kernel regardless of cell content (which would
be worse — a cell's code would appear to "run" while being ignored).

## Suggested fix

Generalize `cuda_jit_lane_executor.spl`'s pipeline (or add a sibling) that
takes arbitrary `@gpu("cuda")` cell source instead of the fixed
`vector_add_kernel_source()`, then wire `CudaExec` to it for the `jit` base
runtime.

## Files

- `src/lib/gc_async_mut/gpu_lane/cuda_jit_lane_executor.spl` (fixed-kernel JIT executor)
- `src/app/gpu_lane/notebook/cuda_exec.spl` (`probe`/`execute_cell` jit-base-runtime branch; moved from `src/lib/nogc_sync_mut/notebook/cuda_exec.spl`)

## Verification 2026-08-17 (content classification) — LIVE, but fails LOUDLY

Confirmed live in `src/lib/nogc_sync_mut/notebook/cuda_exec.spl`. The jit lane is
not silently wrong — it is explicitly gated and names this doc in its own error
strings: `LaneStatus.Blocked(...)` at line 134, `blocked_reason` at 140, and
`cell_result_error(...)` at 175, each triggered by `if self.base_runtime ==
"jit"`. The header comment (39-46) states the gap directly.

Classification note for the silent-wrong-result sweep: this row does **not**
belong to that class. It returns an honest error rather than a wrong answer, so
it is a feature gap (per-cell Simple->PTX compile path missing), not a
correctness defect. Only `KERNEL_PTX_PATH` (line 60), a checked-in fixed kernel
artifact, ever executes.

Not proven: no `Results:` line — CUDA hardware lanes were not exercised.

## Update 2026-12-08 (ARM64 Linux verification)

- Confirmed `src/lib/nogc_sync_mut/notebook/cuda_exec.spl` (`:133-141`, `:174-175`) still returns explicit `LaneStatus.Blocked` / `cell_result_error` for `base_runtime == "jit"` (no per-cell Simple->PTX pipeline).
- Ran `test/02_integration/app/tools/notebook/cuda_exec_spec.spl` via `bin/local/simple --mode=interpreter`: `4 total, 3 passed, 1 failed` (`resident submode` hits `unknown extern function: rt_cuda_device_get_attribute`).
- Transitioned shard `fixing` -> `open` (stale 2026-11-09 claim released) and added parseable `Status:` line above.

## Update 2026-12-18 (Lane C path sync)

- Updated stale moved path `src/lib/nogc_sync_mut/notebook/cuda_exec.spl` -> `src/app/gpu_lane/notebook/cuda_exec.spl` in shard and doc (lines 133-141, 174-175 remain unchanged; status remains `open`).

