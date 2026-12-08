# carbon_fiber_launchable_compiler_spec

> System-level verification for the Carbon Fiber-Launchable Compiler + CPU/IO/Wait Profiler & Fibers-Per-Process Sizer (`src/app/buildrunner/compiler_fiber_launcher_v1.spl`). Readers: BuildRunner, compiler driver, and task scheduler maintainers.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 5 | 5 | 0 | 0 |

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler / Build Performance |
| Status | Active |
| Source | `test/03_system/compiler/build_perf/carbon_fiber_launchable_compiler_spec.spl` |
| Updated | 2026-12-08 |

## Purpose and Audience

Verifies six core invariants of the Carbon Fiber-Launchable Compiler (`REQ-FC-001` through `REQ-FC-006`):

1. **Conservative Default Fibers-Per-Process (`REQ-FC-001`):** `DEFAULT_COMPILER_FIBERS_PER_PROCESS_V1` is `2` whenever `--fibers-per-process` and `SIMPLE_COMPILER_FIBERS` are omitted or set to `"default"`.
2. **Explicit Fibers-Per-Process & Fail-Closed Validation (`REQ-FC-002`):** Supports explicit positive integers (`--fibers-per-process=<N>` / `SIMPLE_COMPILER_FIBERS=<N>`), rejects `<= 0` or non-numeric inputs, and clamps to RAM with `ram_clamped = true` when bounded.
3. **Auto Mathematical Sizer (`REQ-FC-003`):** Computes `N_compile_fibers = min(ceil(C * (1 + r_io)), 2 * C, floor((RAM_process - RAM_reserve) / arena_peak_per_fiber))` and `N_io_fibers` in `[2*C, 4*C]` across CPU-bound, I/O-bound, and RAM-constrained regimes.
4. **Single-Process Multi-Fiber Launch (`REQ-FC-004`):** Assigns multiple compile units (`1 source file -> .o`) onto concurrent fibers in `ByteTokenPipelineV1` inside 1 process with `unit_subprocess_spawns == 0`.
5. **CPU/IO/Wait Profiling & Deterministic Parent-Authoritative Commit (`REQ-FC-005`):** Aggregates `cpu_us`, `file_io_us`, `wait_us`, `wall_us`, and `arena_peak_bytes` across fibers and commits artifacts/diagnostics/profiles in canonical sorted `unit_id` order.
6. **SDN Profile Receipt & Cancellation Cleanup (`REQ-FC-006`):** Emits `schema: "simple-compiler-fiber-launch-v1"` SDN receipts and fails closed on mid-flight fiber errors.

## Operator Workflow

Run with `SIMPLE_LIB` set to the worktree `src` directory:

```powershell
$env:SIMPLE_LIB = "C:\dev\wt-bp\carbon-fiber-compiler\src"
simple test test/03_system/compiler/build_perf/carbon_fiber_launchable_compiler_spec.spl --mode=interpreter
```

## Scenarios

1. **Default Conservative Mode (`REQ-FC-001`):** Confirms omitted flag/env and `"default"` resolve to `resolved_fibers = 2` even on 20C/128 GiB hosts.
2. **Explicit Mode Validation & RAM Clamping (`REQ-FC-002`):** Confirms CLI flag precedence, valid explicit `N = 6`, RAM-clamped `6 -> 3`, and fail-closed rejection of `0`, `-4`, and `"abc"`.
3. **Auto Sizing Across Regimes (`REQ-FC-003`):** Exercises CPU-bound (`r_io = 0.1` -> `9`), I/O-bound (`120 ms` CPU / `496 ms` IO+wait -> capped at `2*C = 16`, `io_fibers = 32`), and RAM-constrained `P3a` (`14 GiB`/fiber -> clamped to `8`), plus `CarbonProcessPoolConfigV1` binding.
4. **Multi-Fiber 1-Process Dispatch & Aggregation (`REQ-FC-004`, `REQ-FC-005`):** Compiles 4 out-of-order units inside 1 process (`unit_subprocess_spawns == 0`, `active_fiber_peak > 1`), verifying sorted commit (`u_a`, `u_b`, `u_m`, `u_z`) and exact CPU/IO/Wait/Arena totals.
5. **SDN Receipt & Mid-Flight Cancellation (`REQ-FC-006`):** Checks `simple-compiler-fiber-launch-v1` SDN output and fail-closed pipeline cancellation on unit failure.
