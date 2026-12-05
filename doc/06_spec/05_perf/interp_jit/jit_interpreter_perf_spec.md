# Tiered JIT, JIT Interpreter Backend, Core JIT & JIT SFFI Performance Manual

## Purpose and Audience

Executable SSpec microbenchmark suite (`test/05_perf/interp_jit/jit_interpreter_perf_spec.spl`) covering requirement `REQ-PERF-INTERP-JIT-C`.

- **Purpose**: Benchmark pure-Simple JIT hotpaths and storage hygiene across `TieredJitManager`, `JitInterpreterBackend`, `core/interpreter/jit.spl`, and `src/app/io/jit_sffi.spl`.
- **Audience**: Compiler, interpreter, and JIT runtime engineers.
- **Scope**: Hot call-count updates (`record_call`, `is_native`), module prescan reuse (`_seed_lowering_prescan_v1`), `try_jit_execute` return-type caching, core JIT single-hash lookup + stale sweep compaction, and `tmp/jit/` residual storage cleanup.

## Assumptions and Preconditions

- `SIMPLE_BINARY` points to a tree-matching Simple runtime binary.
- Pass `--no-db` when running `simple test` to avoid test-DB lock contention.

## Operator Primary Workflow

```bash
SIMPLE_BINARY=C:/dev/keep/seeds/simple-local-20261129-lazy.exe \
  .\bin\simple.cmd test --no-db test/05_perf/interp_jit/jit_interpreter_perf_spec.spl
```

## Scenarios

### (a) TieredJitManager.record_call + is_native hot-call throughput (10,000 calls, 1KB+ source)

- Benchmark 10,000 `TieredJitManager.record_call` + `is_native` calls on 4 1KB+ functions (`oracle: native_hits > 9900`, `call = 42`, `plan_calls = 2500`, `tier = Fast`, `creations = 1`).

### (b) JitInterpreterBackend multi-function module compile (10 functions) and execute dispatch

- Benchmark `JitInterpreterBackend.try_jit_compile` across 10 functions in a module and 50 `try_jit_execute` dispatches (`oracle: prescans = 1`, `attempts = 10`, `sum = 850`).

### (c) core/interpreter/jit.spl record_call (disabled/enabled), execute_checked, and sweep scaling

- Benchmark disabled vs enabled `jit_record_call`, `jit_try_execute_checked`, and `jit_sweep_stale` compaction (`oracle: exec_hits = 5000`, `swept = 600`, `live = 0`).

### (d) jit_sffi temp-file storage footprint and deterministic cleanup

- Verify `rt_exec_manager_cleanup` removes all tracked temp files under `tmp/jit/` (`oracle: mid_files = 0`, `end_files = 0`, `end_bytes = 0`).

## Evidence

- `[jit-perf]` stdout lines reporting microsecond timings and `tmp/jit/` residual file/byte counts from `test/05_perf/interp_jit/jit_interpreter_perf_spec.spl`.

## Compatibility and Unsupported Limitations

- Wall-clock timings vary with host CPU load; storage and functional oracles remain deterministic across hosts.
- When executed under the Rust seed, `LocalExecutionManager` routes via `jit_sffi.spl` soft-JIT execution.

## Verification Guidance and Troubleshooting / Recovery

- Run `test/01_unit/compiler/interp_jit_perf/jit_hotpath_mem_storage_regression_spec.spl` and `test/01_unit/compiler/interp/tiered_jit_lazy_creation_spec.spl` to verify lazy creation, prescan isolation, compaction, and cleanup.
- Recovery: non-zero `end_files` or `end_bytes` under `tmp/jit/` indicates a leaked temp artifact in `jit_sffi.spl` cleanup paths.

## Traceability

- `REQ-PERF-INTERP-JIT-C`

## Generation History

- Manual synchronized with `test/05_perf/interp_jit/jit_interpreter_perf_spec.spl` (`rules: ssdoc-rules/1`).
