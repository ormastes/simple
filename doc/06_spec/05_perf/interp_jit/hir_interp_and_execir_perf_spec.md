# HIR Interpreter & ExecIR Hotpath Performance Specification Manual

## Purpose and Audience

Executable SSpec microbenchmark suite (`test/05_perf/interp_jit/hir_interp_and_execir_perf_spec.spl`) covering requirement `REQ-PERF-INTERP-JIT-001`.

- **Purpose**: Benchmark pure-Simple HIR interpreter (`src/compiler/70.backend/backend/interpreter*.spl`, `env.spl`) and flat register-bytecode `ExecIR` (`src/compiler/95.interp/execir.spl`, `mir_interpreter.spl`) hotpaths to verify BEFORE/AFTER microsecond speedups and differential parity.
- **Audience**: Compiler, interpreter, and runtime performance engineers.
- **Scope**: `eval_binop` trace-off fast path, O(1) `try_construct_struct` indexing, `MirInterpreter` structural fingerprint memoization, and `ExecIR` range-partitioned opcode dispatch.

## Assumptions and Preconditions

- `SIMPLE_BINARY` points to a tree-matching Simple runtime binary and `SIMPLE_INTERP_TRACE` is `"0"` for trace-off measurements.
- Pass `--no-db` when running `simple test` to avoid test-DB lock contention.

## Operator Primary Workflow

```bash
SIMPLE_BINARY=C:/dev/keep/seeds/simple-local-20261129-lazy.exe \
  .\bin\simple.cmd test --no-db test/05_perf/interp_jit/hir_interp_and_execir_perf_spec.spl
```

## Scenarios

### (a) HIR eval_binop arithmetic loop (5,000 calls, trace OFF)

- Benchmark 5,000 HIR `eval_binop` `Add` calls with trace disabled (`oracle: result = 5000`).

```text
capture(exec): [perf] hir_eval_binop_5000 elapsed microseconds and sum oracle
```

### (b) HIR try_construct_struct across 50 structs/classes (500 constructions)

- Benchmark 500 `try_construct_struct` calls on a 50-type module (25 structs + 25 classes, `oracle: constructed = 500`).

```text
capture(exec): [perf] hir_try_construct_struct_500 elapsed microseconds and construction count
```

### (c) MirInterpreter + ExecIR repeated-call throughput (200x 500-iter sum_loop)

- Benchmark 200 `execute_function` calls on 500-iter `sum_loop` via ExecIR tier (`oracle: total = 24950000`, `execir_memo_size = 1`, `execir_probe_count = 1`).

```text
capture(exec): [perf] mir_execir_200x500_calls elapsed microseconds, memo size, and probe count
```

### (d) ExecIR inner loop execution (execir_run on 50,000 iterations)

- Benchmark `execir_run` on 50,000-iteration `sum_loop` (`oracle: result = 1249975000`).

```text
capture(exec): [perf] execir_run_50000 elapsed microseconds and arithmetic sum oracle
```

## Evidence

- `[perf]` stdout lines printed by `test/05_perf/interp_jit/hir_interp_and_execir_perf_spec.spl`.

## Compatibility and Unsupported Limitations

- `ExecIR` encodes integer/boolean straight-line MIR subsets; unsupported operations fall back cleanly to `MirInterpreter`.
- Wall-clock microsecond timings vary with host load; generous upper-bound guards protect against pathological stalls.

## Verification Guidance and Troubleshooting / Recovery

- Run `test/01_unit/compiler/interp_jit_perf/hir_execir_hotpath_regression_spec.spl` and `test/01_unit/compiler/interp/mir_interp_execir_tier_spec.spl` to verify trace-on/off parity, scope shadowing, and `ExecIR` fingerprint differentiation.
- Recovery: if `execir_memo_size()` or `execir_probe_count_value()` drifts, check `_execir_key` and `execir_entries` in `mir_interpreter.spl`.

## Traceability

- `REQ-PERF-INTERP-JIT-001`

## Generation History

- Manual synchronized with `test/05_perf/interp_jit/hir_interp_and_execir_perf_spec.spl` (`rules: ssdoc-rules/1`).
