# Core Simple Interpreter Hot-Path Performance Specification Manual

## Purpose and Audience

Executable SSpec microbenchmark suite (`test/05_perf/interp/core_interp_hotpath_perf_spec.spl`) covering requirements `REQ-INTERP-PERF-001` through `REQ-INTERP-PERF-005` (`NFR-006`).

- **Purpose**: Measure core tree-walk interpreter (`src/compiler/10.frontend/core/interpreter/`) hot-path microbenchmarks and verify zero-regression structural oracles across value-arena allocation, immediate tagged integers, chained symbol hashmaps, lexical scope push/pop reuse, struct field lookup, and function-table dispatch.
- **Audience**: Compiler and interpreter runtime engineers optimizing `src/compiler/10.frontend/core/interpreter/`.
- **Scope**: `value.spl`, `ops.spl`, `env.spl`, `eval.spl`, `eval_stmts.spl`, `eval_calls.spl`, `eval_tables.spl`, `hashmap.spl`.

## Assumptions and Preconditions

- `SIMPLE_BINARY` points to a tree-matching Simple runtime binary (e.g. `C:/dev/keep/seeds/simple-local-20261129-lazy.exe` or a deployed pure-Simple runtime under `bin/release/`).
- Pass `--no-db` when running `simple test` so concurrent lanes do not contend on `doc/08_tracking/test/test_db.sdn`.

## Operator Primary Workflow

```bash
SIMPLE_BINARY=C:/dev/keep/seeds/simple-local-20261129-lazy.exe \
  .\bin\simple.cmd test --no-db test/05_perf/interp/core_interp_hotpath_perf_spec.spl
```

## Scenarios

### benchmarks large struct field upsert and lookup scaling

- Upsert and look up 250 fields on a core interpreter struct value (`oracle: sum = 186750`).

### benchmarks chained symbol hashmap probe cost at 800 entries

- Populate an `HM_SIZE`-bucket chained table with 800 symbol keys and probe 4 rounds (`oracle: hits = 3200`).

### benchmarks core integer arithmetic loop outside small-int cache and tracks arena growth

- Run 20,000 integer arithmetic/comparison ops (`5000 x 4` calls to `val_add`, `val_sub`, `val_mul`, `val_lt`) outside `0..255` (`oracle: acc = 16000`, `arena_growth = 0` with immediate tagged ints).

### benchmarks scope push, define, lookup, and pop cycles

- Run 5,000 `env_push_scope` / `env_define` / `env_lookup` / `env_pop_scope` cycles (`oracle: sum = 2500000`).

### benchmarks owned and caller-routed function table lookups

- Register 64 owned functions with import routes and perform 2,000 lookups (`oracle: hits = 1000`, `total_id = 1031020`).

## Evidence

- `[hotpath-bench]` stdout lines reporting elapsed microseconds (`us`), probe steps, and `arena_growth` from `test/05_perf/interp/core_interp_hotpath_perf_spec.spl`.

## Compatibility and Unsupported Limitations

- Absolute microsecond timings depend on host CPU load; structural oracles (`sum`, `hits`, `steps`, `arena_growth`) remain deterministic across hosts.
- Integers outside `[-2^47, 2^47 - 1]` fall back seamlessly to arena-backed `VAL_INT` slots.

## Verification Guidance and Troubleshooting / Recovery

- Run `sh scripts/check/sspec-score-seed-lane.shs test/05_perf/interp/core_interp_hotpath_perf_spec.spl` to audit SSpec quality.
- A checksum or `arena_growth > 0` regression on `core_int_arith_loop_20k` indicates immediate-int tagging or `ops.spl` unboxed dispatch broke.
- Recovery: re-run `core_interp_imm_int_and_scope_regression_spec.spl` and `core_interp_call_and_jit_state_perf_spec.spl` to isolate value-tagging vs scope-bucket defects.

## Traceability

- `REQ-INTERP-PERF-001`
- `REQ-INTERP-PERF-002`
- `REQ-INTERP-PERF-003`
- `REQ-INTERP-PERF-004`
- `REQ-INTERP-PERF-005`

## Generation History

- Manual synchronized with `test/05_perf/interp/core_interp_hotpath_perf_spec.spl` (`rules: ssdoc-rules/1`).
