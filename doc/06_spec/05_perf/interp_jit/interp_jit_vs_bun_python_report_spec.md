# Interpreter & JIT vs Bun and Python Benchmark Report Specification Manual

## Purpose and Audience

Executable SSpec gate and report generator (`test/05_perf/interp_jit/interp_jit_vs_bun_python_report_spec.spl`) covering requirements `REQ-INTERP-JIT-PERF-001` through `REQ-INTERP-JIT-PERF-004`.

- **Purpose**: Validate cross-runtime performance, peak RSS memory, and storage receipts (`schema: interp-jit-vs-bun-python-v1`), optionally verify in-process `perf_joint_compare_v1` ratios, and emit the comparison Markdown report and SDN metrics snapshot.
- **Audience**: Compiler/interpreter engineers, performance maintainers, and release qualification operators.
- **Scope**: Four execution targets (`simple_interp_normal`, `simple_interp_jit`, `bun`, `python`) across eight checksum-verified workloads (`startup_noop`, `startup_hello`, `run_int_loop`, `run_fib`, `run_array_sum`, `run_dict_struct`, `run_string_build`, `run_hot_call_jit`).

## Assumptions and Preconditions

- Prior to executing the SSpec gate, `scripts/perf/interp_jit/profile-interpreter-jit-vs-bun-python.shs` has produced `build/test-artifacts/05_perf/interp_jit_vs_bun_python/receipt.sdn`.
- `bun` and `python3`/`python` are available on `PATH` or standard WinGet/user install paths, and `SIMPLE_BINARY` points to the tested Simple executable.

## Operator Primary Workflow

```bash
# Step 1: Collect the 4-target x 8-workload benchmark receipt
sh scripts/perf/interp_jit/profile-interpreter-jit-vs-bun-python.shs --runs 3 --warmups 1

# Step 2: Validate invariants and generate Markdown + SDN outputs
SIMPLE_BINARY=C:/dev/keep/seeds/simple-local-20261129-lazy.exe \
  .\bin\simple.cmd test --no-db test/05_perf/interp_jit/interp_jit_vs_bun_python_report_spec.spl
```

## Scenarios

### verifies all four targets carry available provenance and valid SHA-256

- Read the benchmark receipt and verify target provenance

```text
capture(exec): toolchains table parsed from receipt.sdn (4 available targets with 64-char SHA-256 digests and non-zero runtime_bytes)
```

### verifies all eight workloads complete with identical checksums and zero temp leaks

- Validate running perf, peak RSS, storage bytes, and cross-runtime checksum parity

```text
capture(exec): metrics rows across 8 workloads x 4 targets (32 complete rows, matching checksums, residual_temp_bytes == 0)
```

### rejects non-zero residual temp storage leaks and checksum divergence

- Construct an adverse receipt with a temp leak and checksum mismatch
- Confirm the fail-closed gate rejects the mutated receipt

```text
capture(exec): adverse synthetic receipt validation errors (> 0 errors triggered)
```

### evaluates optional in-process joint verdicts and writes the Markdown report and SDN metrics

- Evaluate optional in-process Before/After pairs via perf_joint_compare_v1
- Render and persist the comparison Markdown report and SDN metrics snapshot

```text
capture(exec): generated Markdown report at doc/09_report/interp_jit_perf/pure_simple_interp_jit_vs_bun_python_2026-11-29.md and SDN metrics at doc/10_metrics/interp_jit_perf/pure_simple_interp_jit_vs_bun_python_2026-11-29.sdn
```

## Evidence

- Receipt artifact: `build/test-artifacts/05_perf/interp_jit_vs_bun_python/receipt.sdn` (`schema: interp-jit-vs-bun-python-v1`, 4 targets, 32 metric rows).
- Generated Markdown report: `doc/09_report/interp_jit_perf/pure_simple_interp_jit_vs_bun_python_2026-11-29.md`.
- Generated SDN baseline: `doc/10_metrics/interp_jit_perf/pure_simple_interp_jit_vs_bun_python_2026-11-29.sdn`.

## Compatibility and Unsupported Limitations

- Requires `receipt.sdn` (`schema: interp-jit-vs-bun-python-v1`) to be generated before running the spec.
- When `inprocess_before_after.sdn` is absent, Section 4 of the generated report marks it `status=absent` without synthesizing data.
- On diagnostic seed runs (`simple-local-20261129-lazy.exe`), admission labels record `diagnostic-seed-interp` / `diagnostic-seed-jit` rather than `pure-simple-*`.

## Verification Guidance and Troubleshooting / Recovery

- Run `.\bin\simple.cmd sspec-maintain scan test/05_perf/interp_jit/interp_jit_vs_bun_python_report_spec.spl` (or `sh scripts/check/sspec-score-seed-lane.shs test/05_perf/interp_jit/interp_jit_vs_bun_python_report_spec.spl`) to audit Modern SSpec documentization score.
- Inspect `receipt.sdn` `reason` columns if any cell reports `failed` (`jit_engine_demotion`, `checksum_mismatch_*`, or `exit_*`).
- Recovery: re-run `profile-interpreter-jit-vs-bun-python.shs --runs 3 --warmups 1` after resolving missing tools or temp leaks, then re-run `interp_jit_vs_bun_python_report_spec.spl`.

## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-INTERP-JIT-PERF-001`
- `REQ-INTERP-JIT-PERF-002`
- `REQ-INTERP-JIT-PERF-003`
- `REQ-INTERP-JIT-PERF-004`

## Generation History

- Manual synchronized with `test/05_perf/interp_jit/interp_jit_vs_bun_python_report_spec.spl` (`rules: ssdoc-rules/1`).

Source SHA-256: `5ad937de3da30a0c439e427bb4c8c0048141a753fa7a8f32fb0f77235eaeb2ff`.
