# package_benchmark_process_work_spec

> Opt-in Windows process-counter acceptance. The independent benchmark fixture runs a child that reads/writes controlled bytes, touches memory and performs CPU work. It checks real OS process observations without timing a package client. Missing Python or unavailable counter providers are errors.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 1 | 1 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# package_benchmark_process_work_spec

Opt-in Windows process-counter acceptance. The independent benchmark fixture runs a child that reads/writes controlled bytes, touches memory and performs CPU work. It checks real OS process observations without timing a package client. Missing Python or unavailable counter providers are errors.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Requirements | doc/05_design/infra/simple_registry_package_distribution.md |
| Plan | doc/03_plan/benchmark/package_offline_install.md |
| Design | doc/03_plan/benchmark/package_offline_install.md |
| Research | N/A |
| Source | `test/03_system/app/pkg/feature/fixtures/package_benchmark_process_work_spec.spl` |
| Updated | 2026-12-03 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

Opt-in Windows process-counter acceptance. The independent benchmark fixture
runs a child that reads/writes controlled bytes, touches memory and performs
CPU work. It checks real OS process observations without timing a package
client. Missing Python or unavailable counter providers are errors.

## Examples

Run the exact fixture file on the admitted Windows test runner. This is a
measurement-provider test, not a Simple package benchmark run.

**Requirements:** doc/05_design/infra/simple_registry_package_distribution.md
**Plan:** doc/03_plan/benchmark/package_offline_install.md
**Design:** doc/03_plan/benchmark/package_offline_install.md
**Research:** N/A

## Scenarios

### Independent package benchmark process observations

#### reads exact lifetime counters for the completed controlled Windows child

- Run the independent benchmark oracle outside the package installation
- Require actual child CPU, peak working set and I/O observations
   - Expected: code equals `0`
   - Expected: stderr equals ``


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Run the independent benchmark oracle outside the package installation")
val oracle = cwd() + "/test/fixtures/pkg/benchmark_process_work.py"
val (stdout, stderr, code) = process_run_bounded("python", [oracle, "--self-check"], 30000, 65536)
step("Require actual child CPU, peak working set and I/O observations")
expect(code).to_equal(0)
expect(stdout).to_contain("PASS controlled Windows process CPU, peak working set and I/O observations")
expect(stderr).to_equal("")
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 1 |
| Active scenarios | 1 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


## Related Documentation

- **Requirements:** `doc/05_design/infra/simple_registry_package_distribution.md`
- **Plan:** `doc/03_plan/benchmark/package_offline_install.md`
- **Design:** `doc/03_plan/benchmark/package_offline_install.md`


</details>
