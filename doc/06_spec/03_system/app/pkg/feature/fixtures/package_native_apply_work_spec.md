# package_native_apply_work_spec

> Explicit opt-in native acceptance on Windows. The operator supplies absolute paths to an admitted package client, an independent Python oracle and an exact dependency-free signed-fixture-compatible archive. Independently approved SHA-256 pins constrain the client and archive before the benchmark creates any fixture. The benchmark verifies all installed member digests and the exact reported apply-boundary completions for every fresh and warm installation.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 1 | 1 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# package_native_apply_work_spec

Explicit opt-in native acceptance on Windows. The operator supplies absolute paths to an admitted package client, an independent Python oracle and an exact dependency-free signed-fixture-compatible archive. Independently approved SHA-256 pins constrain the client and archive before the benchmark creates any fixture. The benchmark verifies all installed member digests and the exact reported apply-boundary completions for every fresh and warm installation.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Requirements | doc/05_design/infra/simple_registry_package_distribution.md |
| Plan | doc/03_plan/benchmark/package_offline_install.md |
| Design | doc/03_plan/benchmark/package_offline_install.md |
| Research | N/A |
| Source | `test/03_system/app/pkg/feature/fixtures/package_native_apply_work_spec.spl` |
| Updated | 2026-12-03 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

Explicit opt-in native acceptance on Windows. The operator supplies absolute
paths to an admitted package client, an independent Python oracle and an exact
dependency-free signed-fixture-compatible archive. Independently approved SHA-256
pins constrain the client and archive before the benchmark creates any fixture.
The benchmark verifies all installed member digests and the exact reported
apply-boundary completions for every fresh and warm installation.

## Examples

Set SIMPLE_PKG_OBSERVE_CLIENT, SIMPLE_PKG_OBSERVE_CLIENT_SHA256,
SIMPLE_PKG_OBSERVE_ARCHIVE, SIMPLE_PKG_OBSERVE_ARCHIVE_SHA256,
SIMPLE_PKG_OBSERVE_PYTHON and SIMPLE_PKG_OBSERVE_TARGET to the approved absolute
paths, digests and host triple. Use a matching @fixture/stream-pack@1.0.0
library archive with a unique lib/payload.bin regular member.

Select this exact spec path on an admitted self-hosted runner with --assert-ran.
The opt-in fixture is excluded from ordinary test discovery. Missing inputs
or unavailable native evidence fail the explicitly selected test.

**Requirements:** doc/05_design/infra/simple_registry_package_distribution.md
**Plan:** doc/03_plan/benchmark/package_offline_install.md
**Design:** doc/03_plan/benchmark/package_offline_install.md
**Research:** N/A

## Scenarios

### Native signed-offline package apply work acceptance

#### reports actual stage completions for fresh activations and zero stage work on valid already-active replays

- Require independently approved client and archive inputs
- Run the controlled signed offline benchmark with real native completion counters
- Require independent verification of exact cold and warm counter records and committed member digests
   - Expected: code equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 36 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Require independently approved client and archive inputs")
val binary = env_get("SIMPLE_PKG_OBSERVE_CLIENT")
val binary_sha = env_get("SIMPLE_PKG_OBSERVE_CLIENT_SHA256")
val archive = env_get("SIMPLE_PKG_OBSERVE_ARCHIVE")
val archive_sha = env_get("SIMPLE_PKG_OBSERVE_ARCHIVE_SHA256")
val python = env_get("SIMPLE_PKG_OBSERVE_PYTHON")
val target = env_get("SIMPLE_PKG_OBSERVE_TARGET")
for path in [binary, archive, python]:
    if not is_absolute_path(path) or not file_is_regular_no_follow(path):
        fail("Native package observation requires explicitly supplied absolute regular files")
        return
if not sha256_lower_hex_valid(binary_sha) or not sha256_lower_hex_valid(archive_sha) or target == "":
    fail("Native package observation requires independently approved SHA-256 pins and host target")
    return
val repository = cwd().replace("\\", "/")
val scratch = "{repository}/build/test-artifacts/pkg-native-work-{getpid()}-{time_now_unix_micros()}"
match path_entry_present(scratch):
    case Ok(false): ()
    case _:
        fail("Native package observation scratch must be absent")
        return
if not dir_create_all(scratch):
    fail("Cannot create isolated native package observation scratch")
    return

step("Run the controlled signed offline benchmark with real native completion counters")
val oracle = repository + "/test/fixtures/pkg/benchmark_offline_install.py"
val args = ["-E", oracle, binary, archive, "--target=" + target, "--expected-binary-sha256=" + binary_sha,
    "--expected-archive-sha256=" + archive_sha, "--temp-parent=" + scratch, "--trials=3", "--observe-work"]
val (stdout, stderr, code) = process_run_bounded(python, args, 1100000, 65536)
step("Require independent verification of exact cold and warm counter records and committed member digests")
if code != 0:
    fail("Native package observation oracle failed: " + stderr + stdout)
    return
expect(code).to_equal(0)
expect(stdout).to_contain("benchmark.sdn")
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
