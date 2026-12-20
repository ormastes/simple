# Registry Install Observation Specification

> Tests covering Opt-in registry install stage observations (PERF-01).

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 3 | 3 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Registry Install Observation Specification

## Scenarios

### Opt-in registry install stage observations (PERF-01)

#### reports ordered monotonic durations without confusing them with operation counts

- Measure planning and apply boundary samples independently
   - Expected: stage.planning_ns equals `50`
   - Expected: stage.apply_ns equals `60`
- Project the measured durations beside the actual activation outcome


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Measure planning and apply boundary samples independently")
val stage = registry_install_observation(100, 150, 210).unwrap()
expect(stage.planning_ns).to_equal(50)
expect(stage.apply_ns).to_equal(60)
step("Project the measured durations beside the actual activation outcome")
val output = registry_install_summary("activated", "abc", true, true, Some(stage))
expect(output).to_contain("\"planning_ns\":50")
expect(output).to_contain("\"apply_ns\":60")
expect(output).to_contain("\"status\":\"activated\"")
```

</details>

#### never reports failed or backward clock samples as zero work

- Reject every invalid sample sequence without inventing a measurement


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Reject every invalid sample sequence without inventing a measurement")
expect(registry_install_observation(-1, 100, 200).is_none()).to_be(true)
expect(registry_install_observation(100, 99, 200).is_none()).to_be(true)
expect(registry_install_observation(100, 200, 199).is_none()).to_be(true)
val output = registry_install_summary("already_active", "abc", true, true, None)
expect(output).to_contain("\"stage_observation\":null")
expect(output).to_contain("\"status\":\"already_active\"")
```

</details>

#### preserves the default summary and distinguishes true zero elapsed from unavailable

- Retain the existing result shape when observation is not requested
   - Expected: output equals `{"status":"already_active","archive_sha256":"abc"}`
- Emit an available measurement in both output formats even on equal clock ticks
   - Expected: stage.planning_ns equals `0`
   - Expected: stage.apply_ns equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Retain the existing result shape when observation is not requested")
val output = registry_install_summary("already_active", "abc", true, false, None)
expect(output).to_equal("{\"status\":\"already_active\",\"archive_sha256\":\"abc\"}")
step("Emit an available measurement in both output formats even on equal clock ticks")
val stage = registry_install_observation(100, 100, 100).unwrap()
expect(stage.planning_ns).to_equal(0)
expect(stage.apply_ns).to_equal(0)
val sdn = registry_install_summary("already_active", "abc", false, true, Some(stage))
expect(sdn).to_contain("planning_ns: 0")
expect(sdn).to_contain("apply_ns: 0")
```

</details>

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Source | `test/01_unit/app/pkg/registry_install_observation_spec.spl` |
| Updated | 2026-12-02 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

Tests covering Opt-in registry install stage observations (PERF-01).
- Opt-in registry install stage observations (PERF-01)

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 3 |
| Active scenarios | 3 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>
