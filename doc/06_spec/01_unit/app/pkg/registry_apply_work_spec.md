# Registry Apply Work Specification

> Tests covering Registry apply boundary counters (PERF-01).

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 3 | 3 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Registry Apply Work Specification

## Scenarios

### Registry apply boundary counters (PERF-01)

#### records each completed stage and graph preparation without counting the final activation twice

- Record two successful archive stages and their actual member counts
   - Expected: work.archive_stages equals `2`
   - Expected: work.staged_members equals `8`
   - Expected: work.graph_preparations equals `2`
   - Expected: work.graph_activations equals `1`
   - Expected: work.leaf_activations equals `0`
   - Expected: work.active_replays equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Record two successful archive stages and their actual member counts")
var work = registry_apply_work_empty()
work = registry_apply_record_stage(work, 3)
work = registry_apply_record_graph_preparation(work)
work = registry_apply_record_stage(work, 5)
work = registry_apply_record_graph_preparation(work)
work = registry_apply_record_graph_activation(work)
expect(work.archive_stages).to_equal(2)
expect(work.staged_members).to_equal(8)
expect(work.graph_preparations).to_equal(2)
expect(work.graph_activations).to_equal(1)
expect(work.leaf_activations).to_equal(0)
expect(work.active_replays).to_equal(0)
```

</details>

#### distinguishes a leaf activation from the no-op path

- Record a leaf stage and completed activation
   - Expected: cold.archive_stages equals `1`
   - Expected: cold.staged_members equals `4`
   - Expected: cold.leaf_activations equals `1`
- Record an already-active replay without staging or activation
   - Expected: warm.archive_stages equals `0`
   - Expected: warm.staged_members equals `0`
   - Expected: warm.leaf_activations equals `0`
   - Expected: warm.graph_preparations equals `0`
   - Expected: warm.graph_activations equals `0`
   - Expected: warm.active_replays equals `1`


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Record a leaf stage and completed activation")
val cold = registry_apply_record_leaf_activation(registry_apply_record_stage(registry_apply_work_empty(), 4))
expect(cold.archive_stages).to_equal(1)
expect(cold.staged_members).to_equal(4)
expect(cold.leaf_activations).to_equal(1)
step("Record an already-active replay without staging or activation")
val warm = registry_apply_record_active_replay(registry_apply_work_empty())
expect(warm.archive_stages).to_equal(0)
expect(warm.staged_members).to_equal(0)
expect(warm.leaf_activations).to_equal(0)
expect(warm.graph_preparations).to_equal(0)
expect(warm.graph_activations).to_equal(0)
expect(warm.active_replays).to_equal(1)
```

</details>

#### includes work only when explicitly supplied, independently of timing data

- Preserve the legacy JSON shape with neither observation enabled
   - Expected: legacy equals `{"status":"already_active","archive_sha256":"abc"}`
- Encode actual counters even when the independent clock observation is unavailable


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Preserve the legacy JSON shape with neither observation enabled")
val legacy = registry_install_summary_with_work("already_active", "abc", true, false, None, None)
expect(legacy).to_equal("{\"status\":\"already_active\",\"archive_sha256\":\"abc\"}")
step("Encode actual counters even when the independent clock observation is unavailable")
val warm = registry_apply_record_active_replay(registry_apply_work_empty())
val observed = registry_install_summary_with_work("already_active", "abc", true, true, None, Some(warm))
expect(observed).to_contain("\"stage_observation\":null")
expect(observed).to_contain("\"archive_stages\":0")
expect(observed).to_contain("\"active_replays\":1")
val sdn = registry_install_summary_with_work("already_active", "abc", false, false, None, Some(warm))
expect(sdn).to_contain("archive_stages: 0")
expect(sdn).to_contain("active_replays: 1")
```

</details>

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Source | `test/01_unit/app/pkg/registry_apply_work_spec.spl` |
| Updated | 2026-12-03 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

Tests covering Registry apply boundary counters (PERF-01).
- Registry apply boundary counters (PERF-01)

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 3 |
| Active scenarios | 3 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>
