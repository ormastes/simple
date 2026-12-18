# Shard Zero Workers In Process Specification

> Tests covering zero affordable shard workers.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 6 | 6 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Shard Zero Workers In Process Specification

## Scenarios

### zero affordable shard workers

#### clamps the lane's effective tree budget below one worker estimate

<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val effective = shard_effective_tree_budget_kb_v1(0, 0, LANE_FREE_KIB, LANE_RESERVE_KIB)
expect(effective).to_equal(1061956)
expect(shard_pool_workers_v1(effective, LANE_WORKER_KIB)).to_equal(0)
```

</details>

#### admits no worker when free memory is at or under the reserve

<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
expect(shard_effective_tree_budget_kb_v1(0, 0, LANE_RESERVE_KIB, LANE_RESERVE_KIB)).to_equal(0)
expect(shard_pool_workers_v1(0, LANE_WORKER_KIB)).to_equal(0)
```

</details>

#### keeps a 0 count disabled through the closure clamp (pool never started)

<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val small_max = native_build_small_closure_max_v1("")
expect(native_build_shard_count_for_closure_v1(0, 1, small_max)).to_equal(0)
expect(native_build_shard_count_for_closure_v1(0, -1, small_max)).to_equal(0)
expect(native_build_shard_count_for_closure_v1(0, 500, small_max)).to_equal(0)
```

</details>

#### runs a one-file hello world in process even when a worker is affordable

<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val small_max = native_build_small_closure_max_v1("")
expect(native_build_shard_count_for_closure_v1(1, 1, small_max)).to_equal(0)
expect(native_build_shard_count_for_closure_v1(8, 1, small_max)).to_equal(0)
```

</details>

#### still fans out when workers are affordable on a large closure

<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val small_max = native_build_small_closure_max_v1("")
expect(native_build_shard_count_for_closure_v1(8, 500, small_max)).to_equal(8)
val effective = shard_effective_tree_budget_kb_v1(0, 0, 49000000, LANE_RESERVE_KIB)
expect(shard_pool_workers_v1(effective, LANE_WORKER_KIB)).to_equal(7)
```

</details>

#### returns 0, never a negative or waiting count, when the parent reserve fills the tree

<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
expect(shard_threads_parent_cap_for(1, LANE_WORKER_KIB, 0, 1000000, false,
    LANE_PARENT_PEAK_KIB)).to_equal(0)
```

</details>

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Source | `test/01_unit/app/cli/shard_zero_workers_in_process_spec.spl` |
| Updated | 2026-12-18 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

Tests covering zero affordable shard workers.
- zero affordable shard workers

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 6 |
| Active scenarios | 6 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>
