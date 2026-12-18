# Shard Tree Default Budget Specification

> Tests covering default whole-tree RSS budget, admitted workers under the tree budget, worker subtree peak, per-child retention cap.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 12 | 12 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Shard Tree Default Budget Specification

## Scenarios

### default whole-tree RSS budget

#### is 6 GiB when nothing is declared

<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
expect(SHARD_TREE_RSS_DEFAULT_BUDGET_KIB_V1).to_equal(6 * GIB)
expect(shard_tree_declared_budget_kib_for_v1(0, 0, HOST_KIB)).to_equal(6 * GIB)
expect(shard_tree_declared_budget_kib_for_v1(0, 0, 0)).to_equal(6 * GIB)
```

</details>

#### shrinks to a host smaller than 6 GiB

<details>
<summary>Executable SSpec</summary>

Runnable source: 1 line folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
expect(shard_tree_declared_budget_kib_for_v1(0, 0, 4 * GIB)).to_equal(4 * GIB)
```

</details>

#### leaves an explicitly declared budget or enforced cap alone

<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
expect(shard_tree_declared_budget_kib_for_v1(50 * GIB, 0, HOST_KIB)).to_equal(50 * GIB)
expect(shard_tree_declared_budget_kib_for_v1(2 * GIB, 0, HOST_KIB)).to_equal(2 * GIB)
expect(shard_tree_declared_budget_kib_for_v1(0, 31 * GIB, HOST_KIB)).to_equal(0)
```

</details>

### admitted workers under the tree budget

#### admits fewer than --threads=4 when 4 measured workers exceed 6 GiB

<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# 2026-12-16 repro: coordinator 1.7 GiB, worker subtree ~3.4 GiB.
val got = admitted(4, 0, 0, 0, HOST_KIB, 1782579, 3565158)
expect(got).to_equal(1)
expect(got < 4).to_be_true()
```

</details>

#### admits two when two measured subtrees fit beside the coordinator

<details>
<summary>Executable SSpec</summary>

Runnable source: 1 line folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
expect(admitted(4, 0, 0, 0, HOST_KIB, 1 * GIB, 2 * GIB)).to_equal(2)
```

</details>

#### keeps every requested worker when the measured subtrees are small

<details>
<summary>Executable SSpec</summary>

Runnable source: 1 line folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
expect(admitted(4, 0, 0, 0, HOST_KIB, 1 * GIB, 1 * GIB)).to_equal(4)
```

</details>

#### serialises to one worker, never zero, when the coordinator fills the budget

<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
expect(admitted(4, 0, 0, 0, HOST_KIB, 8 * GIB, 3 * GIB)).to_equal(1)
expect(admitted(4, 0, 0, 0, HOST_KIB, 5 * GIB, 3 * GIB)).to_equal(1)
```

</details>

#### takes the cgroup when it is tighter than the default

<details>
<summary>Executable SSpec</summary>

Runnable source: 1 line folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
expect(admitted(4, 0, 0, 4 * GIB, HOST_KIB, 1 * GIB, 1 * GIB)).to_equal(2)
```

</details>

#### does not shrink an explicitly declared larger budget

<details>
<summary>Executable SSpec</summary>

Runnable source: 1 line folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
expect(admitted(4, 60 * GIB, 0, 0, HOST_KIB, 2 * GIB, 3 * GIB)).to_equal(4)
```

</details>

### worker subtree peak

#### prices a worker at its whole subtree, not the 300 MB wrapper

<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# wrapper HWM 300 MB, live subtree (wrapper + batch child) 3.4 GiB
expect(shard_worker_subtree_peak_kib_v1(307200, 3565158)).to_equal(3565158)
```

</details>

#### keeps the root high-water mark once its children are gone

<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
expect(shard_worker_subtree_peak_kib_v1(2097152, 307200)).to_equal(2097152)
expect(shard_worker_subtree_peak_kib_v1(0, 0)).to_equal(0)
```

</details>

### per-child retention cap

#### never falls below the measured floor when the admission price is clamped small

<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
expect(shard_worker_exported_cap_kib_v1(0)).to_equal(1 * GIB)
expect(shard_worker_exported_cap_kib_v1(102400)).to_equal(1 * GIB)
expect(shard_worker_exported_cap_kib_v1(3 * GIB)).to_equal(3 * GIB)
```

</details>

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Source | `test/01_unit/app/cli/shard_tree_default_budget_spec.spl` |
| Updated | 2026-12-18 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

Tests covering default whole-tree RSS budget, admitted workers under the tree budget, worker subtree peak, per-child retention cap.
- default whole-tree RSS budget
- admitted workers under the tree budget
- worker subtree peak
- per-child retention cap

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 12 |
| Active scenarios | 12 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>
