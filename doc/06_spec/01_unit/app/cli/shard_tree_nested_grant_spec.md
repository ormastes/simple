# Shard Tree Nested Grant Specification

> Tests covering grant handed to a pool child at spawn, nested pool budget, fresh cache: no measured worker peak.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 16 | 16 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Shard Tree Nested Grant Specification

## Scenarios

### grant handed to a pool child at spawn

#### is named by one env key

<details>
<summary>Executable SSpec</summary>

Runnable source: 1 line folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
expect(SHARD_TREE_GRANT_ENV_V1).to_equal("SIMPLE_SHARD_TREE_GRANT_KIB")
```

</details>

#### is the child's admission price, not the parent's whole budget

<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# 6 GiB tree, 1.7 GiB coordinator -> 4.3 GiB for workers; first child at 2 GiB.
val w = 6 * GIB - 1782579
expect(shard_child_tree_grant_kib_v1(w, 2 * GIB, [])).to_equal(2 * GIB)
```

</details>

<details>
<summary>Advanced: never hands out more than the parent's room beside its live children</summary>

#### never hands out more than the parent's room beside its live children

<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val w = 6 * GIB - 1782579
# one live child already priced at 2 GiB: the second child's grant fits the rest.
val g2 = shard_child_tree_grant_kib_v1(w, 2 * GIB, [0])
expect(g2).to_equal(2 * GIB)
expect(2 * GIB + g2 <= w).to_be_true()
# a live child grown past its price shrinks the next grant.
val g3 = shard_child_tree_grant_kib_v1(w, 2 * GIB, [3 * GIB])
expect(g3).to_equal(w - 3 * GIB)
```

</details>


</details>

#### stays positive when the parent is full, so the child's own floor runs one worker

<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
expect(shard_child_tree_grant_kib_v1(0, 2 * GIB, [])).to_equal(1)
expect(shard_child_tree_grant_kib_v1(1 * GIB, 2 * GIB, [3 * GIB])).to_equal(1)
```

</details>

#### is absent when the parent has no tree bound

<details>
<summary>Executable SSpec</summary>

Runnable source: 1 line folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
expect(shard_child_tree_grant_kib_v1(-1, 2 * GIB, [])).to_equal(-1)
```

</details>

#### sums to at most the parent's worker budget over N admitted children

<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val w = 6 * GIB - 1 * GIB
var live: [i64] = []
var total: i64 = 0
var n: i64 = 0
while n < 4:
    val g = shard_child_tree_grant_kib_v1(w, 1 * GIB, live)
    total = total + g
    live = live.push(0)
    n = n + 1
expect(total <= w).to_be_true()
expect(total).to_equal(4 * GIB)
```

</details>

### nested pool budget

#### admits against its parent's grant, not a fresh 6 GiB

<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# grant 2 GiB, the nested coordinator itself at 512 MiB
expect(nested_worker_budget(0, 2 * GIB, 524288)).to_equal(2 * GIB - 524288)
```

</details>

#### keeps the default when no grant was passed

<details>
<summary>Executable SSpec</summary>

Runnable source: 1 line folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
expect(nested_worker_budget(0, 0, 524288)).to_equal(6 * GIB - 524288)
```

</details>

#### takes the tighter of an explicit budget and the grant

<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
expect(shard_tree_granted_budget_kib_v1(50 * GIB, 3 * GIB)).to_equal(3 * GIB)
expect(shard_tree_granted_budget_kib_v1(2 * GIB, 3 * GIB)).to_equal(2 * GIB)
expect(shard_tree_granted_budget_kib_v1(50 * GIB, 0)).to_equal(50 * GIB)
```

</details>

#### serialises, never zero, when the grant is smaller than the nested coordinator

<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val w = nested_worker_budget(0, 1, 524288)
expect(w).to_equal(0)
expect(shard_pool_admitted_peer_count_v1(4, 4, -1, 0, w, 1 * GIB)).to_equal(1)
```

</details>

### fresh cache: no measured worker peak

#### admits one worker under the default budget until a peak is measured

<details>
<summary>Executable SSpec</summary>

Runnable source: 1 line folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
expect(shard_pool_unmeasured_window_v1(4, 0, 0, 0, true)).to_equal(1)
```

</details>

#### widens to the window once a worker completed or a peak was recorded

<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
expect(shard_pool_unmeasured_window_v1(4, 0, 3 * GIB, 0, true)).to_equal(4)
expect(shard_pool_unmeasured_window_v1(4, 3 * GIB, 0, 0, true)).to_equal(4)
```

</details>

#### leaves an explicit budget, enforced cap or worker override as before

<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
expect(shard_pool_unmeasured_window_v1(4, 0, 0, 0, false)).to_equal(4)
expect(shard_pool_unmeasured_window_v1(4, 0, 0, 2 * GIB, true)).to_equal(4)
```

</details>

#### never returns zero

<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
expect(shard_pool_unmeasured_window_v1(0, 0, 0, 0, true)).to_equal(1)
expect(shard_pool_unmeasured_window_v1(0, 0, 0, 0, false)).to_equal(1)
```

</details>

#### admits one where a small static price would have admitted four

<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# static 512 MiB, unmeasured: priced at 1 GiB, four fit 5 GiB of room
val w = 5 * GIB
val est = shard_pool_live_estimate_kib_v1(524288, 0, 0, 0, 0,
    shard_pool_estimate_budget_cap_kib_v1(-1, w))
val window = shard_pool_unmeasured_window_v1(4, 0, 0, 0, true)
expect(shard_pool_admitted_peer_count_v1(4, 4, -1, 0, w, est)).to_equal(4)
expect(shard_pool_admitted_peer_count_v1(4, window, -1, 0, w, est)).to_equal(1)
```

</details>

#### admits as before once a peak is measured (warm cache)

<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val w = 5 * GIB
val est = shard_pool_live_estimate_kib_v1(524288, 1 * GIB, 0, 0, 0,
    shard_pool_estimate_budget_cap_kib_v1(-1, w))
val window = shard_pool_unmeasured_window_v1(4, 1 * GIB, 0, 0, true)
expect(shard_pool_admitted_peer_count_v1(4, window, -1, 0, w, est)).to_equal(4)
```

</details>

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Source | `test/01_unit/app/cli/shard_tree_nested_grant_spec.spl` |
| Updated | 2026-12-18 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

Tests covering grant handed to a pool child at spawn, nested pool budget, fresh cache: no measured worker peak.
- grant handed to a pool child at spawn
- nested pool budget
- fresh cache: no measured worker peak

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 16 |
| Active scenarios | 16 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>
