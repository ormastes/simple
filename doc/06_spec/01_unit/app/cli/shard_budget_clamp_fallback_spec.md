# Shard Budget Clamp Fallback Specification

> Tests covering per-worker estimate clamps to the available budget, no-verdict MIR shard fallback is bounded and loud.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 7 | 7 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Shard Budget Clamp Fallback Specification

## Scenarios

### per-worker estimate clamps to the available budget

#### admits at least one worker when the unmeasured estimate exceeds the budget

<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val raw = shard_commit_unmeasured_estimate_kib_v1(STATIC_26G, 0)
val est = shard_worker_estimate_clamped_kib_v1(raw, FREE_KIB - RESERVE_KIB)
expect(shard_pool_workers_v1(FREE_KIB - RESERVE_KIB, est) >= 1).to_equal(true)
```

</details>

#### prices from the measured previous-run peak, not the static default

<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# build_tr.log: [mir-shard] measured worker peak commit=7364284 kB.
val est = shard_commit_unmeasured_estimate_kib_v1(STATIC_26G, 7364284)
expect(est).to_equal(9205355)
# 2 workers fit the 49 GB fake host without any SIMPLE_*_SHARD_WORKER_KB.
expect(shard_pool_workers_v1(FREE_KIB - RESERVE_KIB, est)).to_equal(2)
# Live observation in the run still raises it.
expect(shard_commit_estimate_kib_v1(est, 11000000)).to_equal(11000000)
```

</details>

#### keeps an estimate that already fits

<details>
<summary>Executable SSpec</summary>

Runnable source: 1 line folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
expect(shard_worker_estimate_clamped_kib_v1(8000000, 23834176)).to_equal(8000000)
```

</details>

#### leaves the estimate alone when the budget is unknown

<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
expect(shard_worker_estimate_clamped_kib_v1(54525952, -1)).to_equal(54525952)
expect(shard_worker_estimate_clamped_kib_v1(54525952, 0)).to_equal(54525952)
```

</details>

### no-verdict MIR shard fallback is bounded and loud

#### retries with one worker before anything else

<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
expect(native_mir_shard_fallback_action_v1(4, false, false)).to_equal("retry-serial")
expect(native_mir_shard_fallback_action_v1(2, false, true)).to_equal("retry-serial")
```

</details>

#### refuses the unsharded in-process lowering by default

<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
expect(native_mir_shard_fallback_action_v1(1, false, false)).to_equal("refuse")
expect(native_mir_shard_fallback_action_v1(4, true, false)).to_equal("refuse")
```

</details>

#### allows the in-process lowering only on explicit opt-in

<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
expect(native_mir_shard_fallback_action_v1(1, false, true)).to_equal("inprocess")
expect(native_mir_shard_fallback_action_v1(4, true, true)).to_equal("inprocess")
```

</details>

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Source | `test/01_unit/app/cli/shard_budget_clamp_fallback_spec.spl` |
| Updated | 2026-12-18 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

Tests covering per-worker estimate clamps to the available budget, no-verdict MIR shard fallback is bounded and loud.
- per-worker estimate clamps to the available budget
- no-verdict MIR shard fallback is bounded and loud

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 7 |
| Active scenarios | 7 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>
