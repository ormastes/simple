# Worker Hir Owner Tree Grant Specification

> Tests covering grant handed to an HIR owner.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 3 | 3 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Worker Hir Owner Tree Grant Specification

## Scenarios

### grant handed to an HIR owner

#### rides in the owner's profile environment exactly once, replacing an inherited one

<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val base = [ProcessObservationEnvironmentV4(key: "PATH", value: "/bin"),
    ProcessObservationEnvironmentV4(key: SHARD_TREE_GRANT_ENV_V1, value: "9999")]
expect(grant_values(worker_hir_owner_environment_v1(base, "0/4@0", 1073741824, 2 * GIB))).to_equal(["{2 * GIB}"])
```

</details>

#### keeps the inherited environment when no grant is given

<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val base = [ProcessObservationEnvironmentV4(key: SHARD_TREE_GRANT_ENV_V1, value: "9999")]
expect(grant_values(worker_hir_owner_environment_v1(base, "0/4@0", 1073741824, -1))).to_equal(["9999"])
```

</details>

#### is a key the HIR worker profile admits

<details>
<summary>Executable SSpec</summary>

Runnable source: 1 line folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
expect(worker_hir_environment_key_admitted_v1(SHARD_TREE_GRANT_ENV_V1)).to_equal(true)
```

</details>

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Source | `test/01_unit/app/cli/worker_hir_owner_tree_grant_spec.spl` |
| Updated | 2026-12-18 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

Tests covering grant handed to an HIR owner.
- grant handed to an HIR owner

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 3 |
| Active scenarios | 3 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>
