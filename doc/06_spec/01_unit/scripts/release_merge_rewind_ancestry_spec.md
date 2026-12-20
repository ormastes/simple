# Release Merge Rewind Ancestry Specification

> Tests covering rewind check on an automatic release merge.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 1 | 1 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Release Merge Rewind Ancestry Specification

## Scenarios

### rewind check on an automatic release merge

#### accepts paths automatically replaced by an incoming release commit

<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val (out, err, code) = process_run_bounded("sh",
    ["scripts/check/check-no-stale-snapshot-rewind.shs", "--selftest-merge-ancestry"],
    30000, 64000)
expect(code).to_equal(0)
expect(out).to_contain("PASS automatic merge replacement")
```

</details>

## At a Glance

| Field | Value |
|-------|-------|
| Category | Other |
| Status | Active |
| Source | `test/01_unit/scripts/release_merge_rewind_ancestry_spec.spl` |
| Updated | 2026-12-12 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

Tests covering rewind check on an automatic release merge.
- rewind check on an automatic release merge

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 1 |
| Active scenarios | 1 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>
