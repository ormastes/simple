# Release Merge Rewind Prevention Specification

> Tests covering rewind check on a manually resolved release merge.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 1 | 1 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Release Merge Rewind Prevention Specification

## Scenarios

### rewind check on a manually resolved release merge

#### rejects a merge resolution that discards two incoming contributions

<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val (out, err, code) = process_run_bounded("sh",
    ["scripts/check/check-no-stale-snapshot-rewind.shs", "--selftest-merge-ancestry"],
    30000, 64000)
expect(code).to_equal(0)
expect(out).to_contain("PASS manual merge rewind rejected")
```

</details>

## At a Glance

| Field | Value |
|-------|-------|
| Category | Other |
| Status | Active |
| Source | `test/01_unit/scripts/release_merge_rewind_prevention_spec.spl` |
| Updated | 2026-12-12 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

Tests covering rewind check on a manually resolved release merge.
- rewind check on a manually resolved release merge

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 1 |
| Active scenarios | 1 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>
