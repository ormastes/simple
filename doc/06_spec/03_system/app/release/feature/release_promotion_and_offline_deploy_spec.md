# Release Union Promotion Gate & Offline Snapshot Failure Containment

> Verifies Gate 3 and Gate 5 release and air-gapped deployment guarantees: 1. Multi-target SDK promotion requires matching `simple-qualification-receipt/2` receipts for every required target with zero silent fallbacks, zero skipped mandatory scenarios, and Phase >= 3 producer provenance. 2. Offline registry snapshots fail closed on non-absolute paths, traversal components, missing directories, or missing `snapshot.sdn`, preserving any previously active generation untouched.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 2 | 2 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Release Union Promotion Gate & Offline Snapshot Failure Containment

Verifies Gate 3 and Gate 5 release and air-gapped deployment guarantees: 1. Multi-target SDK promotion requires matching `simple-qualification-receipt/2` receipts for every required target with zero silent fallbacks, zero skipped mandatory scenarios, and Phase >= 3 producer provenance. 2. Offline registry snapshots fail closed on non-absolute paths, traversal components, missing directories, or missing `snapshot.sdn`, preserving any previously active generation untouched.

## At a Glance

| Field | Value |
|-------|-------|
| Feature IDs | #PROD-002 |
| Category | Release Engineering & Package Operations |
| Status | Active |
| Requirements | doc/02_requirements/feature/simple_1_0_production_readiness.md |
| Plan | doc/03_plan/release/1.0.0/simple_1_0_production_readiness_2026-12-06.md |
| Design | doc/05_design/simple_1_0_production_readiness_design.md |
| Research | N/A |
| Source | `test/03_system/app/release/feature/release_promotion_and_offline_deploy_spec.spl` |
| Updated | 2026-12-06 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview
Verifies Gate 3 and Gate 5 release and air-gapped deployment guarantees:
1. Multi-target SDK promotion requires matching `simple-qualification-receipt/2`
   receipts for every required target with zero silent fallbacks, zero skipped
   mandatory scenarios, and Phase >= 3 producer provenance.
2. Offline registry snapshots fail closed on non-absolute paths, traversal
   components, missing directories, or missing `snapshot.sdn`, preserving any
   previously active generation untouched.

## Syntax
```simple
use app.release.qualification_receipt_v2.{evaluate_candidate_promotion_v2}
use app.pkg.registry_offline.{require_registry_snapshot_directory}
```

## Operator workflow
```bash
bin/simple test test/03_system/app/release/feature/release_promotion_and_offline_deploy_spec.spl
```

## Compatibility and limitations
Exercises offline snapshot admission and promotion union evaluation directly in
isolated temporary directories without mutating live user prefixes.

## Scenarios

### Release union promotion and offline upgrade failure containment

#### multi-target candidate promotion

#### admits a complete multi-target SDK candidate and rejects blocked or incomplete receipts

- Evaluate complete Linux x86-64 + ARM64 receipt union
   - Expected: pass_res.admitted is true
   - Expected: pass_res.qualified_targets.len() equals `2`
- Reject candidate when a required target receipt is blocked (executed=0)
   - Expected: block_res.admitted is false
   - Expected: block_res.missing_targets equals `["aarch64-unknown-linux-gnu"]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 24 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Evaluate complete Linux x86-64 + ARM64 receipt union")
val commit = "561151a99bb5"
val r_x64 = _sdk_receipt("x86_64-unknown-linux-gnu", commit)
val r_arm = _sdk_receipt("aarch64-unknown-linux-gnu", commit)
val pass_res = evaluate_candidate_promotion_v2(
    commit, "hosted_sdk",
    ["x86_64-unknown-linux-gnu", "aarch64-unknown-linux-gnu"],
    [r_x64, r_arm]
)
expect(pass_res.admitted).to_equal(true)
expect(pass_res.qualified_targets.len()).to_equal(2)

step("Reject candidate when a required target receipt is blocked (executed=0)")
var blocked = _sdk_receipt("aarch64-unknown-linux-gnu", commit)
blocked.outcome = "blocked"
blocked.executed = 0
blocked.passed = 0
val block_res = evaluate_candidate_promotion_v2(
    commit, "hosted_sdk",
    ["x86_64-unknown-linux-gnu", "aarch64-unknown-linux-gnu"],
    [r_x64, blocked]
)
expect(block_res.admitted).to_equal(false)
expect(block_res.missing_targets).to_equal(["aarch64-unknown-linux-gnu"])
```

</details>

#### offline frozen-lock upgrade failure containment

#### rejects invalid or incomplete offline snapshots while preserving active generation A

- Create an active generation A marker and an empty invalid snapshot B directory
- Reject relative and path-traversal offline snapshot roots fail-closed
   - Expected: require_registry_snapshot_directory("relative/snapshot").is_err() is true
   - Expected: require_registry_snapshot_directory("{base_dir}/../escape").is_err() is true
- Reject incomplete snapshot B missing snapshot.sdn
   - Expected: verified_dir.is_ok() is true
   - Expected: missing_snap.is_err() is true
- Confirm active generation A remains intact and launchable
   - Expected: read_file_text(gen_a_file) equals `active_version: "1.0.0-a"\n`


<details>
<summary>Executable SSpec</summary>

Runnable source: 26 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Create an active generation A marker and an empty invalid snapshot B directory")
val pid = getpid()
val base_dir = "/tmp/simple_offline_upgrade_probe_{pid}"
val gen_a_file = "{base_dir}/active_generation.sdn"
val snap_b_dir = "{base_dir}/snapshot_b"
dir_create(base_dir, true)
dir_create(snap_b_dir, true)
file_write(gen_a_file, "active_version: \"1.0.0-a\"\n")

step("Reject relative and path-traversal offline snapshot roots fail-closed")
expect(require_registry_snapshot_directory("relative/snapshot").is_err()).to_equal(true)
expect(require_registry_snapshot_directory("{base_dir}/../escape").is_err()).to_equal(true)

step("Reject incomplete snapshot B missing snapshot.sdn")
val verified_dir = require_registry_snapshot_directory(snap_b_dir)
expect(verified_dir.is_ok()).to_equal(true)
val missing_snap = read_offline_registry_snapshot(verified_dir.unwrap(), false)
expect(missing_snap.is_err()).to_equal(true)

step("Confirm active generation A remains intact and launchable")
expect(read_file_text(gen_a_file)).to_equal("active_version: \"1.0.0-a\"\n")

if file_exists(gen_a_file):
    file_delete(gen_a_file)
dir_remove(snap_b_dir, true)
dir_remove(base_dir, true)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 2 |
| Active scenarios | 2 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


## Related Documentation

- **Requirements:** `doc/02_requirements/feature/simple_1_0_production_readiness.md`
- **Plan:** `doc/03_plan/release/1.0.0/simple_1_0_production_readiness_2026-12-06.md`
- **Design:** `doc/05_design/simple_1_0_production_readiness_design.md`


</details>
