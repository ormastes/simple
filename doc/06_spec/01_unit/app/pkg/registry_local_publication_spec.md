# registry_local_publication_spec

> Linux filesystem qualification is pending an admitted runtime. This scenario inventory is not an execution receipt.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 3 | 3 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# registry_local_publication_spec

Linux filesystem qualification is pending an admitted runtime. This scenario inventory is not an execution receipt.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Requirements | N/A |
| Plan | doc/03_plan/agent_tasks/simple_registry_package_distribution.md |
| Design | doc/05_design/infra/registry_local_publication_v1.md |
| Research | N/A |
| Source | `test/01_unit/app/pkg/registry_local_publication_spec.spl` |
| Updated | 2026-12-02 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

Linux filesystem qualification is pending an admitted runtime. This scenario inventory is not an execution receipt.

## Examples

Run the focused scenario file with the admitted Linux FullCLI and `--mode=interpreter --assert-ran`.

**Requirements:** N/A
**Plan:** doc/03_plan/agent_tasks/simple_registry_package_distribution.md
**Design:** doc/05_design/infra/registry_local_publication_v1.md
**Research:** N/A

## Scenarios

### protected local registry publication

#### rejects a publication or state root directly beneath the filesystem root

- Prepare a signed fixture and a bounded publication window
- Reject roots directly under the filesystem root
   - Expected: result.unwrap_err() equals `local_root_path_invalid`


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Prepare a signed fixture and a bounded publication window")
val fixture = _publication_fixture()
val now = fixture.approval.signing_scope.now_unix_seconds
val window = PackageLocalPublicationWindowV1(not_before_unix_seconds: now, expires_unix_seconds: now + 60)
val empty = PackageRegistryPublicationStateV1.Uninitialized
step("Reject roots directly under the filesystem root")
for roots in [PackageLocalPublicationRootsV1(public_root: "/registry", private_root: "/srv/state"),
        PackageLocalPublicationRootsV1(public_root: "/srv/registry", private_root: "/registry-state")]:
    val result = publish_package_snapshot_locally_v1(roots, window, fixture.unsigned, fixture.signed, fixture.approval, empty)
    expect(result.unwrap_err()).to_equal("local_root_path_invalid")
```

</details>

#### requires private approval, refuses a held lock or stale base, then activates and replays exact bytes

- Prepare a signed fixture and a bounded publication window
- Create a private approval and hold the publication lock
- Activate the approved snapshot and verify its exact bytes
   - Expected: recorded equals `fixture.unsigned.snapshot.bytes`
- Replay the identical approval without replacing the snapshot
   - Expected: value.snapshot_sha256 equals `head.snapshot_sha256`
   - Expected: file_read_under_root_bytes(roots.public_root, "snapshot.sdn", 1048576).unwrap() equals `recorded`
- Refuse an altered immutable signature without changing the active snapshot
   - Expected: file_read_under_root_bytes(roots.public_root, "snapshot.sdn", 1048576).unwrap() equals `recorded`


<details>
<summary>Executable SSpec</summary>

Runnable source: 35 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val roots = _local_fixture_roots().unwrap()
step("Prepare a signed fixture and a bounded publication window")
val fixture = _publication_fixture()
val now = fixture.approval.signing_scope.now_unix_seconds
val window = PackageLocalPublicationWindowV1(not_before_unix_seconds: now, expires_unix_seconds: now + 60)
val empty = PackageRegistryPublicationStateV1.Uninitialized
expect(publish_package_snapshot_locally_v1(roots, window, fixture.unsigned, fixture.signed, fixture.approval, empty).is_err()).to_be(true)
step("Create a private approval and hold the publication lock")
val approval = _fixture_approval(roots, window, fixture, empty).unwrap()
val blocked = file_lock(roots.public_root + "/.publication.lock", 0)
expect(blocked >= 0).to_be(true)
val busy = publish_package_snapshot_locally_v1(roots, window, fixture.unsigned, fixture.signed, approval, empty)
expect(file_unlock(blocked)).to_be(true)
expect(busy.is_err()).to_be(true)
step("Activate the approved snapshot and verify its exact bytes")
val applied = publish_package_snapshot_locally_v1(roots, window, fixture.unsigned, fixture.signed, approval, empty).unwrap()
val head = match applied:
    case PackageLocalPublicationOutcomeV1.Activated(value): value
    case _: panic("approved first generation did not activate")
val recorded = file_read_under_root_bytes(roots.public_root, "snapshot.sdn", 1048576).unwrap()
expect(recorded).to_equal(fixture.unsigned.snapshot.bytes)
expect(publish_package_snapshot_locally_v1(roots, window, fixture.unsigned, fixture.signed, approval, empty).is_err()).to_be(true)
step("Replay the identical approval without replacing the snapshot")
val current = PackageRegistryPublicationStateV1.Published(head)
val repeat_approval = _fixture_approval(roots, window, fixture, current).unwrap()
match publish_package_snapshot_locally_v1(roots, window, fixture.unsigned, fixture.signed, repeat_approval, current).unwrap():
    case PackageLocalPublicationOutcomeV1.AlreadyCurrent(value):
        expect(value.snapshot_sha256).to_equal(head.snapshot_sha256)
    case _: panic("exact approved repeat attempted to activate")
expect(file_read_under_root_bytes(roots.public_root, "snapshot.sdn", 1048576).unwrap()).to_equal(recorded)
step("Refuse an altered immutable signature without changing the active snapshot")
val object = "objects/sha256/" + head.snapshot_sha256 + ".ed25519"
expect(file_write_bytes_under_root(roots.public_root, object, [0u8])).to_be(true)
expect(publish_package_snapshot_locally_v1(roots, window, fixture.unsigned, fixture.signed, repeat_approval, current).is_err()).to_be(true)
expect(file_read_under_root_bytes(roots.public_root, "snapshot.sdn", 1048576).unwrap()).to_equal(recorded)
```

</details>

#### activates a second generation and refuses a competing approval before writing its objects

- Activate and verify the initial generation
   - Expected: first_head.generation equals `1`
- Prepare competing approvals against the initial generation
- Activate the second generation and verify the retained objects
   - Expected: second_head.generation equals `2`
   - Expected: second_head.snapshot_sha256 equals `second.unsigned.snapshot.sha256`
   - Expected: file_read_under_root_bytes(roots.public_root, "snapshot.sdn", 1048576).unwrap() equals `second.unsigned.snapshot.bytes`
   - Expected: published equals `put.object.bytes`
- Reject the stale contender before publishing any of its objects
   - Expected: stale.unwrap_err() equals `local_current_snapshot_corrupt_or_stale`
   - Expected: file_read_under_root_bytes(roots.public_root, "snapshot.sdn", 1048576).unwrap() equals `second.unsigned.snapshot.bytes`


<details>
<summary>Executable SSpec</summary>

Runnable source: 50 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val roots = _local_fixture_roots().unwrap()
step("Activate and verify the initial generation")
val first = _publication_fixture()
val now = first.approval.signing_scope.now_unix_seconds
val window = PackageLocalPublicationWindowV1(not_before_unix_seconds: now, expires_unix_seconds: now + 600)
val empty = PackageRegistryPublicationStateV1.Uninitialized
val first_plan = _publication_plan(first, empty)
val first_approval = _fixture_approval(roots, window, first, empty).unwrap()
val first_result = publish_package_snapshot_locally_v1(roots, window, first.unsigned, first.signed, first_approval, empty).unwrap()
val first_head = match first_result:
    case PackageLocalPublicationOutcomeV1.Activated(value): value
    case _: panic("approved first generation did not activate")
expect(first_head.generation).to_equal(1)

step("Prepare competing approvals against the initial generation")
val base = PackageRegistryPublicationStateV1.Published(first_head)
val second = _publication_fixture(2)
val contender = _publication_fixture(2, "https://mirror.example/releases/greeting.spk")
val second_plan = _publication_plan(second, base)
val contender_plan = _publication_plan(contender, base)
val second_approval = _fixture_approval(roots, window, second, base).unwrap()
val contender_approval = _fixture_approval(roots, window, contender, base).unwrap()
step("Activate the second generation and verify the retained objects")
val second_result = publish_package_snapshot_locally_v1(roots, window, second.unsigned, second.signed, second_approval, base).unwrap()
val second_head = match second_result:
    case PackageLocalPublicationOutcomeV1.Activated(value): value
    case _: panic("approved second generation did not activate")
expect(second_head.generation).to_equal(2)
expect(second_head.snapshot_sha256).to_equal(second.unsigned.snapshot.sha256)
expect(file_read_under_root_bytes(roots.public_root, "snapshot.sdn", 1048576).unwrap()).to_equal(second.unsigned.snapshot.bytes)

var active_paths: [text] = []
for plan in [first_plan, second_plan]:
    for put in plan.immutable_puts:
        val published = file_read_under_root_bytes(roots.public_root, put.object.relative_path, 1048576).unwrap()
        expect(published).to_equal(put.object.bytes)
        active_paths.push(put.object.relative_path)
var contender_only_paths: [text] = []
for put in contender_plan.immutable_puts:
    if not active_paths.contains(put.object.relative_path):
        contender_only_paths.push(put.object.relative_path)
expect(contender_only_paths.len()).to_be_greater_than(0)

step("Reject the stale contender before publishing any of its objects")
val stale = publish_package_snapshot_locally_v1(roots, window, contender.unsigned, contender.signed, contender_approval, base)
expect(stale.unwrap_err()).to_equal("local_current_snapshot_corrupt_or_stale")
for path in contender_only_paths:
    expect(file_exists(roots.public_root + "/" + path)).to_be(false)
expect(file_exists(roots.private_root + "/receipts/" + contender.unsigned.snapshot.sha256 + ".sdn")).to_be(false)
expect(file_read_under_root_bytes(roots.public_root, "snapshot.sdn", 1048576).unwrap()).to_equal(second.unsigned.snapshot.bytes)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 3 |
| Active scenarios | 3 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


## Related Documentation

- **Plan:** `doc/03_plan/agent_tasks/simple_registry_package_distribution.md`
- **Design:** `doc/05_design/infra/registry_local_publication_v1.md`


</details>
