# registry_local_publication_spec

> Linux filesystem qualification is pending an admitted runtime. Hosted publication also requires an independently approved HTTPS origin. This scenario inventory is not an execution receipt.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 6 | 6 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# registry_local_publication_spec

Linux filesystem qualification is pending an admitted runtime. Hosted publication also requires an independently approved HTTPS origin. This scenario inventory is not an execution receipt.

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
| Updated | 2026-12-03 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

Linux filesystem qualification is pending an admitted runtime. Hosted publication also requires an independently approved HTTPS origin. This scenario inventory is not an execution receipt.

## Examples

Run the focused scenario file with the admitted Linux FullCLI and `--mode=interpreter --assert-ran`.

**Requirements:** N/A
**Plan:** doc/03_plan/agent_tasks/simple_registry_package_distribution.md
**Design:** doc/05_design/infra/registry_local_publication_v1.md
**Research:** N/A

## Scenarios

### protected local registry publication

#### requires distinct nonempty retained root identities when forming operator approval

- Prepare signed metadata and separate local root directories
- Form approval only for two distinct retained identities


<details>
<summary>Executable SSpec</summary>

Runnable source: 23 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Prepare signed metadata and separate local root directories")
val roots = _local_fixture_roots().unwrap()
val fixture = _publication_fixture()
val now = fixture.approval.signing_scope.now_unix_seconds
val window = PackageLocalPublicationWindowV1(not_before_unix_seconds: now, expires_unix_seconds: now + 60)
val empty = PackageRegistryPublicationStateV1.Uninitialized
val plan = _publication_plan(fixture, empty)
var public_owner = retained_directory_open_trusted_v1(roots.public_root).unwrap()
var private_owner = retained_directory_open_trusted_v1(roots.private_root).unwrap()
val public_identity = public_owner.stage_identity_v1().unwrap()
val private_identity = private_owner.stage_identity_v1().unwrap()
expect(public_owner.close()).to_be(true)
expect(private_owner.close()).to_be(true)
step("Form approval only for two distinct retained identities")
expect(package_local_publication_approval_bytes_v1(roots, window, fixture.approval, empty,
    public_identity, private_identity, plan.immutable_set_sha256).is_ok()).to_be(true)
expect(package_local_publication_approval_bytes_v1(roots, window, fixture.approval, empty,
    public_identity, public_identity, plan.immutable_set_sha256).unwrap_err()).to_equal("local_root_identities_invalid_or_equal")
expect(package_local_publication_approval_bytes_v1(roots, window, fixture.approval, empty,
    [], private_identity, plan.immutable_set_sha256).unwrap_err()).to_equal("local_root_identities_invalid_or_equal")
expect(package_local_publication_approval_bytes_v1(roots, window, fixture.approval, empty,
    public_identity, [], plan.immutable_set_sha256).unwrap_err()).to_equal("local_root_identities_invalid_or_equal")
expect(file_exists(roots.public_root + "/snapshot.sdn")).to_be(false)
```

</details>

#### binds hosted readback to the approved writer and rejects a local-only receipt before writes

- Prepare signed metadata and an existing local-only approval
- Bind an explicit HTTPS endpoint and separate hosting mode to the same reviewed metadata
   - Expected: _publication_hash(pure_hosted) == _publication_hash(pure_local) is false
   - Expected: _publication_hash(changed_bytes) == _publication_hash(pure_hosted) is false
   - Expected: _publication_hash(changed_timeout) == _publication_hash(pure_hosted) is false
- Refuse the hosted operation with the local-only approval before any publication write
   - Expected: result.unwrap_err() equals `local_operator_approval_binding_mismatch`
   - Expected: file_exists(roots.public_root + "/snapshot.sdn") is false
   - Expected: file_exists(roots.private_root + "/receipts/" + fixture.unsigned.snapshot.sha256 + ".sdn") is false
   - Expected: file_exists(roots.public_root + "/" + put.object.relative_path) is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 38 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Prepare signed metadata and an existing local-only approval")
val roots = _local_fixture_roots().unwrap()
val fixture = _publication_fixture()
val scope = fixture.approval.signing_scope
val window = PackageLocalPublicationWindowV1(not_before_unix_seconds: scope.now_unix_seconds,
    expires_unix_seconds: scope.now_unix_seconds + 600)
val current = PackageRegistryPublicationStateV1.Uninitialized
val plan = _publication_plan(fixture, current)
val local_approval = _fixture_approval(roots, window, fixture, current).unwrap()
step("Bind an explicit HTTPS endpoint and separate hosting mode to the same reviewed metadata")
val base = PackageRegistryBinding(registry: scope.registry,
    metadata: bounded_http_target_v1("https://127.0.0.1:65535/metadata", "127.0.0.1", false).unwrap(),
    snapshot_signature_route: PackageSnapshotSignatureRoute.ContentAddressed,
    snapshot_key: scope.snapshot_public_key, release_shard_key: scope.release_shard_public_key)
val configuration = PackageHostedLocalReadbackV1(binding: base, timeout_ms: 5000)
val pure_local = package_local_publication_approval_bytes_v1(roots, window, local_approval, current,
    [1u8], [2u8], plan.immutable_set_sha256).unwrap()
val pure_hosted = package_hosted_local_publication_approval_bytes_v1(roots, window, local_approval, current,
    [1u8], [2u8], plan.immutable_set_sha256, configuration).unwrap()
expect(_publication_hash(pure_hosted) == _publication_hash(pure_local)).to_equal(false)
val changed = PackageRegistryBinding(registry: scope.registry,
    metadata: bounded_http_target_v1("https://127.0.0.1:65535/other", "127.0.0.1", false).unwrap(),
    snapshot_signature_route: PackageSnapshotSignatureRoute.ContentAddressed,
    snapshot_key: scope.snapshot_public_key, release_shard_key: scope.release_shard_public_key)
val changed_bytes = package_hosted_local_publication_approval_bytes_v1(roots, window, local_approval, current,
    [1u8], [2u8], plan.immutable_set_sha256, PackageHostedLocalReadbackV1(binding: changed, timeout_ms: 5000)).unwrap()
expect(_publication_hash(changed_bytes) == _publication_hash(pure_hosted)).to_equal(false)
val changed_timeout = package_hosted_local_publication_approval_bytes_v1(roots, window, local_approval, current,
    [1u8], [2u8], plan.immutable_set_sha256, PackageHostedLocalReadbackV1(binding: base, timeout_ms: 1000)).unwrap()
expect(_publication_hash(changed_timeout) == _publication_hash(pure_hosted)).to_equal(false)
step("Refuse the hosted operation with the local-only approval before any publication write")
val result = publish_package_snapshot_locally_hosted_v1(roots, window, fixture.unsigned, fixture.signed,
    local_approval, current, configuration)
expect(result.unwrap_err()).to_equal("local_operator_approval_binding_mismatch")
expect(file_exists(roots.public_root + "/snapshot.sdn")).to_equal(false)
expect(file_exists(roots.private_root + "/receipts/" + fixture.unsigned.snapshot.sha256 + ".sdn")).to_equal(false)
for put in plan.immutable_puts:
    expect(file_exists(roots.public_root + "/" + put.object.relative_path)).to_equal(false)
```

</details>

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

#### refuses expired and not-yet-valid private approvals before publishing any bytes

- Prepare signed metadata and a protected empty publication directory
- Provision exact private receipts for the expired and future windows
   - Expected: _publication_hash(expired_bytes) equals `expired_approval.approval_receipt_sha256`
   - Expected: _publication_hash(future_bytes) equals `future_approval.approval_receipt_sha256`
   - Expected: expired_approval.approval_receipt_sha256 == future_approval.approval_receipt_sha256 is false
- Reject each timed approval while retaining the exact receipts and empty publication
   - Expected: expired_result.unwrap_err() equals `local_operator_approval_expired_or_clock_invalid`
   - Expected: future_result.unwrap_err() equals `local_operator_approval_expired_or_clock_invalid`
   - Expected: file_read_under_root_bytes(roots.private_root, expired_receipt, 1048576).unwrap() equals `expired_bytes`
   - Expected: file_read_under_root_bytes(roots.private_root, future_receipt, 1048576).unwrap() equals `future_bytes`
   - Expected: file_exists(roots.public_root + "/snapshot.sdn") is false
   - Expected: file_exists(roots.private_root + "/receipts/" + fixture.unsigned.snapshot.sha256 + ".sdn") is false
   - Expected: file_exists(roots.public_root + "/" + put.object.relative_path) is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 29 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Prepare signed metadata and a protected empty publication directory")
val roots = _local_fixture_roots().unwrap()
val fixture = _publication_fixture()
val now = fixture.approval.signing_scope.now_unix_seconds
val empty = PackageRegistryPublicationStateV1.Uninitialized
val plan = _publication_plan(fixture, empty)
val expired = PackageLocalPublicationWindowV1(not_before_unix_seconds: now - 120, expires_unix_seconds: now - 60)
val future = PackageLocalPublicationWindowV1(not_before_unix_seconds: now + 3600, expires_unix_seconds: now + 7200)
step("Provision exact private receipts for the expired and future windows")
val expired_approval = _fixture_approval(roots, expired, fixture, empty).unwrap()
val future_approval = _fixture_approval(roots, future, fixture, empty).unwrap()
val expired_receipt = "approvals/" + expired_approval.approval_receipt_sha256 + ".sdn"
val future_receipt = "approvals/" + future_approval.approval_receipt_sha256 + ".sdn"
val expired_bytes = file_read_under_root_bytes(roots.private_root, expired_receipt, 1048576).unwrap()
val future_bytes = file_read_under_root_bytes(roots.private_root, future_receipt, 1048576).unwrap()
expect(_publication_hash(expired_bytes)).to_equal(expired_approval.approval_receipt_sha256)
expect(_publication_hash(future_bytes)).to_equal(future_approval.approval_receipt_sha256)
expect(expired_approval.approval_receipt_sha256 == future_approval.approval_receipt_sha256).to_equal(false)
step("Reject each timed approval while retaining the exact receipts and empty publication")
val expired_result = publish_package_snapshot_locally_v1(roots, expired, fixture.unsigned, fixture.signed, expired_approval, empty)
expect(expired_result.unwrap_err()).to_equal("local_operator_approval_expired_or_clock_invalid")
val future_result = publish_package_snapshot_locally_v1(roots, future, fixture.unsigned, fixture.signed, future_approval, empty)
expect(future_result.unwrap_err()).to_equal("local_operator_approval_expired_or_clock_invalid")
expect(file_read_under_root_bytes(roots.private_root, expired_receipt, 1048576).unwrap()).to_equal(expired_bytes)
expect(file_read_under_root_bytes(roots.private_root, future_receipt, 1048576).unwrap()).to_equal(future_bytes)
expect(file_exists(roots.public_root + "/snapshot.sdn")).to_equal(false)
expect(file_exists(roots.private_root + "/receipts/" + fixture.unsigned.snapshot.sha256 + ".sdn")).to_equal(false)
for put in plan.immutable_puts:
    expect(file_exists(roots.public_root + "/" + put.object.relative_path)).to_equal(false)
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
| Total scenarios | 6 |
| Active scenarios | 6 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


## Related Documentation

- **Plan:** `doc/03_plan/agent_tasks/simple_registry_package_distribution.md`
- **Design:** `doc/05_design/infra/registry_local_publication_v1.md`


</details>
