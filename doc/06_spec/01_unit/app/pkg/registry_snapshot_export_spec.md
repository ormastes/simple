# Registry Snapshot Export Specification

> Tests covering deterministic unsigned registry snapshot export.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 9 | 9 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Registry Snapshot Export Specification

## Scenarios

### deterministic unsigned registry snapshot export

#### emits the same bytes and addresses independently of release and denial input order

<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val a = _export_test_one("@test/alpha")
val b = _export_test_one("@test/beta")
val deny_a = PackageInstallDenial(kind: "package", subject: "@test/alpha", version: None, reason: "quarantine")
val deny_b = PackageInstallDenial(kind: "publisher", subject: "other-publisher", version: None, reason: "suspended")
val first = _export_test_plan(_export_test_input([a, b], [deny_a, deny_b]))
val second = _export_test_plan(_export_test_input([b, a], [deny_b, deny_a]))
expect(first.snapshot.bytes).to_equal(second.snapshot.bytes)
expect(first.denial_content_sha256).to_equal(second.denial_content_sha256)
expect(first.objects.len()).to_equal(second.objects.len())
for index in 0..first.objects.len():
    expect(first.objects[index].relative_path).to_equal(second.objects[index].relative_path)
    expect(first.objects[index].bytes).to_equal(second.objects[index].bytes)
    val digest = _export_test_digest(first.objects[index].bytes)
    expect(first.objects[index].sha256).to_equal(digest)
    expect(first.objects[index].relative_path).to_equal("objects/sha256/" + digest + ".sdn")
```

</details>

#### reuses client field and policy checks but never emits an accepted signature

<details>
<summary>Executable SSpec</summary>

Runnable source: 49 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val release = _export_test_one("@test/alpha")
val input = _export_test_input([release], [])
val output = _export_test_plan(input)
val trust = _export_test_trust(input)
val snapshot = match _bind_package_snapshot(_export_test_record(output.snapshot), output.snapshot.sha256, trust):
    case Ok(value): value
    case Err(reason): panic("Snapshot field binding failed: " + reason)
val unsigned_refused = match verify_package_snapshot(output.snapshot.bytes, [], trust):
    case Ok(_): false
    case Err(_): true
expect(unsigned_refused).to_be(true)
expect(output.snapshot.relative_path).to_equal("snapshot.sdn")
expect(output.signing_requests.len()).to_equal(2)
val shard_request = output.signing_requests[0]
val snapshot_request = output.signing_requests[1]
expect(shard_request.role).to_equal(PackageSnapshotSigningRole.ReleaseShard)
expect(snapshot_request.role).to_equal(PackageSnapshotSigningRole.Snapshot)
expect(shard_request.expected_public_key).to_equal(input.release_shard_public_key)
expect(snapshot_request.expected_public_key).to_equal(input.snapshot_public_key)
expect(snapshot_request.object.bytes).to_equal(output.snapshot.bytes)
expect(snapshot_request.signature_path).to_equal("snapshot.ed25519")
expect(shard_request.signature_path).to_equal("objects/sha256/" + shard_request.object.sha256 + ".ed25519")
val name_hash = _export_test_digest(text_to_bytes_linear(release.sidecar.identity.name))
val shard_trust = match bind_package_snapshot_shard(snapshot,
        PackageShardRequest(shard: name_hash.substring(0, 2), minimum_generation: 1, previous_sha256: None)):
    case Ok(value): value
    case Err(reason): panic("Snapshot shard binding failed: " + reason)
val bound_release = match _bind_release_shard_reference(_export_test_record(shard_request.object),
        shard_request.object.sha256, shard_trust, release.sidecar.identity):
    case Ok(value): value
    case Err(reason): panic("Release shard field binding failed: " + reason)
val sidecar = match decode_package_release_sidecar(release.sidecar_bytes, release.sidecar):
    case Ok(value): value
    case Err(reason): panic("Release sidecar decode failed: " + reason)
val selection = PackageArchiveSelection(identity: release.sidecar.identity,
    sidecar_sha256: release.sidecar.sha256, artifact: sidecar.artifacts.candidates[0])
val endpoint = match package_release_archive_endpoint(bound_release, selection):
    case Ok(value): value
    case Err(reason): panic("Release location binding failed: " + reason)
expect(endpoint).to_equal(release.locations[0].https)
var policy_checked = false
for object in output.objects:
    if object.sha256 == snapshot.policy_sha256:
        val policy = match decode_package_registry_policy(object.bytes, snapshot):
            case Ok(value): value
            case Err(reason): panic("Policy field binding failed: " + reason)
        expect(policy.denials.len()).to_equal(0)
        policy_checked = true
expect(policy_checked).to_be(true)
```

</details>

#### rejects stale generations, policy rollback, invalid windows and missing or shared signer roles

<details>
<summary>Executable SSpec</summary>

Runnable source: 21 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
var input = _export_test_input([], [])
input.generation = 1
expect(_export_test_refused(input)).to_be(true)
input = _export_test_input([], [])
input.policy_revision = 1
expect(_export_test_refused(input)).to_be(true)
input = _export_test_input([], [])
input.issued_unix_seconds = 111
expect(_export_test_refused(input)).to_be(true)
input = _export_test_input([], [])
input.expires_unix_seconds = 110
expect(_export_test_refused(input)).to_be(true)
input = _export_test_input([], [])
input.snapshot_public_key = []
expect(_export_test_refused(input)).to_be(true)
input = _export_test_input([], [])
input.release_shard_public_key = input.snapshot_public_key
expect(_export_test_refused(input)).to_be(true)
input = _export_test_input([], [])
input.previous_denial_content_sha256 = None
expect(_export_test_refused(input)).to_be(true)
```

</details>

#### permits expiry renewal at one policy revision but refuses changed denial content until a higher revision

<details>
<summary>Executable SSpec</summary>

Runnable source: 19 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val denial = PackageInstallDenial(kind: "package", subject: "@test/alpha", version: None, reason: "quarantine")
val original = _export_test_plan(_export_test_input([], [denial]))
var renewal = _export_test_input([], [denial])
renewal.generation = 3
renewal.previous_generation = 2
renewal.previous_policy_revision = 3
renewal.previous_denial_content_sha256 = Some(original.denial_content_sha256)
renewal.issued_unix_seconds = 120
renewal.now_unix_seconds = 125
renewal.expires_unix_seconds = 300
val renewed = _export_test_plan(renewal)
expect(renewed.denial_content_sha256).to_equal(original.denial_content_sha256)
expect(renewed.snapshot.sha256 == original.snapshot.sha256).to_be(false)
renewal.denials = []
expect(_export_test_refused(renewal)).to_be(true)
renewal.policy_revision = 4
val changed = _export_test_plan(renewal)
expect(changed.denial_content_sha256).to_equal(_export_test_digest(text_to_bytes_linear("[]\n")))
expect(changed.denial_content_sha256 == original.denial_content_sha256).to_be(false)
```

</details>

#### rejects sidecar tampering, contradictory locations and duplicate release or variant bindings

<details>
<summary>Executable SSpec</summary>

Runnable source: 17 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val release = _export_test_one("@test/alpha")
var tampered = release
tampered.sidecar_bytes = text_to_bytes_linear("changed")
expect(_export_test_refused(_export_test_input([tampered], []))).to_be(true)
expect(_export_test_refused(_export_test_input([release, release], []))).to_be(true)
val digest = release.locations[0].sha256
val bad_length = PackageReviewedArtifactLocation(sha256: digest, length: 4095, https: release.locations[0].https)
val wrong = _export_test_release("@test/alpha", "1.0.0", [_export_test_artifact(digest)], [bad_length])
expect(_export_test_refused(_export_test_input([wrong], []))).to_be(true)
val http = PackageReviewedArtifactLocation(sha256: digest, length: 4096, https: "http://publisher.example/tool.spk")
val unsafe_location = _export_test_release("@test/alpha", "1.0.0", [_export_test_artifact(digest)], [http])
expect(_export_test_refused(_export_test_input([unsafe_location], []))).to_be(true)
val second_digest = "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb"
val conflicting = _export_test_release("@test/alpha", "1.0.0",
    [_export_test_artifact(digest), _export_test_artifact(second_digest)],
    [_export_test_location(digest), _export_test_location(second_digest)])
expect(_export_test_refused(_export_test_input([conflicting], []))).to_be(true)
```

</details>

#### rejects malformed, duplicated and version-ambiguous denial projections

<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val invalid_version = PackageInstallDenial(kind: "version", subject: "@test/alpha", version: Some("latest"), reason: "blocked")
expect(_export_test_refused(_export_test_input([], [invalid_version]))).to_be(true)
val duplicate = PackageInstallDenial(kind: "package", subject: "@test/alpha", version: None, reason: "blocked")
expect(_export_test_refused(_export_test_input([], [duplicate, duplicate]))).to_be(true)
val unknown = PackageInstallDenial(kind: "allow", subject: "@test/alpha", version: None, reason: "override")
expect(_export_test_refused(_export_test_input([], [unknown]))).to_be(true)
val scoped = PackageInstallDenial(kind: "package", subject: "@test/alpha", version: Some("1.0.0"), reason: "blocked")
expect(_export_test_refused(_export_test_input([], [scoped]))).to_be(true)
```

</details>

#### uses the same moderation record contract when exporting and decoding policy bytes

- Accept a package denial and distinct exact version denials in a byte-bound fixture
   - Expected: _policy_test_decode([_policy_test_denial(package), _policy_test_denial(first), _policy_test_denial(second)]).unwrap().denials.len() equals `3`
   - Expected: _export_test_refused(_export_test_input([], [package, first, second])) is false
- Refuse duplicate subjects without collapsing or changing approved reasons
   - Expected: _policy_test_decode([_policy_test_denial(package), _policy_test_denial(repeated)]).is_err() is true
   - Expected: _export_test_refused(_export_test_input([], [package, repeated])) is true
- Reject noncanonical package identities, missing reasons, and inexact versions at either boundary
   - Expected: _policy_test_decode([_policy_test_denial(invalid)]).is_err() is true
   - Expected: _export_test_refused(_export_test_input([], [invalid])) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 17 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Accept a package denial and distinct exact version denials in a byte-bound fixture")
val package = PackageInstallDenial(kind: "package", subject: "@test/alpha", version: None, reason: "review")
val first = PackageInstallDenial(kind: "version", subject: "@test/alpha", version: Some("1.0.0"), reason: "review")
val second = PackageInstallDenial(kind: "version", subject: "@test/alpha", version: Some("1.0.1"), reason: "review")
expect(_policy_test_decode([_policy_test_denial(package), _policy_test_denial(first), _policy_test_denial(second)]).unwrap().denials.len()).to_equal(3)
expect(_export_test_refused(_export_test_input([], [package, first, second]))).to_equal(false)
step("Refuse duplicate subjects without collapsing or changing approved reasons")
val repeated = PackageInstallDenial(kind: "package", subject: "@test/alpha", version: None, reason: "second review")
expect(_policy_test_decode([_policy_test_denial(package), _policy_test_denial(repeated)]).is_err()).to_equal(true)
expect(_export_test_refused(_export_test_input([], [package, repeated]))).to_equal(true)
step("Reject noncanonical package identities, missing reasons, and inexact versions at either boundary")
for invalid in [PackageInstallDenial(kind: "package", subject: "@Test/alpha", version: None, reason: "review"),
        PackageInstallDenial(kind: "publisher", subject: "publisher 42", version: None, reason: "review"),
        PackageInstallDenial(kind: "package", subject: "@test/alpha", version: None, reason: ""),
        PackageInstallDenial(kind: "version", subject: "@test/alpha", version: Some("latest"), reason: "review")]:
    expect(_policy_test_decode([_policy_test_denial(invalid)]).is_err()).to_equal(true)
    expect(_export_test_refused(_export_test_input([], [invalid]))).to_equal(true)
```

</details>

#### bounds release and denial counts before materializing metadata

<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
var input = _export_test_input([], [])
var releases: [PackageReviewedReleaseExport] = []
val release = _export_test_one("@test/alpha")
for index in 0..513:
    releases.push(release)
input.releases = releases
expect(_export_test_refused(input)).to_be(true)
input = _export_test_input([], [])
var denials: [PackageInstallDenial] = []
val denial = PackageInstallDenial(kind: "package", subject: "@test/alpha", version: None, reason: "blocked")
for index in 0..2049:
    denials.push(denial)
input.denials = denials
expect(_export_test_refused(input)).to_be(true)
```

</details>

#### refuses to export different publisher bindings across versions of a package

- Construct two different versions with the same stable publisher
   - Expected: export_unsigned_package_snapshot(_export_test_input([first, second], [])).is_ok() is true
- Refuse to generate signing requests for conflicting publisher bindings
- Allow different publishers for different package identities
   - Expected: export_unsigned_package_snapshot(_export_test_input([first, independent], [])).is_ok() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Construct two different versions with the same stable publisher")
val first = _export_test_one("@test/alpha")
val digest = "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb"
var second = _export_test_release("@test/alpha", "1.1.0", [_export_test_artifact(digest)], [_export_test_location(digest)])
expect(export_unsigned_package_snapshot(_export_test_input([first, second], [])).is_ok()).to_equal(true)
step("Refuse to generate signing requests for conflicting publisher bindings")
second.publisher_id = "test-publisher-2"
val mixed = export_unsigned_package_snapshot(_export_test_input([first, second], []))
match mixed:
    case Ok(_): panic("Conflicting export must fail")
    case Err(reason): expect(reason).to_equal("Snapshot export contains conflicting package publisher bindings")
step("Allow different publishers for different package identities")
var independent = _export_test_one("@test/beta")
independent.publisher_id = "test-publisher-2"
expect(export_unsigned_package_snapshot(_export_test_input([first, independent], [])).is_ok()).to_equal(true)
```

</details>

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Source | `test/01_unit/app/pkg/registry_snapshot_export_spec.spl` |
| Updated | 2026-12-02 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

Tests covering deterministic unsigned registry snapshot export.
- deterministic unsigned registry snapshot export

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 9 |
| Active scenarios | 9 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>
