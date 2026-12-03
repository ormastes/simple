# Registry Release Admission Specification

> Tests covering protected release admission evidence preparation.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 16 | 16 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Registry Release Admission Specification

## Scenarios

### protected release admission evidence preparation

#### returns a canonical proposal and complete export, deterministic across evidence ordering

<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val input = _must_input(true)
val first = _must_prepare(input)
expect(first.disposition).to_equal(PackageReleaseAdmissionDispositionV1.NewRelease)
expect(first.release_export.locations.len()).to_equal(2)
var reordered = input
reordered.variants = [input.variants[1], input.variants[0]]
expect(_must_prepare(reordered).sha256).to_equal(first.sha256)
expect(first.canonical_bytes).to_equal(text_to_bytes_linear(sdn_encode_canonical(first.record) + "\n"))
```

</details>

#### refuses missing variants, wrong request scope, namespace scope and stale observation evidence

<details>
<summary>Executable SSpec</summary>

Runnable source: 18 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
var input = _must_input(true)
input.variants = [input.variants[0]]
expect(_error(input)).to_equal("admission_variant_evidence_incomplete")
input = _must_input()
var scope = input.scope
scope.request_id = ADMISSION_A
input.scope = scope
expect(_error(input)).to_equal("admission_request_scope_mismatch")
input = _must_input()
scope = input.scope
scope.namespace_sha256 = ADMISSION_A
input.scope = scope
expect(_error(input)).to_equal("admission_namespace_scope_mismatch")
input = _must_input()
var provider = input.provider
provider.observed_unix_seconds = 899
input.provider = provider
expect(_error(input)).to_equal("admission_evidence_stale")
```

</details>

#### refuses receipt role substitution, wrong subjects and expired qualification evidence

<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
for fault in ["role", "subject", "stale"]:
    var input = _must_input()
    var variant = input.variants[0]
    var receipt = variant.qualification
    if fault == "role": receipt.profile = "exact-archive-and-sidecar-bytes/1"
    elif fault == "stale": receipt.verified_unix_seconds = 899
    else:
        var subject = receipt.subject
        subject.source_commit = "dddddddddddddddddddddddddddddddddddddddd"
        receipt.subject = subject
    variant.qualification = receipt
    input.variants = [variant]
    expect(prepare_release_admission(input).is_err()).to_be(true)
```

</details>

#### enforces current denials on package, publisher, version and non-selected variant digest

<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
for denial in [PackageInstallDenial(kind: "package", subject: "@ormastes/greeting", version: None, reason: "blocked"),
        PackageInstallDenial(kind: "publisher", subject: "publisher:2378857", version: None, reason: "blocked"),
        PackageInstallDenial(kind: "version", subject: "@ormastes/greeting", version: Some("1.0.0"), reason: "blocked"),
        PackageInstallDenial(kind: "digest", subject: ADMISSION_B, version: None, reason: "blocked")]:
    var input = _must_input(true)
    var policy = input.policy
    policy.denials = [denial]
    input.policy = policy
    expect(_error(input)).to_equal("admission_current_policy_denied")
```

</details>

#### rejects an invalid current moderation record before admitting a release

- Confirm a baseline prepared release
   - Expected: prepare_release_admission(_must_input()).is_ok() is true
- Require canonical denial vocabulary even for an unrelated subject
   - Expected: _error(input) equals `admission_policy_record_invalid`
- Refuse duplicate unrelated records rather than silently accept the first
   - Expected: _error(input) equals `admission_policy_record_invalid`


<details>
<summary>Executable SSpec</summary>

Runnable source: 17 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Confirm a baseline prepared release")
expect(prepare_release_admission(_must_input()).is_ok()).to_equal(true)
step("Require canonical denial vocabulary even for an unrelated subject")
for invalid in [PackageInstallDenial(kind: "package", subject: "@Test/other", version: None, reason: "review"),
        PackageInstallDenial(kind: "publisher", subject: "publisher 42", version: None, reason: "review")]:
    var input = _must_input()
    var policy = input.policy
    policy.denials = [invalid]
    input.policy = policy
    expect(_error(input)).to_equal("admission_policy_record_invalid")
step("Refuse duplicate unrelated records rather than silently accept the first")
var input = _must_input()
var policy = input.policy
val denial = PackageInstallDenial(kind: "package", subject: "@test/other", version: None, reason: "review")
policy.denials = [denial, denial]
input.policy = policy
expect(_error(input)).to_equal("admission_policy_record_invalid")
```

</details>

#### rechecks immutable provider metadata and the independently approved tag commit

<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
var input = _must_input()
var provider = input.provider
provider.release = _json_field(provider.release, "immutable", JsonValue.Bool(false))
input.provider = provider
expect(prepare_release_admission(input).is_err()).to_be(true)
input = _must_input()
provider = input.provider
val moved = "dddddddddddddddddddddddddddddddddddddddd"
val commit = json_value_object_from([("sha", JsonValue.Str(moved)), ("type", JsonValue.Str("commit")),
    ("url", JsonValue.Str(ADMISSION_API + "/git/commits/" + moved))])
provider.reference = _json_field(provider.reference, "object", commit)
input.provider = provider
expect(prepare_release_admission(input).is_err()).to_be(true)
```

</details>

#### refuses receipt option aliases that would otherwise collide with absent variant fields

<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
var input = _must_input()
var variant = input.variants[0]
var receipt = variant.qualification
var subject = receipt.subject
var selected = subject.selection
var artifact = selected.artifact
var platform = artifact.variant
platform.compiler_abi = Some(-1)
artifact.variant = platform
selected.artifact = artifact
subject.selection = selected
receipt.subject = subject
variant.qualification = receipt
input.variants = [variant]
expect(_error(input)).to_equal("admission_receipt_subject_invalid")
```

</details>

#### refuses stale policy, changed snapshot context and publisher self-approval

<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
var input = _must_input()
var policy = input.policy
policy.expires_unix_seconds = 1000
input.policy = policy
expect(_error(input)).to_equal("admission_current_policy_scope_mismatch")
input = _must_input()
policy = input.policy
policy.revision = 2
input.policy = policy
expect(_error(input)).to_equal("admission_current_policy_scope_mismatch")
val claimed = match _fixture_input(ADMISSION_A, false, true):
    case Ok(value): value
    case Err(reason): panic(reason)
expect(prepare_release_admission(claimed).is_err()).to_be(true)
```

</details>

#### recognizes identical admitted bytes, rejects identity remapping and protects a complete catalog base

<details>
<summary>Executable SSpec</summary>

Runnable source: 21 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
var input = _must_input()
val admitted = _must_prepare(input).release_export
var scope = input.scope
scope.existing_catalog_sha256 = match release_admission_catalog_sha256_v1([admitted]):
    case Ok(value): value
    case Err(reason): panic(reason)
input.scope = scope
input.existing = [admitted]
expect(_must_prepare(input).disposition).to_equal(PackageReleaseAdmissionDispositionV1.AlreadyAdmittedSameBytes)
input.existing = []
expect(_error(input)).to_equal("admission_catalog_base_mismatch")
val prior_input = match _fixture_input(ADMISSION_C):
    case Ok(value): value
    case Err(reason): panic(reason)
val prior = _must_prepare(prior_input).release_export
scope.existing_catalog_sha256 = match release_admission_catalog_sha256_v1([prior]):
    case Ok(value): value
    case Err(reason): panic(reason)
input.scope = scope
input.existing = [prior]
expect(_error(input)).to_equal("admission_immutable_release_conflict")
```

</details>

#### requires separate location authority even for unchanged admitted bytes

<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
var input = _must_input()
var prior = _must_prepare(input).release_export
prior.locations = [PackageReviewedArtifactLocation(sha256: ADMISSION_A, length: 18,
    https: ADMISSION_REPO + "/releases/download/v1.0.0/greeting-other.spk")]
var scope = input.scope
scope.existing_catalog_sha256 = match release_admission_catalog_sha256_v1([prior]):
    case Ok(value): value
    case Err(reason): panic(reason)
input.scope = scope
input.existing = [prior]
expect(_error(input)).to_equal("admission_location_change_requires_separate_authority")
```

</details>

#### preserves package publisher identity across versions until explicit transfer authority exists

- Admit a prior version from the same publisher
   - Expected: second.publisher_id equals `first.publisher_id`
   - Expected: release_admission_catalog_sha256_v1([first, second]).is_ok() is true
- Reject an otherwise valid new version that tries to rebind the publisher
   - Expected: _error(input) equals `admission_publisher_transfer_requires_separate_authority`
- Reject a pre-existing catalog with conflicting publisher bindings


<details>
<summary>Executable SSpec</summary>

Runnable source: 26 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Admit a prior version from the same publisher")
val first = _must_prepare(_must_input()).release_export
val next = match _fixture_input(ADMISSION_C, false, false, "1.1.0"):
    case Ok(value): value
    case Err(reason): panic(reason)
var input = next
var scope = input.scope
scope.existing_catalog_sha256 = match release_admission_catalog_sha256_v1([first]):
    case Ok(value): value
    case Err(reason): panic(reason)
input.scope = scope
input.existing = [first]
val second = _must_prepare(input).release_export
expect(second.publisher_id).to_equal(first.publisher_id)
expect(release_admission_catalog_sha256_v1([first, second]).is_ok()).to_equal(true)
step("Reject an otherwise valid new version that tries to rebind the publisher")
scope.publisher_id = "publisher:1234"
input.scope = scope
expect(_error(input)).to_equal("admission_publisher_transfer_requires_separate_authority")
step("Reject a pre-existing catalog with conflicting publisher bindings")
var conflicting = second
conflicting.publisher_id = "publisher:1234"
val mixed = release_admission_catalog_sha256_v1([first, conflicting])
match mixed:
    case Ok(_): panic("Conflicting catalog must fail")
    case Err(reason): expect(reason).to_equal("admission_catalog_publisher_conflict")
```

</details>

#### proposes an exact successor catalog and makes a same-byte replay a no-op

- Prepare admission against the independently pinned empty catalog
   - Expected: first.base_catalog_sha256 equals `input.scope.existing_catalog_sha256`
   - Expected: first.next_catalog.len() equals `1`
   - Expected: first.next_catalog_sha256 == first.base_catalog_sha256 is false
   - Expected: input.existing.len() equals `0`
   - Expected: first.next_catalog_sha256 equals `expected`
- Replay the exact proposal on the pinned successor without duplicating the release
   - Expected: replay.prepared.disposition equals `PackageReleaseAdmissionDispositionV1.AlreadyAdmittedSameBytes`
   - Expected: replay.next_catalog_sha256 equals `replay.base_catalog_sha256`
   - Expected: replay.next_catalog.len() equals `1`
   - Expected: replay.next_catalog[0].sidecar.sha256 equals `first.prepared.release_export.sidecar.sha256`


<details>
<summary>Executable SSpec</summary>

Runnable source: 25 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Prepare admission against the independently pinned empty catalog")
var input = _must_input()
val first = match plan_release_admission_transition_v1(input):
    case Ok(value): value
    case Err(reason): panic(reason)
expect(first.base_catalog_sha256).to_equal(input.scope.existing_catalog_sha256)
expect(first.next_catalog.len()).to_equal(1)
expect(first.next_catalog_sha256 == first.base_catalog_sha256).to_equal(false)
expect(input.existing.len()).to_equal(0)
val expected = match release_admission_catalog_sha256_v1([first.prepared.release_export]):
    case Ok(value): value
    case Err(reason): panic(reason)
expect(first.next_catalog_sha256).to_equal(expected)
step("Replay the exact proposal on the pinned successor without duplicating the release")
var scope = input.scope
scope.existing_catalog_sha256 = first.next_catalog_sha256
input.scope = scope
input.existing = first.next_catalog
val replay = match plan_release_admission_transition_v1(input):
    case Ok(value): value
    case Err(reason): panic(reason)
expect(replay.prepared.disposition).to_equal(PackageReleaseAdmissionDispositionV1.AlreadyAdmittedSameBytes)
expect(replay.next_catalog_sha256).to_equal(replay.base_catalog_sha256)
expect(replay.next_catalog.len()).to_equal(1)
expect(replay.next_catalog[0].sidecar.sha256).to_equal(first.prepared.release_export.sidecar.sha256)
```

</details>

#### rejects stale catalog base and retains all prior versions in a fresh transition

- Prepare the first release, then simulate a concurrent version admission
- Refuse to prepare a successor from an outdated scope
- Refresh the protected base and retain the prior immutable release
   - Expected: plan.next_catalog.len() equals `2`
   - Expected: plan.next_catalog[0].sidecar.sha256 equals `first.sidecar.sha256`
   - Expected: plan.next_catalog[1].sidecar.identity.version equals `1.1.0`
   - Expected: plan.next_catalog_sha256 equals `reversed`


<details>
<summary>Executable SSpec</summary>

Runnable source: 26 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Prepare the first release, then simulate a concurrent version admission")
val first = _must_prepare(_must_input()).release_export
var next_input = match _fixture_input(ADMISSION_C, false, false, "1.1.0"):
    case Ok(value): value
    case Err(reason): panic(reason)
next_input.existing = [first]
step("Refuse to prepare a successor from an outdated scope")
match plan_release_admission_transition_v1(next_input):
    case Ok(_): panic("Stale base must not produce a successor")
    case Err(reason): expect(reason).to_equal("admission_catalog_base_mismatch")
step("Refresh the protected base and retain the prior immutable release")
var scope = next_input.scope
scope.existing_catalog_sha256 = match release_admission_catalog_sha256_v1([first]):
    case Ok(value): value
    case Err(reason): panic(reason)
next_input.scope = scope
val plan = match plan_release_admission_transition_v1(next_input):
    case Ok(value): value
    case Err(reason): panic(reason)
expect(plan.next_catalog.len()).to_equal(2)
expect(plan.next_catalog[0].sidecar.sha256).to_equal(first.sidecar.sha256)
expect(plan.next_catalog[1].sidecar.identity.version).to_equal("1.1.0")
val reversed = match release_admission_catalog_sha256_v1([plan.next_catalog[1], plan.next_catalog[0]]):
    case Ok(value): value
    case Err(reason): panic(reason)
expect(plan.next_catalog_sha256).to_equal(reversed)
```

</details>

#### feeds the exact proposed catalog to the existing unsigned snapshot exporter

- Prepare a two-variant release and its successor catalog
- Export unsigned metadata from that catalog without fabricating signatures
   - Expected: object.bytes equals `plan.prepared.release_export.sidecar_bytes`
   - Expected: sidecars equals `1`


<details>
<summary>Executable SSpec</summary>

Runnable source: 28 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Prepare a two-variant release and its successor catalog")
val input = _must_input(true)
val plan = match plan_release_admission_transition_v1(input):
    case Ok(value): value
    case Err(reason): panic(reason)
var snapshot_key: [u8] = []
var shard_key: [u8] = []
for index in 0..32:
    snapshot_key.push(1u8)
    shard_key.push(2u8)
val previous_denial_digest = match package_bytes_sha256(text_to_bytes_linear("[]\n")):
    case Ok(value): value
    case Err(reason): panic(reason)
step("Export unsigned metadata from that catalog without fabricating signatures")
val exported = match export_unsigned_package_snapshot(PackageSnapshotExportInput(registry: input.scope.registry,
    generation: 2, previous_generation: 1, policy_revision: 2, previous_policy_revision: 1,
    previous_denial_content_sha256: Some(previous_denial_digest), issued_unix_seconds: 1000,
    expires_unix_seconds: 2000, now_unix_seconds: 1000, snapshot_public_key: snapshot_key,
    release_shard_public_key: shard_key, releases: plan.next_catalog, denials: input.policy.denials)):
    case Ok(value): value
    case Err(reason): panic(reason)
var sidecars = 0
for object in exported.objects:
    if object.sha256 == plan.prepared.release_export.sidecar.sha256:
        expect(object.bytes).to_equal(plan.prepared.release_export.sidecar_bytes)
        sidecars = sidecars + 1
expect(sidecars).to_equal(1)
expect(exported.signing_requests.len()).to_be_greater_than(0)
```

</details>

#### provides exact canonical successor bytes for a protected writer to compare and persist

- Prepare the bounded catalog successor from a reviewed fixture release
- Hash the actual proposed persisted bytes and check the digest owner agrees
   - Expected: digest equals `plan.next_catalog_sha256`
   - Expected: bytes equals `plan.next_catalog_bytes`
- Replay the identical release and ensure the successor bytes do not change
   - Expected: replay.next_catalog_bytes equals `bytes`
   - Expected: replay.base_catalog_sha256 equals `replay.next_catalog_sha256`


<details>
<summary>Executable SSpec</summary>

Runnable source: 25 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Prepare the bounded catalog successor from a reviewed fixture release")
val input = _must_input(true)
val plan = match plan_release_admission_transition_v1(input):
    case Ok(value): value
    case Err(reason): panic(reason)
step("Hash the actual proposed persisted bytes and check the digest owner agrees")
val digest = match package_bytes_sha256(plan.next_catalog_bytes):
    case Ok(value): value
    case Err(reason): panic(reason)
expect(digest).to_equal(plan.next_catalog_sha256)
val bytes = match release_admission_catalog_bytes_v1(plan.next_catalog):
    case Ok(value): value
    case Err(reason): panic(reason)
expect(bytes).to_equal(plan.next_catalog_bytes)
step("Replay the identical release and ensure the successor bytes do not change")
var replay_input = input
var scope = input.scope
scope.existing_catalog_sha256 = digest
replay_input.scope = scope
replay_input.existing = plan.next_catalog
val replay = match plan_release_admission_transition_v1(replay_input):
    case Ok(value): value
    case Err(reason): panic(reason)
expect(replay.next_catalog_bytes).to_equal(bytes)
expect(replay.base_catalog_sha256).to_equal(replay.next_catalog_sha256)
```

</details>

#### refuses a valid foreign registry catalog even when its digest is independently pinned

- Construct reviewed exports from two separate registry authorities
- Keep the new registry authority isolated despite a matching base digest


<details>
<summary>Executable SSpec</summary>

Runnable source: 16 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Construct reviewed exports from two separate registry authorities")
val foreign = match _fixture_input(ADMISSION_A, false, false, "1.0.0", "simple.foreign"):
    case Ok(value): value
    case Err(reason): panic(reason)
val old = _must_prepare(foreign).release_export
var input = _must_input()
var scope = input.scope
scope.existing_catalog_sha256 = match release_admission_catalog_sha256_v1([old]):
    case Ok(value): value
    case Err(reason): panic(reason)
input.scope = scope
input.existing = [old]
step("Keep the new registry authority isolated despite a matching base digest")
match plan_release_admission_transition_v1(input):
    case Ok(_): panic("Foreign registry rows must not enter this successor")
    case Err(reason): expect(reason).to_equal("admission_catalog_registry_mismatch")
```

</details>

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Source | `test/01_unit/app/pkg/registry_release_admission_spec.spl` |
| Updated | 2026-12-03 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

Tests covering protected release admission evidence preparation.
- protected release admission evidence preparation

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 16 |
| Active scenarios | 16 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>
