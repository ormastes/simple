# Registry Hosted Readback Specification

> Tests covering Hosted registry publication readback.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 9 | 9 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Registry Hosted Readback Specification

## Scenarios

### Hosted registry publication readback

#### keeps the endpoint and uses the document digest in a signature path

<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val reference = PackageRegistryObjectPresenceV1(relative_path: DOCUMENT + ".ed25519",
    sha256: SIGNATURE_DIGEST, media: PackageRegistryPublicationMediaV1.DetachedEd25519, length: 64)
val result = _hosted_publication_object_target(_hosted_base(), reference)
match result:
    case Ok(target):
        expect(target.host).to_equal("packages.example.org")
        expect(target.address).to_equal("192.0.2.100")
        expect(target.path).to_equal("/metadata/" + DOCUMENT + ".ed25519")
    case Err(reason): panic(reason)
```

</details>

#### refuses path escapes, incorrect media suffix, or a misnamed digest

<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val escaped = PackageRegistryObjectPresenceV1(relative_path: "../" + DOCUMENT + ".sdn",
    sha256: DOCUMENT_DIGEST, media: PackageRegistryPublicationMediaV1.Sdn, length: 13)
val wrong_suffix = PackageRegistryObjectPresenceV1(relative_path: DOCUMENT + ".ed25519",
    sha256: DOCUMENT_DIGEST, media: PackageRegistryPublicationMediaV1.Sdn, length: 13)
val wrong_digest = PackageRegistryObjectPresenceV1(relative_path: DOCUMENT + ".sdn",
    sha256: SIGNATURE_DIGEST, media: PackageRegistryPublicationMediaV1.Sdn, length: 13)
expect(_hosted_publication_object_target(_hosted_base(), escaped).is_err()).to_equal(true)
expect(_hosted_publication_object_target(_hosted_base(), wrong_suffix).is_err()).to_equal(true)
expect(_hosted_publication_object_target(_hosted_base(), wrong_digest).is_err()).to_equal(true)
```

</details>

#### refuses forged signature length and non-HTTPS endpoints

<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val invalid = PackageRegistryObjectPresenceV1(relative_path: DOCUMENT + ".ed25519",
    sha256: SIGNATURE_DIGEST, media: PackageRegistryPublicationMediaV1.DetachedEd25519, length: 63)
val plain = BoundedHttpTargetV1(tls: false, host: "packages.example.org", port: 80,
    address: "192.0.2.100", path: "/metadata")
val document = PackageRegistryObjectPresenceV1(relative_path: DOCUMENT + ".sdn",
    sha256: DOCUMENT_DIGEST, media: PackageRegistryPublicationMediaV1.Sdn, length: 13)
expect(_hosted_publication_object_target(_hosted_base(), invalid).is_err()).to_equal(true)
expect(_hosted_publication_object_target(plain, document).is_err()).to_equal(true)
```

</details>

#### checks actual readback length and digest

<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val bytes = text_to_bytes_linear("Hello, world!")
val reference = PackageRegistryObjectPresenceV1(relative_path: DOCUMENT + ".sdn",
    sha256: DOCUMENT_DIGEST, media: PackageRegistryPublicationMediaV1.Sdn, length: 13)
match package_bytes_sha256(bytes):
    case Ok(digest): expect(digest).to_equal(DOCUMENT_DIGEST)
    case Err(reason): panic(reason)
expect(_verify_hosted_publication_object(reference, bytes).is_ok()).to_equal(true)
expect(_verify_hosted_publication_object(reference, text_to_bytes_linear("Hello, world?")).is_err()).to_equal(true)
expect(_verify_hosted_publication_object(reference, text_to_bytes_linear("short")).is_err()).to_equal(true)
```

</details>

#### binds the served public pointer and detached signature to the approved generation

- Resolve the public snapshot path on the explicitly configured registry
   - Expected: target.path equals `/metadata/snapshot.sdn`
   - Expected: target.host equals `packages.example.org`
- Compare exact served snapshot bytes to the reviewed digest
   - Expected: _verify_hosted_publication_object(pointer, text_to_bytes_linear("Hello, world!")).is_ok() is true
   - Expected: stale.is_err() is true
- Choose the detached signature by the snapshot digest, not the signature digest
   - Expected: chosen.relative_path equals `expected.relative_path`
   - Expected: chosen.sha256 equals `expected.sha256`
- Refuse missing, duplicate or incorrectly typed signature references
   - Expected: _hosted_snapshot_signature_reference([wrong_document], DOCUMENT_DIGEST).is_err() is true
   - Expected: _hosted_snapshot_signature_reference([expected, expected], DOCUMENT_DIGEST).is_err() is true
   - Expected: _hosted_snapshot_signature_reference([wrong_media], DOCUMENT_DIGEST).is_err() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 24 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Resolve the public snapshot path on the explicitly configured registry")
val target = registry_snapshot_target(_hosted_base(), false).unwrap()
expect(target.path).to_equal("/metadata/snapshot.sdn")
expect(target.host).to_equal("packages.example.org")
val pointer = PackageRegistryObjectPresenceV1(relative_path: "snapshot.sdn",
    sha256: DOCUMENT_DIGEST, media: PackageRegistryPublicationMediaV1.Sdn, length: 13)
step("Compare exact served snapshot bytes to the reviewed digest")
expect(_verify_hosted_publication_object(pointer, text_to_bytes_linear("Hello, world!")).is_ok()).to_equal(true)
val stale = _verify_hosted_publication_object(pointer, text_to_bytes_linear("Hello, world?"))
expect(stale.is_err()).to_equal(true)
step("Choose the detached signature by the snapshot digest, not the signature digest")
val expected = PackageRegistryObjectPresenceV1(relative_path: DOCUMENT + ".ed25519",
    sha256: SIGNATURE_DIGEST, media: PackageRegistryPublicationMediaV1.DetachedEd25519, length: 64)
val wrong_document = PackageRegistryObjectPresenceV1(relative_path: "objects/sha256/" + SIGNATURE_DIGEST + ".ed25519",
    sha256: SIGNATURE_DIGEST, media: PackageRegistryPublicationMediaV1.DetachedEd25519, length: 64)
val chosen = _hosted_snapshot_signature_reference([wrong_document, expected], DOCUMENT_DIGEST).unwrap()
expect(chosen.relative_path).to_equal(expected.relative_path)
expect(chosen.sha256).to_equal(expected.sha256)
step("Refuse missing, duplicate or incorrectly typed signature references")
val wrong_media = PackageRegistryObjectPresenceV1(relative_path: expected.relative_path,
    sha256: SIGNATURE_DIGEST, media: PackageRegistryPublicationMediaV1.Sdn, length: 64)
expect(_hosted_snapshot_signature_reference([wrong_document], DOCUMENT_DIGEST).is_err()).to_equal(true)
expect(_hosted_snapshot_signature_reference([expected, expected], DOCUMENT_DIGEST).is_err()).to_equal(true)
expect(_hosted_snapshot_signature_reference([wrong_media], DOCUMENT_DIGEST).is_err()).to_equal(true)
```

</details>

#### uses the client framing contract for both hosted object types

<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val document = "HTTP/1.1 200 OK\r\nContent-Length: 13\r\nConnection: close\r\nContent-Type: application/sdn\r\n\r\n"
val signature = "HTTP/1.1 200 OK\r\nContent-Length: 64\r\nConnection: close\r\nContent-Type: application/octet-stream\r\n\r\n"
val plain = "HTTP/1.1 200 OK\r\nContent-Length: 13\r\nConnection: close\r\nContent-Type: text/plain\r\n\r\n"
val encoded = "HTTP/1.1 200 OK\r\nContent-Length: 13\r\nConnection: close\r\nContent-Type: application/sdn\r\nContent-Encoding: gzip\r\n\r\n"
expect(bounded_http_response_length_for_media_v1(document, 13, "application/sdn").is_ok()).to_equal(true)
expect(bounded_http_response_length_for_media_v1(signature, 64, "application/octet-stream").is_ok()).to_equal(true)
expect(bounded_http_response_length_for_media_v1(signature, 64, "application/sdn").is_err()).to_equal(true)
expect(bounded_http_response_length_for_media_v1(plain, 13, "application/sdn").is_err()).to_equal(true)
expect(bounded_http_response_length_for_media_v1(encoded, 13, "application/sdn").is_err()).to_equal(true)
```

</details>

#### refuses a client role key that differs from the admission

<details>
<summary>Executable SSpec</summary>

Runnable source: 25 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val snapshot = PackageUnsignedRegistryObject(relative_path: "snapshot.sdn", sha256: DOCUMENT_DIGEST, bytes: [])
val unsigned = PackageUnsignedSnapshotExport(objects: [], snapshot: snapshot, signing_requests: [],
    denial_content_sha256: DOCUMENT_DIGEST)
val signed = PackageSnapshotDetachedSignatures(registry: "simple.official", snapshot_sha256: DOCUMENT_DIGEST,
    denial_content_sha256: DOCUMENT_DIGEST, signatures: [])
val snapshot_key = text_to_bytes_linear("snapshot public key fixture")
val shard_key = text_to_bytes_linear("shard public key fixture")
val scope = PackageSnapshotSigningScope(registry: "simple.official", generation: 1, policy_revision: 1,
    now_unix_seconds: 100, snapshot_sha256: DOCUMENT_DIGEST, denial_content_sha256: DOCUMENT_DIGEST,
    snapshot_public_key: snapshot_key, release_shard_public_key: shard_key)
val approval = PackageSnapshotPublicationApprovalV1(signing_scope: scope, approval_receipt_sha256: DOCUMENT_DIGEST,
    signature_route: PackageSnapshotSignatureRoute.ContentAddressed)
val binding = PackageRegistryBinding(registry: "simple.official", metadata: _hosted_base(),
    snapshot_signature_route: PackageSnapshotSignatureRoute.ContentAddressed,
    snapshot_key: snapshot_key, release_shard_key: text_to_bytes_linear("different public key fixture"))
val checked = verify_hosted_package_snapshot_dependencies_v1(unsigned, signed, approval,
    PackageRegistryPublicationStateV1.Uninitialized, binding, 1000)
match checked:
    case Ok(_): panic("unexpectedly accepted a mismatched client binding")
    case Err(reason): expect(reason).to_equal("hosted_publication_binding_mismatch")
val pointer_checked = verify_hosted_package_snapshot_pointer_v1(unsigned, signed, approval,
    PackageRegistryPublicationStateV1.Uninitialized, binding, 1000)
match pointer_checked:
    case Ok(_): panic("unexpectedly accepted a mismatched client binding")
    case Err(reason): expect(reason).to_equal("hosted_publication_binding_mismatch")
```

</details>

#### validates the serving base before any immutable write or network request

- Accept the independently configured syntactically valid fixture origin
   - Expected: _hosted_publication_base(_hosted_base()).is_ok() is true
- Retain the explicitly selected local TLS fixture profile
   - Expected: _hosted_publication_base(local).is_ok() is true
- Reject a malformed connection target or ambiguous serving path
   - Expected: _hosted_publication_base(malformed).is_err() is true
   - Expected: _hosted_publication_base(repeated).is_err() is true
- Reject a base that fits the pointer but cannot fit detached signature routes
   - Expected: registry_snapshot_target(overlong, false).is_ok() is true
   - Expected: _hosted_publication_base(overlong).is_err() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 20 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Accept the independently configured syntactically valid fixture origin")
expect(_hosted_publication_base(_hosted_base()).is_ok()).to_equal(true)
step("Retain the explicitly selected local TLS fixture profile")
val local = BoundedHttpTargetV1(tls: true, host: "127.0.0.1", port: 65535,
    address: "127.0.0.1", path: "/metadata")
expect(_hosted_publication_base(local).is_ok()).to_equal(true)
step("Reject a malformed connection target or ambiguous serving path")
val malformed = BoundedHttpTargetV1(tls: true, host: "packages.example.org", port: 443,
    address: "192.0.2.999", path: "/metadata")
val repeated = BoundedHttpTargetV1(tls: true, host: "packages.example.org", port: 443,
    address: "192.0.2.100", path: "/metadata//objects")
expect(_hosted_publication_base(malformed).is_err()).to_equal(true)
expect(_hosted_publication_base(repeated).is_err()).to_equal(true)
step("Reject a base that fits the pointer but cannot fit detached signature routes")
var path = "/"
for index in 0..180: path = path + "a"
val overlong = BoundedHttpTargetV1(tls: true, host: "packages.example.org", port: 443,
    address: "192.0.2.100", path: path)
expect(registry_snapshot_target(overlong, false).is_ok()).to_equal(true)
expect(_hosted_publication_base(overlong).is_err()).to_equal(true)
```

</details>

#### refuses an ambiguous serving route at both readback entrypoints without fetching bytes

- Preactivation dependency verification rejects origin before plan or transport execution
- Postactivation pointer verification applies the same route restriction


<details>
<summary>Executable SSpec</summary>

Runnable source: 27 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val snapshot = PackageUnsignedRegistryObject(relative_path: "snapshot.sdn", sha256: DOCUMENT_DIGEST, bytes: [])
val unsigned = PackageUnsignedSnapshotExport(objects: [], snapshot: snapshot, signing_requests: [],
    denial_content_sha256: DOCUMENT_DIGEST)
val signed = PackageSnapshotDetachedSignatures(registry: "simple.official", snapshot_sha256: DOCUMENT_DIGEST,
    denial_content_sha256: DOCUMENT_DIGEST, signatures: [])
val snapshot_key = text_to_bytes_linear("snapshot public key fixture")
val shard_key = text_to_bytes_linear("shard public key fixture")
val scope = PackageSnapshotSigningScope(registry: "simple.official", generation: 1, policy_revision: 1,
    now_unix_seconds: 100, snapshot_sha256: DOCUMENT_DIGEST, denial_content_sha256: DOCUMENT_DIGEST,
    snapshot_public_key: snapshot_key, release_shard_public_key: shard_key)
val approval = PackageSnapshotPublicationApprovalV1(signing_scope: scope, approval_receipt_sha256: DOCUMENT_DIGEST,
    signature_route: PackageSnapshotSignatureRoute.ContentAddressed)
val base = BoundedHttpTargetV1(tls: true, host: "packages.example.org", port: 443,
    address: "127.0.0.1", path: "/metadata//objects")
val binding = PackageRegistryBinding(registry: "simple.official", metadata: base,
    snapshot_signature_route: PackageSnapshotSignatureRoute.ContentAddressed,
    snapshot_key: snapshot_key, release_shard_key: shard_key)
step("Preactivation dependency verification rejects origin before plan or transport execution")
match verify_hosted_package_snapshot_dependencies_v1(unsigned, signed, approval,
        PackageRegistryPublicationStateV1.Uninitialized, binding, 1000):
    case Ok(_): panic("unexpected ambiguous route acceptance")
    case Err(reason): expect(reason).to_equal("hosted_publication_route_invalid")
step("Postactivation pointer verification applies the same route restriction")
match verify_hosted_package_snapshot_pointer_v1(unsigned, signed, approval,
        PackageRegistryPublicationStateV1.Uninitialized, binding, 1000):
    case Ok(_): panic("unexpected ambiguous route acceptance")
    case Err(reason): expect(reason).to_equal("hosted_publication_route_invalid")
```

</details>

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Source | `test/01_unit/app/pkg/registry_hosted_readback_spec.spl` |
| Updated | 2026-12-03 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

Tests covering Hosted registry publication readback.
- Hosted registry publication readback

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 9 |
| Active scenarios | 9 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>
