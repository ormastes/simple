# SCV Draft Blob Store v1 Specification

> `gateway_draft_store_v1` persists private pre-publication draft blobs under host-admitted `(repository_id, principal_id)` namespaces, enforces capability checks before object lookup, validates SHA-256 content digests on write/replay/ readback, rejects symlinked storage ancestors and path traversal, and keeps interrupted intent records unaccepted until verified object bytes exist on disk.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 14 | 14 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# SCV Draft Blob Store v1 Specification

`gateway_draft_store_v1` persists private pre-publication draft blobs under host-admitted `(repository_id, principal_id)` namespaces, enforces capability checks before object lookup, validates SHA-256 content digests on write/replay/ readback, rejects symlinked storage ancestors and path traversal, and keeps interrupted intent records unaccepted until verified object bytes exist on disk.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Requirements | doc/02_requirements/feature/scv_full_phase2_2026-10-27.md |
| Plan | doc/03_plan/app/tools/scv_sdn_solver_gateway_master_plan_2026-10-26.md |
| Design | doc/05_design/scv_gateway_native_draft_sync_v1_2026-10-27.md |
| Research | doc/01_research/local/scv_full_phase2_2026-10-27.md |
| Source | `test/03_system/app/scv/feature/scv_gateway_draft_store_v1_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

`gateway_draft_store_v1` persists private pre-publication draft blobs under
host-admitted `(repository_id, principal_id)` namespaces, enforces capability
checks before object lookup, validates SHA-256 content digests on write/replay/
readback, rejects symlinked storage ancestors and path traversal, and keeps
interrupted intent records unaccepted until verified object bytes exist on disk.

## Examples

```simple
val receipt = scv_draft_blob_put_v1(root, scope, request).unwrap()
expect(receipt.state).to_equal("local_durable")
expect(scv_draft_blob_get_v1(root, scope, request.content_sha256).unwrap()).to_equal("draft bytes".bytes())
```

- Idempotent replay of the same `(repository_id, principal_id, request_id)` and digest succeeds only after re-verifying stored object bytes.
- Read-only scopes can read existing objects but are refused write admission.
- Corrupted on-disk bytes fail digest verification on both `get` and replay `put`.

## Recovery and troubleshooting

- If `put` fails with a digest mismatch or size limit error, verify `content_sha256` equals the exact SHA-256 of `bytes` and payload size does not exceed `1048576` bytes.
- If an interrupted `.intent.sdn` record exists without its immutable `.blob` file, retry the identical `scv_draft_blob_put_v1` request to complete durable object write and readback verification.
- If reads or writes fail on a symlinked root, provision a real non-symlinked directory via `secure_temp_dir_raw`.

## Scenarios

### SCV draft blob store v1

### admitted local ownership and readback

#### stores a bounded blob and returns it only after durable readback

- Create an isolated private store root and host-admitted scope
   - Artifact capture: after_step
- Persist the blob through scv_draft_blob_put_v1 and read it back
   - Artifact capture: after_step
   - Evidence: artifact verified by 7 expected checks
   - Expected: receipt.repository_id equals `repo-alpha`
   - Expected: receipt.principal_id equals `principal-1`
   - Expected: receipt.request_id equals `req-001`
   - Expected: receipt.content_sha256 equals `expected_sha`
   - Expected: receipt.byte_count equals `11`
   - Expected: receipt.state equals `local_durable`
   - Expected: scv_draft_blob_get_v1(root, scope, request.content_sha256).unwrap() equals `raw`
- Capture the stored blob file on disk and verify against closed oracle
   - Artifact capture: after_step
   - Evidence: artifact verified by 2 expected checks
   - Expected: compare_evidence(ev, spec).status equals `EvidenceStatus.passed`
   - Expected: dir_remove_all(root) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 34 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SCV-GATEWAY-DRAFT-001
step("Create an isolated private store root and host-admitted scope")
val root = draft_blob_root_v1()
expect(root.len()).to_be_greater_than(0)
val scope = draft_blob_scope_v1("repo-alpha", "principal-1", true, true)
val raw = "draft bytes".bytes()
val expected_sha = sha256_u8_hex(raw)
val request = draft_blob_request_v1("repo-alpha", "principal-1", "req-001", "draft bytes")

step("Persist the blob through scv_draft_blob_put_v1 and read it back")
val receipt = scv_draft_blob_put_v1(root, scope, request).unwrap()
expect(receipt.repository_id).to_equal("repo-alpha")
expect(receipt.principal_id).to_equal("principal-1")
expect(receipt.request_id).to_equal("req-001")
expect(receipt.content_sha256).to_equal(expected_sha)
expect(receipt.byte_count).to_equal(11)
expect(receipt.state).to_equal("local_durable")
expect(scv_draft_blob_get_v1(root, scope, request.content_sha256).unwrap()).to_equal(raw)

step("Capture the stored blob file on disk and verify against closed oracle")
val obj_path = draft_blob_object_path_v1(root, "repo-alpha", "principal-1", expected_sha)
val cap = capture_file(obj_path)
val ev = file_capture_to_evidence(cap, "scv.draft.blob")
val spec = oracle_spec(
    "scv.draft.blob",
    [
        check_exact("scv.draft.blob.path", obj_path),
        check_exact("scv.draft.blob.exists", "true"),
        check_exact("scv.draft.blob.size_bytes", "11"),
        check_exact("scv.draft.blob.sha256", expected_sha)
    ]
)
expect(compare_evidence(ev, spec).status).to_equal(EvidenceStatus.passed)
expect(dir_remove_all(root)).to_equal(true)
```

</details>

#### preserves arbitrary object bytes that are not valid UTF-8

- Bind an object containing NUL and invalid UTF-8 bytes
   - Artifact capture: after_step
- Persist and fetch the exact binary object bytes
   - Artifact capture: after_step
   - Evidence: artifact verified by 3 expected checks
   - Expected: receipt.byte_count equals `4`
   - Expected: receipt.content_sha256 equals `expected_sha`
   - Expected: fetched equals `payload`
- Capture binary blob artifact and verify closed SHA-256 and byte count oracle
   - Artifact capture: after_step
   - Evidence: artifact verified by 3 expected checks
   - Expected: compare_evidence(ev, spec).status equals `EvidenceStatus.passed`
   - Expected: compare_evidence(bin_ev, bin_spec).status equals `EvidenceStatus.passed`
   - Expected: dir_remove_all(root) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 47 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SCV-GATEWAY-DRAFT-001
step("Bind an object containing NUL and invalid UTF-8 bytes")
val root = draft_blob_root_v1()
val scope = draft_blob_scope_v1("repo-alpha", "principal-1", true, true)
val payload: [u8] = [0u8, 255u8, 65u8, 128u8]
val expected_sha = sha256_u8_hex(payload)
val request = ScvDraftBlobRequestV1(repository_id: "repo-alpha", principal_id: "principal-1",
    request_id: "binary-1", content_sha256: expected_sha, bytes: payload)

step("Persist and fetch the exact binary object bytes")
val receipt = scv_draft_blob_put_v1(root, scope, request).unwrap()
val fetched = scv_draft_blob_get_v1(root, scope, request.content_sha256).unwrap()
expect(receipt.byte_count).to_equal(4)
expect(receipt.content_sha256).to_equal(expected_sha)
expect(fetched).to_equal(payload)

step("Capture binary blob artifact and verify closed SHA-256 and byte count oracle")
val obj_path = draft_blob_object_path_v1(root, "repo-alpha", "principal-1", expected_sha)
val ev = file_capture_to_evidence(capture_file(obj_path), "scv.draft.bin")
val spec = oracle_spec(
    "scv.draft.bin",
    [
        check_exact("scv.draft.bin.path", obj_path),
        check_exact("scv.draft.bin.exists", "true"),
        check_exact("scv.draft.bin.size_bytes", "4"),
        check_ignore("scv.draft.bin.sha256", "non-UTF-8 raw blob verified via scv_draft_blob_get_v1 + sha256_u8_hex")
    ]
)
expect(compare_evidence(ev, spec).status).to_equal(EvidenceStatus.passed)
val bin_trace = protocol_trace(
    "scv-draft-store",
    "binary-digest-1",
    [protocol_frame(0, ProtocolDirection.server_to_client, "binary-digest-1", "store-1",
        "DRAFT-BIN/1.0 ok\r\nByte-Count: {fetched.len()}\r\n\r\n{sha256_u8_hex(fetched)}\r\n",
        "scv.draft.bin.digest/1")]
)
val bin_ev = trace_to_evidence(bin_trace, "scv.draft.bin.digest/1")
val bin_spec = oracle_spec(
    "scv.draft.bin.digest/1",
    [
        check_exact("response.start_line", "DRAFT-BIN/1.0 ok"),
        check_exact("response.headers.byte-count", "4"),
        check_exact("response.body.lines", expected_sha)
    ]
)
expect(compare_evidence(bin_ev, bin_spec).status).to_equal(EvidenceStatus.passed)
expect(dir_remove_all(root)).to_equal(true)
```

</details>

#### replays an identical request only after verifying the accepted object again

- Persist one request under its admitted repository and principal
   - Text capture: after_step
- Repeat the exact idempotency key and payload
   - Text capture: after_step
   - Evidence: text output verified by 3 expected checks
   - Expected: replay equals `first`
   - Expected: scv_draft_blob_get_v1(root, scope, request.content_sha256).unwrap() equals `"same payload".bytes()`
   - Expected: dir_remove_all(root) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SCV-GATEWAY-DRAFT-001
step("Persist one request under its admitted repository and principal")
val root = draft_blob_root_v1()
val scope = draft_blob_scope_v1("repo-alpha", "principal-1", true, true)
val request = draft_blob_request_v1("repo-alpha", "principal-1", "retry-1", "same payload")
val first = scv_draft_blob_put_v1(root, scope, request).unwrap()

step("Repeat the exact idempotency key and payload")
val replay = scv_draft_blob_put_v1(root, scope, request).unwrap()
expect(replay).to_equal(first)
expect(scv_draft_blob_get_v1(root, scope, request.content_sha256).unwrap()).to_equal("same payload".bytes())
expect(dir_remove_all(root)).to_equal(true)
```

</details>

#### rejects a reused request id with different content without replacing the first blob

- Commit the first payload for one scoped request id
   - Text capture: after_step
- Reuse that request id with a distinct digest and confirm preservation
   - Text capture: after_step
   - Evidence: text output verified by 3 expected checks
   - Expected: draft_blob_rejected_v1(result) is true
   - Expected: scv_draft_blob_get_v1(root, scope, first.content_sha256).unwrap() equals `"first".bytes()`
   - Expected: dir_remove_all(root) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SCV-GATEWAY-DRAFT-001
step("Commit the first payload for one scoped request id")
val root = draft_blob_root_v1()
val scope = draft_blob_scope_v1("repo-alpha", "principal-1", true, true)
val first = draft_blob_request_v1("repo-alpha", "principal-1", "retry-2", "first")
val changed = draft_blob_request_v1("repo-alpha", "principal-1", "retry-2", "changed")
scv_draft_blob_put_v1(root, scope, first).unwrap()

step("Reuse that request id with a distinct digest and confirm preservation")
val result = scv_draft_blob_put_v1(root, scope, changed)
expect(draft_blob_rejected_v1(result)).to_equal(true)
expect(scv_draft_blob_get_v1(root, scope, first.content_sha256).unwrap()).to_equal("first".bytes())
expect(dir_remove_all(root)).to_equal(true)
```

</details>

### authorization before storage lookup

#### denies a known digest when the host scope has no read capability

- Persist bytes in a writable host-admitted scope
   - Text capture: after_step
- Ask for the exact known digest without read admission
   - Text capture: after_step
   - Evidence: text output verified by 3 expected checks
   - Expected: draft_blob_bytes_rejected_v1(result) is true
   - Expected: compare_evidence(ev, spec).status equals `EvidenceStatus.passed`
   - Expected: dir_remove_all(root) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 33 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SCV-GATEWAY-DRAFT-001
step("Persist bytes in a writable host-admitted scope")
val root = draft_blob_root_v1()
val writer = draft_blob_scope_v1("repo-alpha", "principal-1", true, true)
val request = draft_blob_request_v1("repo-alpha", "principal-1", "known-1", "private")
scv_draft_blob_put_v1(root, writer, request).unwrap()
val denied = draft_blob_scope_v1("repo-alpha", "principal-1", false, false)

step("Ask for the exact known digest without read admission")
val result = scv_draft_blob_get_v1(root, denied, request.content_sha256)
expect(draft_blob_bytes_rejected_v1(result)).to_equal(true)

val status_str = match result:
    case Ok(_): "unexpected_ok"
    case Err(err): err
val trace = protocol_trace(
    "scv-draft-store",
    "deny-read-1",
    [protocol_frame(0, ProtocolDirection.server_to_client, "deny-read-1", "store-1",
        "DRAFT-STORE/1.0 denied\r\nCan-Read: false\r\n\r\n{status_str}\r\n",
        "scv.draft.auth/1")]
)
val ev = trace_to_evidence(trace, "scv.draft.auth/1")
val spec = oracle_spec(
    "scv.draft.auth/1",
    [
        check_exact("response.start_line", "DRAFT-STORE/1.0 denied"),
        check_exact("response.headers.can-read", "false"),
        check_exact("response.body.lines", "SCV_DRAFT_BLOB_READ_DENIED")
    ]
)
expect(compare_evidence(ev, spec).status).to_equal(EvidenceStatus.passed)
expect(dir_remove_all(root)).to_equal(true)
```

</details>

#### rejects request identity claims that do not match the trusted scope

- Supply a request claiming principal-2 under a principal-1 host scope
   - Text capture: after_step
- Attempt a write using the mismatched principal claim
   - Text capture: after_step
   - Evidence: text output verified by 2 expected checks
   - Expected: draft_blob_rejected_v1(result) is true
   - Expected: dir_remove_all(root) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SCV-GATEWAY-DRAFT-001
step("Supply a request claiming principal-2 under a principal-1 host scope")
val root = draft_blob_root_v1()
val scope = draft_blob_scope_v1("repo-alpha", "principal-1", true, true)
val forged = draft_blob_request_v1("repo-alpha", "principal-2", "claim-1", "private")

step("Attempt a write using the mismatched principal claim")
val result = scv_draft_blob_put_v1(root, scope, forged)
expect(draft_blob_rejected_v1(result)).to_equal(true)
expect(dir_remove_all(root)).to_equal(true)
```

</details>

#### rejects traversal syntax in a request id before path derivation

- Create a request id containing parent traversal syntax
   - Text capture: after_step
- Attempt storage under an otherwise valid admitted scope
   - Text capture: after_step
   - Evidence: text output verified by 2 expected checks
   - Expected: draft_blob_rejected_v1(result) is true
   - Expected: dir_remove_all(root) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SCV-GATEWAY-DRAFT-001
step("Create a request id containing parent traversal syntax")
val root = draft_blob_root_v1()
val scope = draft_blob_scope_v1("repo-alpha", "principal-1", true, true)
val request = draft_blob_request_v1("repo-alpha", "principal-1", "../outside", "private")

step("Attempt storage under an otherwise valid admitted scope")
val result = scv_draft_blob_put_v1(root, scope, request)
expect(draft_blob_rejected_v1(result)).to_equal(true)
expect(dir_remove_all(root)).to_equal(true)
```

</details>

#### allows read-only scopes to get existing blobs but not to create requests

- Commit a blob as an admitted writer and switch to read-only scope
   - Text capture: after_step
- Read existing content and attempt a new write under read-only scope
   - Text capture: after_step
   - Evidence: text output verified by 3 expected checks
   - Expected: scv_draft_blob_get_v1(root, reader, existing.content_sha256).unwrap() equals `"readable".bytes()`
   - Expected: draft_blob_rejected_v1(denied) is true
   - Expected: dir_remove_all(root) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SCV-GATEWAY-DRAFT-001
step("Commit a blob as an admitted writer and switch to read-only scope")
val root = draft_blob_root_v1()
val writer = draft_blob_scope_v1("repo-alpha", "principal-1", true, true)
val existing = draft_blob_request_v1("repo-alpha", "principal-1", "read-1", "readable")
scv_draft_blob_put_v1(root, writer, existing).unwrap()
val reader = draft_blob_scope_v1("repo-alpha", "principal-1", true, false)

step("Read existing content and attempt a new write under read-only scope")
expect(scv_draft_blob_get_v1(root, reader, existing.content_sha256).unwrap()).to_equal("readable".bytes())
val denied = scv_draft_blob_put_v1(root, reader,
    draft_blob_request_v1("repo-alpha", "principal-1", "read-2", "new"))
expect(draft_blob_rejected_v1(denied)).to_equal(true)
expect(dir_remove_all(root)).to_equal(true)
```

</details>

#### keeps identical request ids isolated across admitted principal namespaces

- Use the same repository and request id for two distinct principals
   - Text capture: after_step
- Persist both scoped requests and verify independent readback
   - Text capture: after_step
   - Evidence: text output verified by 3 expected checks
   - Expected: scv_draft_blob_get_v1(root, first_scope, first.content_sha256).unwrap() equals `"first principal".bytes()`
   - Expected: scv_draft_blob_get_v1(root, second_scope, second.content_sha256).unwrap() equals `"second principal".bytes()`
   - Expected: dir_remove_all(root) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SCV-GATEWAY-DRAFT-001
step("Use the same repository and request id for two distinct principals")
val root = draft_blob_root_v1()
val first_scope = draft_blob_scope_v1("repo-alpha", "principal-1", true, true)
val second_scope = draft_blob_scope_v1("repo-alpha", "principal-2", true, true)
val first = draft_blob_request_v1("repo-alpha", "principal-1", "shared-id", "first principal")
val second = draft_blob_request_v1("repo-alpha", "principal-2", "shared-id", "second principal")

step("Persist both scoped requests and verify independent readback")
scv_draft_blob_put_v1(root, first_scope, first).unwrap()
scv_draft_blob_put_v1(root, second_scope, second).unwrap()
expect(scv_draft_blob_get_v1(root, first_scope, first.content_sha256).unwrap()).to_equal("first principal".bytes())
expect(scv_draft_blob_get_v1(root, second_scope, second.content_sha256).unwrap()).to_equal("second principal".bytes())
expect(dir_remove_all(root)).to_equal(true)
```

</details>

### bounded inputs and damaged storage

#### rejects a content digest that does not identify the supplied bytes

- Bind a request digest to different bytes and submit
   - Text capture: after_step
   - Evidence: text output verified by 2 expected checks
   - Expected: draft_blob_rejected_v1(result) is true
   - Expected: dir_remove_all(root) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SCV-GATEWAY-DRAFT-001
step("Bind a request digest to different bytes and submit")
val root = draft_blob_root_v1()
val scope = draft_blob_scope_v1("repo-alpha", "principal-1", true, true)
val request = ScvDraftBlobRequestV1(repository_id: "repo-alpha", principal_id: "principal-1",
    request_id: "bad-digest", content_sha256: sha256_text("other"), bytes: "payload".bytes())
val result = scv_draft_blob_put_v1(root, scope, request)
expect(draft_blob_rejected_v1(result)).to_equal(true)
expect(dir_remove_all(root)).to_equal(true)
```

</details>

#### rejects oversized content at the fixed local bound

- Create content above the documented 1 MiB maximum and submit
   - Text capture: after_step
   - Evidence: text output verified by 2 expected checks
   - Expected: draft_blob_rejected_v1(result) is true
   - Expected: dir_remove_all(root) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SCV-GATEWAY-DRAFT-001
step("Create content above the documented 1 MiB maximum and submit")
val root = draft_blob_root_v1()
val scope = draft_blob_scope_v1("repo-alpha", "principal-1", true, true)
val too_large = ("x" * 1048577).bytes()
val request = ScvDraftBlobRequestV1(repository_id: "repo-alpha", principal_id: "principal-1",
    request_id: "oversize", content_sha256: sha256_u8_hex(too_large), bytes: too_large)
val result = scv_draft_blob_put_v1(root, scope, request)
expect(draft_blob_rejected_v1(result)).to_equal(true)
expect(dir_remove_all(root)).to_equal(true)
```

</details>

#### rejects corrupted stored bytes on both get and accepted-request replay

- Persist a request and locate its scoped immutable object
   - Text capture: after_step
- Replace the immutable object with bytes that fail its digest and verify refusal
   - Text capture: after_step
   - Evidence: text output verified by 6 expected checks
   - Expected: file_write_bytes(object_path, "corrupted".bytes()) is true
   - Expected: draft_blob_bytes_rejected_v1(get_result) is true
   - Expected: draft_blob_rejected_v1(replay_result) is true
   - Expected: receipt.state equals `local_durable`
   - Expected: compare_evidence(ev, spec).status equals `EvidenceStatus.passed`
   - Expected: dir_remove_all(root) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 37 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SCV-GATEWAY-DRAFT-001
step("Persist a request and locate its scoped immutable object")
val root = draft_blob_root_v1()
val scope = draft_blob_scope_v1("repo-alpha", "principal-1", true, true)
val request = draft_blob_request_v1("repo-alpha", "principal-1", "corrupt-1", "original")
val receipt = scv_draft_blob_put_v1(root, scope, request).unwrap()
val object_path = draft_blob_object_path_v1(root, "repo-alpha", "principal-1", request.content_sha256)

step("Replace the immutable object with bytes that fail its digest and verify refusal")
expect(file_write_bytes(object_path, "corrupted".bytes())).to_equal(true)
val get_result = scv_draft_blob_get_v1(root, scope, request.content_sha256)
val replay_result = scv_draft_blob_put_v1(root, scope, request)
expect(draft_blob_bytes_rejected_v1(get_result)).to_equal(true)
expect(draft_blob_rejected_v1(replay_result)).to_equal(true)
expect(receipt.state).to_equal("local_durable")

val err_msg = match get_result:
    case Ok(_): "unexpected_ok"
    case Err(e): e
val trace = protocol_trace(
    "scv-draft-store",
    "corrupt-detect-1",
    [protocol_frame(0, ProtocolDirection.server_to_client, "corrupt-detect-1", "store-1",
        "DRAFT-STORE/1.0 corrupt\r\nReplay-Rejected: true\r\n\r\n{err_msg}\r\n",
        "scv.draft.corrupt/1")]
)
val ev = trace_to_evidence(trace, "scv.draft.corrupt/1")
val spec = oracle_spec(
    "scv.draft.corrupt/1",
    [
        check_exact("response.start_line", "DRAFT-STORE/1.0 corrupt"),
        check_exact("response.headers.replay-rejected", "true"),
        check_exact("response.body.lines", "SCV_DRAFT_BLOB_INTEGRITY")
    ]
)
expect(compare_evidence(ev, spec).status).to_equal(EvidenceStatus.passed)
expect(dir_remove_all(root)).to_equal(true)
```

</details>

#### rejects a symlinked SCV storage ancestor

- Provide an outside target and a symlink used as the private store root
   - Text capture: after_step
   - Evidence: text output verified by 2 expected checks
   - Expected: dir_create(root + "/outside", false) is true
   - Expected: snapshot_symlink_create_nofollow_v1(root, root + "/store", "outside", 2) is true
- Attempt put through the symlinked ancestor and verify refusal
   - Text capture: after_step
   - Evidence: text output verified by 2 expected checks
   - Expected: draft_blob_rejected_v1(result) is true
   - Expected: dir_remove_all(root) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SCV-GATEWAY-DRAFT-001
step("Provide an outside target and a symlink used as the private store root")
val root = draft_blob_root_v1()
expect(dir_create(root + "/outside", false)).to_equal(true)
expect(snapshot_symlink_create_nofollow_v1(root, root + "/store", "outside", 2)).to_equal(true)
val scope = draft_blob_scope_v1("repo-alpha", "principal-1", true, true)
val request = draft_blob_request_v1("repo-alpha", "principal-1", "symlink", "private")

step("Attempt put through the symlinked ancestor and verify refusal")
val result = scv_draft_blob_put_v1(root + "/store", scope, request)
expect(draft_blob_rejected_v1(result)).to_equal(true)
expect(dir_remove_all(root)).to_equal(true)
```

</details>

#### never reports accepted when an intent has no verified object

- Retain a request intent on disk while omitting its content object
   - Text capture: after_step
   - Evidence: text output verified by 6 expected checks
   - Expected: dir_create(root + "/repositories", false) is true
   - Expected: dir_create(root + "/repositories/" + repo_hash, false) is true
   - Expected: dir_create(root + "/repositories/" + repo_hash + "/principals", false) is true
   - Expected: dir_create(scoped, false) is true
   - Expected: dir_create(request_dir, false) is true
   - Expected: file_write_bytes(request_dir + "/" + request_key + ".intent.sdn", intent.bytes()) is true
- Retry exact bytes after interrupted intent and verify recovery or explicit error
   - Text capture: after_step
   - Evidence: text output verified by 6 expected checks
   - Expected: receipt.state equals `local_durable`
   - Expected: receipt.content_sha256 equals `request.content_sha256`
   - Expected: receipt.byte_count equals `request.bytes.len()`
   - Expected: scv_draft_blob_get_v1(root, scope, request.content_sha256).unwrap() equals `request.bytes`
   - Expected: scv_draft_blob_put_v1(root, scope, request).unwrap() equals `receipt`
   - Expected: dir_remove_all(root) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 29 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SCV-GATEWAY-DRAFT-001
step("Retain a request intent on disk while omitting its content object")
val root = draft_blob_root_v1()
val scope = draft_blob_scope_v1("repo-alpha", "principal-1", true, true)
val request = draft_blob_request_v1("repo-alpha", "principal-1", "interrupted", "recover me")
val repo_hash = draft_blob_repository_path_v1("repo-alpha")
val principal_hash = draft_blob_principal_path_v1("principal-1")
val request_key = draft_blob_request_key_v1("repo-alpha", "principal-1", "interrupted")
val scoped = root + "/repositories/" + repo_hash + "/principals/" + principal_hash
val request_dir = scoped + "/requests"
expect(dir_create(root + "/repositories", false)).to_equal(true)
expect(dir_create(root + "/repositories/" + repo_hash, false)).to_equal(true)
expect(dir_create(root + "/repositories/" + repo_hash + "/principals", false)).to_equal(true)
expect(dir_create(scoped, false)).to_equal(true)
expect(dir_create(request_dir, false)).to_equal(true)
val intent = "version: 1\nrecord_type: draft_blob_request\nstate: intent\nrepository_id: repo-alpha\nprincipal_id: principal-1\nrequest_id: interrupted\ncontent_sha256: {request.content_sha256}\nbyte_count: {request.bytes.len()}\n"
expect(file_write_bytes(request_dir + "/" + request_key + ".intent.sdn", intent.bytes())).to_equal(true)

step("Retry exact bytes after interrupted intent and verify recovery or explicit error")
val result = scv_draft_blob_put_v1(root, scope, request)
match result:
    case Ok(receipt):
        expect(receipt.state).to_equal("local_durable")
        expect(receipt.content_sha256).to_equal(request.content_sha256)
        expect(receipt.byte_count).to_equal(request.bytes.len())
        expect(scv_draft_blob_get_v1(root, scope, request.content_sha256).unwrap()).to_equal(request.bytes)
        expect(scv_draft_blob_put_v1(root, scope, request).unwrap()).to_equal(receipt)
    case Err(_): expect(draft_blob_rejected_v1(result)).to_equal(true)
expect(dir_remove_all(root)).to_equal(true)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 14 |
| Active scenarios | 14 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


## Related Documentation

- **Requirements:** `doc/02_requirements/feature/scv_full_phase2_2026-10-27.md`
- **Plan:** `doc/03_plan/app/tools/scv_sdn_solver_gateway_master_plan_2026-10-26.md`
- **Design:** `doc/05_design/scv_gateway_native_draft_sync_v1_2026-10-27.md`
- **Research:** `doc/01_research/local/scv_full_phase2_2026-10-27.md`


</details>
