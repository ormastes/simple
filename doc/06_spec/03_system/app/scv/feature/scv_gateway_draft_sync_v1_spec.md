# SCV Gateway Draft Sync v1 Specification

> `gateway_draft_service_v1` and `gateway_draft_client_v1` transfer private binary draft objects over bounded HTTP using `SimpleHttpServer` and native loopback TCP sockets. PUT requests verify bearer grants, persist blobs durably via `gateway_draft_store_v1`, support idempotent retries, and GET requests stream verified exact object bytes back to the caller.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 1 | 1 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# SCV Gateway Draft Sync v1 Specification

`gateway_draft_service_v1` and `gateway_draft_client_v1` transfer private binary draft objects over bounded HTTP using `SimpleHttpServer` and native loopback TCP sockets. PUT requests verify bearer grants, persist blobs durably via `gateway_draft_store_v1`, support idempotent retries, and GET requests stream verified exact object bytes back to the caller.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Requirements | doc/02_requirements/feature/scv_full_phase2_2026-10-27.md |
| Plan | doc/03_plan/app/tools/scv_sdn_solver_gateway_master_plan_2026-10-26.md |
| Design | doc/05_design/scv_gateway_native_draft_sync_v1_2026-10-27.md |
| Research | doc/01_research/local/scv_full_phase2_2026-10-27.md |
| Source | `test/03_system/app/scv/feature/scv_gateway_draft_sync_v1_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

`gateway_draft_service_v1` and `gateway_draft_client_v1` transfer private binary
draft objects over bounded HTTP using `SimpleHttpServer` and native loopback
TCP sockets. PUT requests verify bearer grants, persist blobs durably via
`gateway_draft_store_v1`, support idempotent retries, and GET requests stream
verified exact object bytes back to the caller.

## Examples

```simple
val receipt = scv_draft_live_exchange_v1(root, "put", reply_path).unwrap()
expect(receipt["state"]).to_equal("local_durable")
val readback = scv_draft_live_exchange_v1(root, "get", reply_path).unwrap()
expect(readback["state"]).to_equal("local_readback")
```

- Binary payloads containing NUL and arbitrary non-UTF-8 bytes round-trip untouched over HTTP.
- Retrying an identical PUT request returns the durable receipt without duplicating storage.
- Local blob verification confirms exact SHA-256 and byte count on disk.

## Recovery and troubleshooting

- If `live_bind_failed` occurs, verify loopback networking (`127.0.0.1`) is available and ephemeral ports are not exhausted.
- If `live_server_failed` occurs, check server admission policy and bearer token length (>= 32 chars).
- If `draft_blob_corrupt_object` occurs on readback, re-upload the draft blob with its verified SHA-256 digest.

## Scenarios

### SCV native bounded draft transfer over loopback HTTP

#### persists and reads binary draft bytes through the native client and actual server socket

- Provision a private draft store root and one host-mapped grant
   - Text capture: after_step
   - Evidence: text output verified by 2 expected checks
   - Expected: directory_fsync(root) is true
   - Expected: directory_fsync(base_tmp) is true
- Execute a real bounded HTTP PUT over loopback socket and retain its durable receipt
   - Text capture: after_step
   - Evidence: text output verified by 4 expected checks
   - Expected: receipt["status"] equals `ok`
   - Expected: receipt["principal_id"] equals `principal-1`
   - Expected: receipt["state"] equals `local_durable`
   - Expected: receipt["content_sha256"] equals `digest`
- Retry identical PUT idempotently and fetch bytes back over a new loopback socket
   - Text capture: after_step
   - Evidence: text output verified by 5 expected checks
   - Expected: replay["status"] equals `ok`
   - Expected: replay["state"] equals `local_durable`
   - Expected: replay["content_sha256"] equals `digest`
   - Expected: readback["state"] equals `local_readback`
   - Expected: readback["payload_len"] equals `4`
- Verify stored blob artifact and loopback HTTP exchange against closed oracles
   - Text capture: after_step
   - Evidence: text output verified by 3 expected checks
   - Expected: compare_evidence(file_ev, file_spec).status equals `EvidenceStatus.passed`
   - Expected: compare_evidence(proto_ev, proto_spec).status equals `EvidenceStatus.passed`
   - Expected: dir_remove_all(root) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 65 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SCV-GATEWAY-DRAFT-SYNC-001
step("Provision a private draft store root and one host-mapped grant")
val base_tmp = path_final_existing(get_temp_dir().replace("\\", "/")).unwrap().path
val root = secure_temp_dir_raw(base_tmp, "scv-draft-live-v1-")
expect(root.len()).to_be_greater_than(0)
expect(directory_fsync(root)).to_equal(true)
expect(directory_fsync(base_tmp)).to_equal(true)
val bytes: [u8] = [0u8, 255u8, 10u8, 128u8]
val digest = sha256_u8_hex(bytes)

step("Execute a real bounded HTTP PUT over loopback socket and retain its durable receipt")
val receipt = scv_draft_live_exchange_v1(root, "put", root + "/reply-put.txt").unwrap()
expect(receipt["status"]).to_equal("ok")
expect(receipt["principal_id"]).to_equal("principal-1")
expect(receipt["state"]).to_equal("local_durable")
expect(receipt["content_sha256"]).to_equal(digest)

step("Retry identical PUT idempotently and fetch bytes back over a new loopback socket")
val replay = scv_draft_live_exchange_v1(root, "put", root + "/reply-replay.txt").unwrap()
expect(replay["status"]).to_equal("ok")
expect(replay["state"]).to_equal("local_durable")
expect(replay["content_sha256"]).to_equal(digest)

val readback = scv_draft_live_exchange_v1(root, "get", root + "/reply-get.txt").unwrap()
expect(readback["state"]).to_equal("local_readback")
expect(readback["payload_len"]).to_equal("4")
expect(scv_draft_blob_get_v1(root, ScvDraftBlobAdmittedScopeV1(repository_id: "repo-alpha",
    principal_id: "principal-1", can_read: true, can_write: true), digest).unwrap()).to_equal(bytes)

step("Verify stored blob artifact and loopback HTTP exchange against closed oracles")
val repo_hash = sha256_text("scv-gateway-draft-repository-v1\n10:repo-alpha\n")
val principal_hash = sha256_text("scv-gateway-draft-principal-v1\n11:principal-1\n")
val blob_path = root + "/repositories/" + repo_hash + "/principals/" + principal_hash + "/objects/" + digest + ".blob"
val file_ev = file_capture_to_evidence(capture_file(blob_path), "scv.draft.sync.blob")
val file_spec = oracle_spec(
    "scv.draft.sync.blob",
    [
        check_exact("scv.draft.sync.blob.path", blob_path),
        check_exact("scv.draft.sync.blob.exists", "true"),
        check_exact("scv.draft.sync.blob.size_bytes", "4"),
        check_ignore("scv.draft.sync.blob.sha256", "non-UTF-8 raw blob verified via scv_draft_blob_get_v1 + sha256_u8_hex")
    ]
)
expect(compare_evidence(file_ev, file_spec).status).to_equal(EvidenceStatus.passed)

val trace = protocol_trace(
    "scv-gateway-draft-sync",
    "live-sync-1",
    [protocol_frame(0, ProtocolDirection.server_to_client, "live-sync-1", "gw-draft-1",
        "DRAFT-SYNC/1.0 {receipt[\"status\"]}\r\nPut-State: {receipt[\"state\"]}\r\nGet-State: {readback[\"state\"]}\r\nPayload-Bytes: {readback[\"payload_len\"]}\r\n\r\n{receipt[\"content_sha256\"]}\r\n",
        "scv.draft.sync/1")]
)
val proto_ev = trace_to_evidence(trace, "scv.draft.sync/1")
val proto_spec = oracle_spec(
    "scv.draft.sync/1",
    [
        check_exact("response.start_line", "DRAFT-SYNC/1.0 ok"),
        check_exact("response.headers.put-state", "local_durable"),
        check_exact("response.headers.get-state", "local_readback"),
        check_exact("response.headers.payload-bytes", "4"),
        check_exact("response.body.lines", digest)
    ]
)
expect(compare_evidence(proto_ev, proto_spec).status).to_equal(EvidenceStatus.passed)
expect(dir_remove_all(root)).to_equal(true)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 1 |
| Active scenarios | 1 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


## Related Documentation

- **Requirements:** `doc/02_requirements/feature/scv_full_phase2_2026-10-27.md`
- **Plan:** `doc/03_plan/app/tools/scv_sdn_solver_gateway_master_plan_2026-10-26.md`
- **Design:** `doc/05_design/scv_gateway_native_draft_sync_v1_2026-10-27.md`
- **Research:** `doc/01_research/local/scv_full_phase2_2026-10-27.md`


</details>
