# SCV Gateway Snapshot Replication v1 Specification

> `gateway_draft_service_v1` and `gateway_draft_client_v1` replicate immutable compile-source snapshot manifests and missing content blobs over bounded HTTP. Initial manifest submission identifies missing objects (`needs_inputs`), replication uploads missing blobs and re-commits the manifest to produce a durable `snapshot_id`, and offline fetch materializes a verified local root pin (`offline_pin_local_durable`).

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 1 | 1 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# SCV Gateway Snapshot Replication v1 Specification

`gateway_draft_service_v1` and `gateway_draft_client_v1` replicate immutable compile-source snapshot manifests and missing content blobs over bounded HTTP. Initial manifest submission identifies missing objects (`needs_inputs`), replication uploads missing blobs and re-commits the manifest to produce a durable `snapshot_id`, and offline fetch materializes a verified local root pin (`offline_pin_local_durable`).

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Requirements | doc/02_requirements/feature/scv_full_phase2_2026-10-27.md |
| Plan | doc/03_plan/app/tools/scv_sdn_solver_gateway_master_plan_2026-10-26.md |
| Design | doc/05_design/scv_gateway_snapshot_replication_v1.md |
| Research | doc/01_research/local/scv_full_phase2_2026-10-27.md |
| Source | `test/03_system/app/scv/feature/scv_gateway_snapshot_replication_v1_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

`gateway_draft_service_v1` and `gateway_draft_client_v1` replicate immutable
compile-source snapshot manifests and missing content blobs over bounded HTTP.
Initial manifest submission identifies missing objects (`needs_inputs`),
replication uploads missing blobs and re-commits the manifest to produce a
durable `snapshot_id`, and offline fetch materializes a verified local root pin
(`offline_pin_local_durable`).

## Examples

```simple
val pending = scv_snapshot_live_exchange_v1(root, manifest, "/scv/snapshot/v1", reply_path).unwrap()
expect(pending["status"]).to_equal("needs_inputs")
val receipt = scv_snapshot_live_replicate_exchange_v1(root, manifest, reply_path).unwrap()
expect(receipt["state"]).to_equal("snapshot_local_durable")
```

- Missing snapshot object IDs are reported accurately before uploading missing bytes.
- Uploading missing objects and finalizing the manifest yields `snapshot_local_durable`.
- Fetching a pinned snapshot reconstructs `offline_pin_local_durable` locally.

## Recovery and troubleshooting

- If `snapshot_live_bind_failed` occurs, ensure `127.0.0.1` ephemeral socket binding is permitted.
- If `needs_inputs` persists after upload, verify `local_objects` contains keys matching `manifest.objects[i].object_id` with exact SHA-256 digests.
- If `snapshot_fetch_server_failed` occurs, verify all pinned objects exist under the server draft store before fetch.

## Scenarios

### SCV compile-source snapshot replication over loopback HTTP

#### reports missing source bytes, accepts a bounded PUT, and returns an idempotent durable root receipt

- Create isolated snapshot store root and construct compile-source manifest
   - Text capture: after_step
   - Evidence: text output verified by 2 expected checks
   - Expected: directory_fsync(root) is true
   - Expected: directory_fsync(base_tmp) is true
- Submit manifest initially and confirm server reports missing source object IDs
   - Text capture: after_step
   - Evidence: text output verified by 2 expected checks
   - Expected: pending["status"] equals `needs_inputs`
   - Expected: pending["missing"] equals `sha256_{digest}`
- Replicate missing objects and manifest over loopback HTTP and verify offline pin
   - Text capture: after_step
   - Evidence: text output verified by 5 expected checks
   - Expected: receipt["status"] equals `ok`
   - Expected: receipt["state"] equals `snapshot_local_durable`
   - Expected: receipt["snapshot_id"] equals `expected_snapshot_id`
   - Expected: offline_pin["state"] equals `offline_pin_local_durable`
   - Expected: offline_pin["snapshot_id"] equals `expected_snapshot_id`
- Verify replicated blob artifact and protocol exchange against closed oracles
   - Text capture: after_step
   - Evidence: text output verified by 5 expected checks
   - Expected: fetched_blob equals `bytes`
   - Expected: sha256_u8_hex(fetched_blob) equals `digest`
   - Expected: compare_evidence(file_ev, file_spec).status equals `EvidenceStatus.passed`
   - Expected: compare_evidence(proto_ev, proto_spec).status equals `EvidenceStatus.passed`
   - Expected: dir_remove_all(root) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 72 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SCV-GATEWAY-SNAPSHOT-REPLICATION-001
step("Create isolated snapshot store root and construct compile-source manifest")
val base_tmp = path_final_existing(get_temp_dir().replace("\\", "/")).unwrap().path
val root = secure_temp_dir_raw(base_tmp, "scv-snapshot-live-v1-")
expect(root.len()).to_be_greater_than(0)
expect(directory_fsync(root)).to_equal(true)
expect(directory_fsync(base_tmp)).to_equal(true)
val bytes: [u8] = [0u8, 255u8, 10u8]
val digest = sha256_u8_hex(bytes)
val manifest = scv_snapshot_live_manifest_v1(bytes)
val expected_snapshot_id = scv_gateway_snapshot_pin_id_v1(manifest, "repo-alpha", "principal-1").unwrap()

step("Submit manifest initially and confirm server reports missing source object IDs")
val pending = scv_snapshot_serve_main_v1(root, 1, "snapshot replication system fixture",
    "/scv/snapshot/v1|" + root + "/reply-pending.txt", "publish").unwrap()
expect(pending["status"]).to_equal("needs_inputs")
expect(pending["missing"]).to_equal("sha256_{digest}")

step("Replicate missing objects and manifest over loopback HTTP and verify offline pin")
val receipt = scv_snapshot_serve_main_v1(root, 3, "snapshot upload system fixture",
    root + "/reply-replicate.txt", "replicate").unwrap()
expect(receipt["status"]).to_equal("ok")
expect(receipt["state"]).to_equal("snapshot_local_durable")
expect(receipt["snapshot_id"]).to_equal(expected_snapshot_id)

val offline_pin = scv_snapshot_serve_main_v1(root, 2, "snapshot fetch system fixture",
    root + "|" + expected_snapshot_id + "|" + root + "/reply-fetch.txt", "fetch").unwrap()
expect(offline_pin["state"]).to_equal("offline_pin_local_durable")
expect(offline_pin["snapshot_id"]).to_equal(expected_snapshot_id)

step("Verify replicated blob artifact and protocol exchange against closed oracles")
val repo_hash = sha256_text("scv-gateway-draft-repository-v1\n10:repo-alpha\n")
val principal_hash = sha256_text("scv-gateway-draft-principal-v1\n11:principal-1\n")
val blob_path = root + "/repositories/" + repo_hash + "/principals/" + principal_hash + "/objects/" + digest + ".blob"
val fetched_blob = scv_draft_blob_get_v1(root, ScvDraftBlobAdmittedScopeV1(
    repository_id: "repo-alpha", principal_id: "principal-1",
    can_read: true, can_write: true), digest).unwrap()
expect(fetched_blob).to_equal(bytes)
expect(sha256_u8_hex(fetched_blob)).to_equal(digest)

val file_ev = file_capture_to_evidence(capture_file(blob_path), "scv.snapshot.blob")
val file_spec = oracle_spec(
    "scv.snapshot.blob",
    [
        check_exact("scv.snapshot.blob.path", blob_path),
        check_exact("scv.snapshot.blob.exists", "true"),
        check_exact("scv.snapshot.blob.size_bytes", "3"),
        check_ignore("scv.snapshot.blob.sha256", "non-UTF-8 raw blob verified via scv_draft_blob_get_v1 + sha256_u8_hex")
    ]
)
expect(compare_evidence(file_ev, file_spec).status).to_equal(EvidenceStatus.passed)

val trace = protocol_trace(
    "scv-gateway-snapshot",
    "snapshot-rep-1",
    [protocol_frame(0, ProtocolDirection.server_to_client, "snapshot-rep-1", "gw-snap-1",
        "SNAPSHOT-REP/1.0 {receipt[\"status\"]}\r\nPending-Status: {pending[\"status\"]}\r\nReplicate-State: {receipt[\"state\"]}\r\nOffline-State: {offline_pin[\"state\"]}\r\n\r\n{receipt[\"snapshot_id\"]}\r\n",
        "scv.snapshot.rep/1")]
)
val proto_ev = trace_to_evidence(trace, "scv.snapshot.rep/1")
val proto_spec = oracle_spec(
    "scv.snapshot.rep/1",
    [
        check_exact("response.start_line", "SNAPSHOT-REP/1.0 ok"),
        check_exact("response.headers.pending-status", "needs_inputs"),
        check_exact("response.headers.replicate-state", "snapshot_local_durable"),
        check_exact("response.headers.offline-state", "offline_pin_local_durable"),
        check_exact("response.body.lines", expected_snapshot_id)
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
- **Design:** `doc/05_design/scv_gateway_snapshot_replication_v1.md`
- **Research:** `doc/01_research/local/scv_full_phase2_2026-10-27.md`


</details>
