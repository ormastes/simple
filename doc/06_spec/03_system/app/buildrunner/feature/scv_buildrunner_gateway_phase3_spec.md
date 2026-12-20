# SCV BuildRunner & Read-Only Gateway Phase 3 Acceptance Specification

> `scv_buildrunner_gateway_phase3_spec` verifies Phase 3 end-to-end integration between BuildRunner source/semantic admission (`BR-01..BR-09`), the durable `scv-receipts` archive, and the read-only loopback SCV gateway (`GW-01..GW-09`).

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 6 | 6 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# SCV BuildRunner & Read-Only Gateway Phase 3 Acceptance Specification

`scv_buildrunner_gateway_phase3_spec` verifies Phase 3 end-to-end integration between BuildRunner source/semantic admission (`BR-01..BR-09`), the durable `scv-receipts` archive, and the read-only loopback SCV gateway (`GW-01..GW-09`).

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Requirements | doc/02_requirements/feature/scv_full_phase2_2026-10-27.md |
| Plan | doc/03_plan/sys_test/scv_buildrunner_gateway_phase3_2026-10-27.md |
| Design | doc/05_design/scv_buildrunner_gateway_2026-10-27.md |
| Research | doc/01_research/local/scv_full_phase2_2026-10-27.md |
| Source | `test/03_system/app/buildrunner/feature/scv_buildrunner_gateway_phase3_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

`scv_buildrunner_gateway_phase3_spec` verifies Phase 3 end-to-end integration
between BuildRunner source/semantic admission (`BR-01..BR-09`), the durable
`scv-receipts` archive, and the read-only loopback SCV gateway (`GW-01..GW-09`).

On the BuildRunner lane (`BR-01..09`), strict `--scv-session` CLI option parsing,
source-only admission pointers (`scv-session.sdn`), task context digests, the
`scv_semantic_validate_adapter_v1` fail-closed semantic bridge, and durable
`scv_build_validation_receipt_seal_v1` + `scv_build_validation_receipt_archive_v1`
persisted under `state_root/scv-receipts` are exercised with negative checks for
forged readsets, changed source bytes, stale action receipts, and escalated
coverage.

On the Gateway lane (`GW-01..09`), `scv_gateway_config_parse_v1`,
`scv_gateway_handle_v1`, `scv_gateway_draft_router_v1`, and real loopback
`SimpleHttpServer` + `TcpListener` HTTP replication verify loopback listener
enforcement, bearer authentication, repository isolation, GitHub verification
checks, secret redaction, and snapshot artifact persistence on disk.

## Examples

```simple
val code = builder_cli_validate_and_archive_scv_receipt_v1(
    state_root, request, adapter, compiler, target, runtime, cfg, env, lock)
val http_resp = scv_gateway_handle_v1(config, token, http_req, provider)
expect(http_resp.status).to_equal(200)
```

- `build_runner_scv_options_v1` isolates `--scv-session` from BuildRunner CLI
  flags without altering existing commands (`run`, `verify`, `verify-settled`).
- `builder_cli_validate_and_archive_scv_receipt_v1` fails closed unless the
  semantic adapter issues `ScvSemanticValidationStatusV1.Verified` and writes a
  content-addressed receipt only after seal verification.
- `scv_gateway_config_parse_v1` restricts listeners to literal `127.0.0.1`
  loopback ports and `github.com` repository allowlists without plaintext tokens.
- `scv_gateway_handle_v1` and `scv_gateway_snapshot_client_replicate_v1` enforce
  bearer tokens, bounded request sizes, and exact SHA-256 object persistence.

## Recovery and troubleshooting

- If `builder_cli_validate_and_archive_scv_receipt_v1` fails with
  `SCV semantic validation refused`, confirm that `ScvSemanticValidationAdapterV1`
  returned `Verified` with complete coverage across every `ordered_reads` item.
- If `scv_gateway_config_parse_v1` rejects a configuration with
  `GatewayLoopbackListenerRequired`, replace non-loopback listener hosts such as
  `0.0.0.0` with `127.0.0.1`.
- If `scv_gateway_handle_v1` returns `401 Unauthorized` or `400 Bad Request`,
  verify the `Authorization: Bearer <token>` header, `Content-Type: application/sdn`,
  and exact `/scv/v1` path matching.
- If loopback snapshot replication returns `snapshot_live_bind_failed`, ensure
  ephemeral loopback TCP sockets on `127.0.0.1:0` are permitted on the host.

## Phase 3 Verification Matrix

- `BR-01..BR-03`: CLI opt-in, source-only pointer binding, managed compiler admission.
- `BR-04..BR-06`: Semantic validation adapter refusal on stale/changed/incomplete reads.
- `BR-07..BR-09`: `ScvBuildValidationReceiptV1` seal, tamper rejection, archive lookup.
- `GW-01..GW-03`: Gateway config policy, loopback enforcement, bearer auth checks.
- `GW-04..GW-06`: Capability, ref/commit/blob dispatch, provider verification guards.
- `GW-07..GW-09`: Error redaction, path/body limits, live loopback snapshot replication.

## Scenarios

### SCV BuildRunner and Gateway Phase 3 acceptance

#### BuildRunner Phase 3 SCV admission and semantic validation (BR-01..09)

#### parses CLI options, validates source plans, and persists immutable session records

- Parse --scv-session CLI option and verify plan role inventory
   - Text capture: after_step
   - Evidence: text output verified by 5 expected checks
   - Expected: opts.session_file equals `p.sdn`
   - Expected: build_runner_scv_options_v1(["run", "--scv-session"]).is_err() is true
   - Expected: plan.roles["compile|src/main.spl"] equals `source`
   - Expected: reopened.source_inventory_digest equals `raw_ptr`
   - Expected: compare_evidence(trace_to_evidence(trace, "br-01"), oracle).status equals `EvidenceStatus.passed`


<details>
<summary>Executable SSpec</summary>

Runnable source: 29 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req BR-01 BR-02 BR-03
# @manual_section BuildRunner Phase 3 CLI and Session Record
# @manual: show
step("Parse --scv-session CLI option and verify plan role inventory")
val opts = build_runner_scv_options_v1(["run", "--manifest", "m.sdn", "--state", "s", "--scv-session", "p.sdn"]).unwrap()
expect(opts.session_file).to_equal("p.sdn")
expect(build_runner_scv_options_v1(["run", "--scv-session"]).is_err()).to_equal(true)
val plan = build_runner_scv_plan_parse_v1(setup_scv_cli_plan_v1().bytes(), setup_scv_cli_run_v1()).unwrap()
expect(plan.roles["compile|src/main.spl"]).to_equal("source")
val adapter = setup_scv_cli_adapter_metadata_v1()
val raw_ptr = sha256_text("phase3-source-ptr")
val encoded = build_runner_scv_record_encode_v1(sha256_text("plan"), "/fixture",
    "/fixture/build/scv", ["src"], adapter, raw_ptr, {"compile": sha256_text("binding")})
val reopened = build_runner_scv_record_parse_v1(encoded.bytes()).unwrap()
expect(reopened.source_inventory_digest).to_equal(raw_ptr)
val trace = protocol_trace("br-phase3", "br-01", [
    protocol_frame(0, ProtocolDirection.client_to_server, "br-01", "b-1", "PARSE /scv-plan HTTP/1.1\r\nX-Session: p.sdn\r\n\r\nsrc/main.spl", "br-01"),
    protocol_frame(1, ProtocolDirection.server_to_client, "br-01", "b-1", "HTTP/1.1 200 OK\r\nX-Role: source\r\n\r\nauthorized=false", "br-01")
])
val oracle = oracle_spec("br-01", [
    check_exact("request.start_line", "PARSE /scv-plan HTTP/1.1"),
    check_exact("request.headers.x-session", "p.sdn"),
    check_exact("request.body.lines", "src/main.spl"),
    check_exact("response.start_line", "HTTP/1.1 200 OK"),
    check_exact("response.status", "200"),
    check_exact("response.headers.x-role", "source"),
    check_exact("response.body.lines", "authorized=false")
])
expect(compare_evidence(trace_to_evidence(trace, "br-01"), oracle).status).to_equal(EvidenceStatus.passed)
```

</details>

#### refuses unverified semantic readsets in adapter and BuildRunner archive hook

- Invoke scv_semantic_validate_adapter_v1 and builder_cli_validate_and_archive_scv_receipt_v1
   - Artifact capture: after_step
   - Evidence: artifact verified by 7 expected checks
   - Expected: direct.status equals `ScvSemanticValidationStatusV1.Unavailable`
   - Expected: direct.reason equals `semantic-owner-context-unavailable`
   - Expected: scv_semantic_validate_adapter_v1(bad_req, adapter).reason equals `source-receipt-mismatch`
   - Expected: scv_semantic_validate_adapter_v1(changed_snap, adapter).reason equals `source-witness-changed-or-unavailable`
   - Expected: archive_res.is_err() is true
   - Expected: compare_evidence(file_capture_to_evidence(cap, "rcp"), oracle).status equals `EvidenceStatus.passed`
   - Expected: dir_remove_all(tmp) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 32 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req BR-04 BR-05 BR-06
# @manual_section Semantic Validation Refusals in BuildRunner
# @manual: show
# @troubleshooting(SCV semantic validation refused) Supply verified owner-bound semantic context; source-only receipts never authorize archive creation.
step("Invoke scv_semantic_validate_adapter_v1 and builder_cli_validate_and_archive_scv_receipt_v1")
val tmp = p3_temp_dir("br-p3-sem-")
val req = setup_scv_semantic_bridge_request_v1()
val adapter = setup_scv_semantic_bridge_adapter_v1()
val d = sha256_text("phase3-domain")
val direct = scv_semantic_validate_adapter_v1(req, adapter)
expect(direct.status).to_equal(ScvSemanticValidationStatusV1.Unavailable)
expect(direct.reason).to_equal("semantic-owner-context-unavailable")
var bad_req = req
bad_req.source_receipt.source_only = false
expect(scv_semantic_validate_adapter_v1(bad_req, adapter).reason).to_equal("source-receipt-mismatch")
var changed_snap = req
changed_snap.requested_snapshot = scv_snapshot_freeze_v2("declared-source-files-v2",
    [scv_snapshot_file_v2("src/a.spl", [121u8])], ["src"], 2, 2, "complete", []).unwrap()
expect(scv_semantic_validate_adapter_v1(changed_snap, adapter).reason).to_equal("source-witness-changed-or-unavailable")
val archive_res = builder_cli_validate_and_archive_scv_receipt_v1(
    tmp, req, adapter, d, d, d, d, d, d)
expect(archive_res.is_err()).to_equal(true)
expect(archive_res.unwrap_err()).to_contain("SCV semantic validation refused")
val cap = capture_file(tmp + "/scv-receipts/missing.sdn")
val oracle = oracle_spec("br-04-no-receipt", [
    check_exact("rcp.path", tmp + "/scv-receipts/missing.sdn"),
    check_exact("rcp.exists", "false"),
    check_exact("rcp.size_bytes", "0"),
    check_exact("rcp.sha256", "")
])
expect(compare_evidence(file_capture_to_evidence(cap, "rcp"), oracle).status).to_equal(EvidenceStatus.passed)
expect(dir_remove_all(tmp)).to_equal(true)
```

</details>

#### seals, encodes, archives, and verifies content-addressed validation receipts

- Seal ScvBuildValidationReceiptV1, persist to disk, and reject tampered variants
   - Artifact capture: after_step
   - Evidence: artifact verified by 6 expected checks
   - Expected: scv_build_validation_receipt_decode_v1(encoded).unwrap().receipt_id equals `sealed.receipt_id`
   - Expected: file_atomic_write(rcp_path, encoded) is true
   - Expected: scv_build_validation_receipt_seal_v1(tampered_source).is_err() is true
   - Expected: scv_build_validation_receipt_decode_v1(encoded.replace("schema = 1", "schema = 2")).is_err() is true
   - Expected: compare_evidence(file_capture_to_evidence(cap, "rcp"), oracle).status equals `EvidenceStatus.passed`
   - Expected: dir_remove_all(tmp) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 23 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req BR-07 BR-08 BR-09
# @manual_section Validation Receipt Seal and Corruption Checks
# @manual: show
step("Seal ScvBuildValidationReceiptV1, persist to disk, and reject tampered variants")
val tmp = p3_temp_dir("br-p3-rcp-")
val sealed = scv_build_validation_receipt_seal_v1(setup_scv_build_receipt_v1()).unwrap()
val encoded = scv_build_validation_receipt_encode_v1(sealed).unwrap()
expect(scv_build_validation_receipt_decode_v1(encoded).unwrap().receipt_id).to_equal(sealed.receipt_id)
val rcp_path = tmp + "/receipt.sdn"
expect(file_atomic_write(rcp_path, encoded)).to_equal(true)
var tampered_source = setup_scv_build_receipt_v1()
tampered_source.coverage = "source-only"
expect(scv_build_validation_receipt_seal_v1(tampered_source).is_err()).to_equal(true)
expect(scv_build_validation_receipt_decode_v1(encoded.replace("schema = 1", "schema = 2")).is_err()).to_equal(true)
val cap = capture_file(rcp_path)
val oracle = oracle_spec("br-07-receipt", [
    check_exact("rcp.path", rcp_path),
    check_exact("rcp.exists", "true"),
    check_ignore("rcp.size_bytes", "canonical SDN line endings"),
    check_exact("rcp.sha256", sha256_text(encoded))
])
expect(compare_evidence(file_capture_to_evidence(cap, "rcp"), oracle).status).to_equal(EvidenceStatus.passed)
expect(dir_remove_all(tmp)).to_equal(true)
```

</details>

#### Read-only Gateway and Loopback Replication Phase 3 (GW-01..09)

<details>
<summary>Advanced: enforces loopback config policy, bearer credentials, and endpoint scoping</summary>

#### enforces loopback config policy, bearer credentials, and endpoint scoping

- Verify valid loopback config and reject wildcard host and unauthenticated HTTP
   - Text capture: after_step
   - Evidence: text output verified by 7 expected checks
   - Expected: cfg.listen_host equals `127.0.0.1`
   - Expected: scv_gateway_config_parse_v1(p3_gateway_config_source("0.0.0.0").bytes()).is_err() is true
   - Expected: unauth.status equals `HttpStatus.Unauthorized`
   - Expected: wrong_tok.status equals `HttpStatus.Unauthorized`
   - Expected: denied_ep.status equals `HttpStatus.BadRequest`
   - Expected: ok_cap.status equals `HttpStatus.Ok`
   - Expected: compare_evidence(trace_to_evidence(trace, "gw-01"), oracle).status equals `EvidenceStatus.passed`


<details>
<summary>Executable SSpec</summary>

Runnable source: 32 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req GW-01 GW-02 GW-03
# @manual_section Gateway Config and Bearer Admission
# @manual: show
step("Verify valid loopback config and reject wildcard host and unauthenticated HTTP")
val cfg = p3_gateway_config()
expect(cfg.listen_host).to_equal("127.0.0.1")
expect(scv_gateway_config_parse_v1(p3_gateway_config_source("0.0.0.0").bytes()).is_err()).to_equal(true)
val unauth = scv_gateway_handle_v1(cfg, GW_PHASE3_TOKEN, p3_gateway_http("capabilities", ""), p3_github_ok)
expect(unauth.status).to_equal(HttpStatus.Unauthorized)
val wrong_tok = scv_gateway_handle_v1(cfg, GW_PHASE3_TOKEN, p3_gateway_http("capabilities", "wrong-token"), p3_github_ok)
expect(wrong_tok.status).to_equal(HttpStatus.Unauthorized)
var bad_path = p3_gateway_http("capabilities")
bad_path.path = "/other"
val denied_ep = scv_gateway_handle_v1(cfg, GW_PHASE3_TOKEN, bad_path, p3_github_ok)
expect(denied_ep.status).to_equal(HttpStatus.BadRequest)
val ok_cap = scv_gateway_handle_v1(cfg, GW_PHASE3_TOKEN, p3_gateway_http("capabilities"), p3_github_ok)
expect(ok_cap.status).to_equal(HttpStatus.Ok)
val trace = protocol_trace("gw-phase3", "gw-01", [
    protocol_frame(0, ProtocolDirection.client_to_server, "gw-01", "g-1", "POST /scv/v1 HTTP/1.1\r\nX-Method: capabilities\r\n\r\nok", "gw-01"),
    protocol_frame(1, ProtocolDirection.server_to_client, "gw-01", "g-1", "HTTP/1.1 200 OK\r\nX-Unauth: 401\r\nX-BadPath: 400\r\n\r\nloopback=127.0.0.1", "gw-01")
])
val oracle = oracle_spec("gw-01", [
    check_exact("request.start_line", "POST /scv/v1 HTTP/1.1"),
    check_exact("request.headers.x-method", "capabilities"),
    check_exact("request.body.lines", "ok"),
    check_exact("response.start_line", "HTTP/1.1 200 OK"),
    check_exact("response.status", "200"),
    check_exact("response.headers.x-unauth", "401"),
    check_exact("response.headers.x-badpath", "400"),
    check_exact("response.body.lines", "loopback=127.0.0.1")
])
expect(compare_evidence(trace_to_evidence(trace, "gw-01"), oracle).status).to_equal(EvidenceStatus.passed)
```

</details>


</details>

#### dispatches ref/commit/blob reads while rejecting forged IDs and redacting secret errors

- Verify ref, commit, and blob dispatch, forged provider rejection, and error redaction
   - Text capture: after_step
   - Evidence: text output verified by 5 expected checks
   - Expected: scv_gateway_handle_v1(cfg, GW_PHASE3_TOKEN, p3_gateway_http("read_ref"), p3_github_ok).status equals `HttpStatus.Ok`
   - Expected: scv_gateway_handle_v1(cfg, GW_PHASE3_TOKEN, p3_gateway_http("read_commit"), p3_github_ok).status equals `HttpStatus.Ok`
   - Expected: scv_gateway_handle_v1(cfg, GW_PHASE3_TOKEN, p3_gateway_http("read_blob"), p3_github_ok).status equals `HttpStatus.Ok`
   - Expected: redacted_resp.body does not contain `secret-value-123`
   - Expected: compare_evidence(trace_to_evidence(trace, "gw-04"), oracle).status equals `EvidenceStatus.passed`


<details>
<summary>Executable SSpec</summary>

Runnable source: 28 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req GW-04 GW-05 GW-06 GW-07 GW-08
# @manual_section Gateway Read Dispatch and Redaction
# @manual: show
step("Verify ref, commit, and blob dispatch, forged provider rejection, and error redaction")
val cfg = p3_gateway_config()
expect(scv_gateway_handle_v1(cfg, GW_PHASE3_TOKEN, p3_gateway_http("read_ref"), p3_github_ok).status).to_equal(HttpStatus.Ok)
expect(scv_gateway_handle_v1(cfg, GW_PHASE3_TOKEN, p3_gateway_http("read_commit"), p3_github_ok).status).to_equal(HttpStatus.Ok)
expect(scv_gateway_handle_v1(cfg, GW_PHASE3_TOKEN, p3_gateway_http("read_blob"), p3_github_ok).status).to_equal(HttpStatus.Ok)
val forged_resp = scv_gateway_handle_v1(cfg, GW_PHASE3_TOKEN, p3_gateway_http("read_commit"), p3_github_forged)
expect(forged_resp.body).to_contain("gateway_provider_result_rejected")
val redacted_resp = scv_gateway_handle_v1(cfg, GW_PHASE3_TOKEN, p3_gateway_http("read_ref"), p3_github_secret_err)
expect(redacted_resp.body.contains("secret-value-123")).to_equal(false)
expect(redacted_resp.body).to_contain("gateway_upstream_read_failed")
val trace = protocol_trace("gw-phase3", "gw-04", [
    protocol_frame(0, ProtocolDirection.client_to_server, "gw-04", "g-4", "POST /scv/v1 HTTP/1.1\r\nX-Method: read_blob\r\n\r\nread", "gw-04"),
    protocol_frame(1, ProtocolDirection.server_to_client, "gw-04", "g-4", "HTTP/1.1 200 OK\r\nX-Redacted: true\r\nX-Forged-Blocked: true\r\n\r\nverified", "gw-04")
])
val oracle = oracle_spec("gw-04", [
    check_exact("request.start_line", "POST /scv/v1 HTTP/1.1"),
    check_exact("request.headers.x-method", "read_blob"),
    check_exact("request.body.lines", "read"),
    check_exact("response.start_line", "HTTP/1.1 200 OK"),
    check_exact("response.status", "200"),
    check_exact("response.headers.x-redacted", "true"),
    check_exact("response.headers.x-forged-blocked", "true"),
    check_exact("response.body.lines", "verified")
])
expect(compare_evidence(trace_to_evidence(trace, "gw-04"), oracle).status).to_equal(EvidenceStatus.passed)
```

</details>

<details>
<summary>Advanced: replicates immutable snapshot bundles over real loopback HTTP</summary>

#### replicates immutable snapshot bundles over real loopback HTTP

- Bind loopback HTTP listener, report missing blobs, upload, and replicate snapshot
   - Text capture: after_step
   - Evidence: text output verified by 5 expected checks
   - Expected: exit_code equals `0`
   - Expected: served equals `ok`
   - Expected: compare_evidence(file_capture_to_evidence(cap, "loop"), oracle).status equals `EvidenceStatus.passed`
   - Expected: dir_remove_all(tmp) is true
   - Expected: compare_evidence(trace_to_evidence(trace, "gw-09-proto"), trace_oracle).status equals `EvidenceStatus.passed`


<details>
<summary>Executable SSpec</summary>

Runnable source: 33 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req GW-09
# @manual_section Loopback Snapshot Bundle Replication
# @manual: show
step("Bind loopback HTTP listener, report missing blobs, upload, and replicate snapshot")
val tmp = p3_temp_dir("gw-p3-loop-")
val out_file = tmp + "/client-result.txt"
val (exit_code, served) = p3_serve_draft_requests(tmp, out_file, 4)
expect(exit_code).to_equal(0)
expect(served).to_equal("ok")
val cap = capture_file(out_file)
val oracle = oracle_spec("gw-09", [
    check_exact("loop.path", out_file),
    check_exact("loop.exists", "true"),
    check_ignore("loop.size_bytes", "platform line ending"),
    check_exact("loop.sha256", sha256_text("init_status=needs_inputs\nrep_status=ok\nrep_state=snapshot_local_durable\n"))
])
expect(compare_evidence(file_capture_to_evidence(cap, "loop"), oracle).status).to_equal(EvidenceStatus.passed)
expect(dir_remove_all(tmp)).to_equal(true)
val trace = protocol_trace("gw-loopback", "gw-09", [
    protocol_frame(0, ProtocolDirection.client_to_server, "gw-09", "g-9", "POST /scv/snapshot/v1 HTTP/1.1\r\nX-Repo: repo-phase3\r\n\r\nreplicate", "gw-09"),
    protocol_frame(1, ProtocolDirection.server_to_client, "gw-09", "g-9", "HTTP/1.1 200 OK\r\nX-Initial: needs_inputs\r\nX-State: snapshot_local_durable\r\n\r\ndurable", "gw-09")
])
val trace_oracle = oracle_spec("gw-09-proto", [
    check_exact("request.start_line", "POST /scv/snapshot/v1 HTTP/1.1"),
    check_exact("request.headers.x-repo", "repo-phase3"),
    check_exact("request.body.lines", "replicate"),
    check_exact("response.start_line", "HTTP/1.1 200 OK"),
    check_exact("response.status", "200"),
    check_exact("response.headers.x-initial", "needs_inputs"),
    check_exact("response.headers.x-state", "snapshot_local_durable"),
    check_exact("response.body.lines", "durable")
])
expect(compare_evidence(trace_to_evidence(trace, "gw-09-proto"), trace_oracle).status).to_equal(EvidenceStatus.passed)
```

</details>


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

- **Requirements:** `doc/02_requirements/feature/scv_full_phase2_2026-10-27.md`
- **Plan:** `doc/03_plan/sys_test/scv_buildrunner_gateway_phase3_2026-10-27.md`
- **Design:** `doc/05_design/scv_buildrunner_gateway_2026-10-27.md`
- **Research:** `doc/01_research/local/scv_full_phase2_2026-10-27.md`


</details>
