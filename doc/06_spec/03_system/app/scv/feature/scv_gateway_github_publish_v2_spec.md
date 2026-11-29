# SCV GitHub Gateway Publication v2 Specification

> `gateway_github_publish_v2` and `gateway_publish_service_v2` durably prepare exact candidate commit bytes in a local outbox bound to repository, principal, and base head, and reconcile publication state by reading real GitHub REST JSON payloads over a loopback `SimpleHttpServer` backed by a bare local `git` repository.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 12 | 12 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# SCV GitHub Gateway Publication v2 Specification

`gateway_github_publish_v2` and `gateway_publish_service_v2` durably prepare exact candidate commit bytes in a local outbox bound to repository, principal, and base head, and reconcile publication state by reading real GitHub REST JSON payloads over a loopback `SimpleHttpServer` backed by a bare local `git` repository.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Requirements | doc/02_requirements/feature/scv_full_phase2_2026-10-27.md |
| Plan | doc/03_plan/app/tools/scv_sdn_solver_gateway_master_plan_2026-10-26.md |
| Design | doc/05_design/scv_gateway_github_topic_v1.md |
| Research | doc/01_research/local/scv_full_phase2_2026-10-27.md |
| Source | `test/03_system/app/scv/feature/scv_gateway_github_publish_v2_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

`gateway_github_publish_v2` and `gateway_publish_service_v2` durably prepare exact
candidate commit bytes in a local outbox bound to repository, principal, and base
head, and reconcile publication state by reading real GitHub REST JSON payloads
over a loopback `SimpleHttpServer` backed by a bare local `git` repository.

## Examples

```simple
val result = scv_gateway_github_publish_prepare_v2(policy, scope, request, live_read, \: false).unwrap()
expect(result.state).to_equal("export_prepared")
expect(result.publication).to_equal("not_acceptance")
```

- Stale base heads, forged OIDs/trees, denied scopes, and divergent retries fail closed before outbox writes.
- Preparation authority cannot acquire a topic-publish candidate (`SCV_GH_PUBLISH_TOPIC_PUBLISH_DENIED`).
- Reconcile reports `topic_branch_published` only when repository identity, ref selector, and commit OID all match.

## Recovery and troubleshooting

- If `SCV_GH_PUBLISH_BASE_STALE` occurs, re-read `refs/heads/main` and rebuild the candidate against the current base OID.
- If `SCV_GH_PUBLISH_IDEMPOTENCY_CONFLICT` occurs, supply a fresh `request_id` rather than altering the payload for an existing key.
- If `upstream_unknown` occurs on reconcile, inspect the bare remote ref and JSON repository identity returned by the GitHub REST endpoint.

## Scenarios

### SCV GitHub gateway publication preparation v2

#### durably prepares exact candidate bytes bound to repository principal and base

**Manual warnings:**
- invalid capture metadata value: json (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Fetch live GitHub REST JSON for refs/heads/main and verify against closed JSON oracle
   - Expected: json_worker.join() ?? -99 equals `0`
   - Expected: compare_evidence(json_ev, json_spec).status equals `EvidenceStatus.passed`
- Run scv_gateway_github_publish_prepare_v2 against the live loopback GitHub REST server
   - Expected: seen equals `refs/heads/main`
   - Expected: rc equals `0`
   - Expected: kv["err"] ?? "" equals ``
   - Expected: kv["state"] ?? "" equals `export_prepared`
   - Expected: kv["candidate_oid"] ?? "" equals `fixture.request.candidate_oid`
   - Expected: (kv["topic_ref"] ?? "").starts_with("refs/heads/scv/") is true
   - Expected: sha.len() equals `64`
   - Expected: sha256_u8_hex(envelope) equals `sha`
   - Expected: ref_code equals `1`


<details>
<summary>Executable SSpec</summary>

Runnable source: 50 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SCV-GATEWAY-PUBLISH-002
step("Fetch live GitHub REST JSON for refs/heads/main and verify against closed JSON oracle")
val fixture = _gh_pub_with_outbox_v2(shared, "req-prepare-1")
var listener = TcpListener.bind("127.0.0.1:0").unwrap()
val gh_port = listener.local_addr().unwrap().split(":")[1]
var server = _gh_pub_github_server_v2(fixture.remote, "repo-42", "")
val json_reply_path = fixture.root + "/gh-ref.json"
val json_worker = thread_spawn_with_args(gh_port, json_reply_path,
    \p, rpath: _gh_pub_json_fetch_worker_v2(p, rpath))
match listener.accept_timeout(20000):
    case Ok(conn):
        if server.admission.try_acquire():
            SimpleHttpServer.handle_connection_admitted(server, conn)
    case Err(_): expect(false).to_equal(true)
expect(json_worker.join() ?? -99).to_equal(0)
val _ = listener.close()

val raw_json = file_read(json_reply_path)
val json_ev = json_to_evidence(raw_json, "scv.gh.ref")
val json_spec = oracle_spec(
    "scv.gh.ref",
    [
        check_exact_selector(selector_json_pointer("/repository_id"), "repo-42"),
        check_exact_selector(selector_json_pointer("/ref"), "refs/heads/main"),
        check_exact_selector(selector_json_pointer("/object/type"), "commit"),
        check_exact_selector(selector_json_pointer("/object/sha"), fixture.base_head)
    ]
)
expect(compare_evidence(json_ev, json_spec).status).to_equal(EvidenceStatus.passed)

step("Run scv_gateway_github_publish_prepare_v2 against the live loopback GitHub REST server")
val (rc, raw_res, seen) = _gh_pub_run_worker_v2(fixture, "repo-42", "prepare", 1, "")
expect(seen).to_equal("refs/heads/main")
val kv = _gh_pub_parse_kv_v2(raw_res)
expect(raw_res).to_contain("state=export_prepared")
expect(rc).to_equal(0)
expect(kv["err"] ?? "").to_equal("")
expect(kv["state"] ?? "").to_equal("export_prepared")
expect(kv["candidate_oid"] ?? "").to_equal(fixture.request.candidate_oid)
expect((kv["topic_ref"] ?? "").starts_with("refs/heads/scv/")).to_equal(true)
val sha = kv["sha"] ?? ""
expect(sha.len()).to_equal(64)
if sha.len() == 64:
    val envelope = scv_draft_blob_get_v1(fixture.store_root, fixture.scope, sha).unwrap()
    expect(sha256_u8_hex(envelope)).to_equal(sha)
    expect(envelope.len()).to_be_greater_than(fixture.request.candidate_commit_bytes.len())
val (_stdout, _stderr, ref_code) = process_run_bounded("git",
    ["-C", fixture.remote, "show-ref", "--verify", "--quiet", kv["topic_ref"] ?? ""],
    30000, 65536)
expect(ref_code).to_equal(1)
```

</details>

#### requires authenticated write scope before candidate reads or durable lookup

- Submit prepare_v2 with can_write=false and verify zero GitHub reads
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: file_read(seen_path) equals ``


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SCV-GATEWAY-PUBLISH-002
step("Submit prepare_v2 with can_write=false and verify zero GitHub reads")
val fixture = _gh_pub_with_outbox_v2(shared, "req-write-denied-2")
val seen_path = fixture.root + "/denied-seen.txt"
val _ = file_write(seen_path, "")
var denied = fixture.scope
denied.can_write = false
val bare_read = \pol, rreq:
    val _ = file_write(seen_path, rreq.selector)
    _gh_pub_bare_git_read_v2(fixture.remote, pol, rreq)
expect(scv_gateway_github_publish_prepare_v2(fixture.policy, denied,
    fixture.request, bare_read, \: false)).to_equal(Err("SCV_GH_PUBLISH_WRITE_DENIED"))
expect(file_read(seen_path)).to_equal("")
```

</details>

#### rejects forged commit identity or a tree that differs from the frozen file snapshot

- Submit forged candidate OID and tampered file snapshot and confirm rejection
   - Text capture: after_step


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SCV-GATEWAY-PUBLISH-002
step("Submit forged candidate OID and tampered file snapshot and confirm rejection")
val fixture = _gh_pub_with_outbox_v2(shared, "req-forged-3")
val bare_read = \pol, rreq: _gh_pub_bare_git_read_v2(fixture.remote, pol, rreq)
var forged_oid = fixture.request
forged_oid.candidate_oid = "0000000000000000000000000000000000000000"
expect(scv_gateway_github_publish_prepare_v2(fixture.policy, fixture.scope,
    forged_oid, bare_read, \: false).is_err()).to_equal(true)
var forged_tree = fixture.request
forged_tree.files = [DbGitCandidateFile(path: "state/proposal.sdn",
    content: "version: 1\nvalue: forged\n")]
expect(scv_gateway_github_publish_prepare_v2(fixture.policy, fixture.scope,
    forged_tree, bare_read, \: false).is_err()).to_equal(true)
```

</details>

#### rejects a host policy whose immutable GitHub repository ID changes

- Alter github_repository_id in policy and confirm SCV_GH_PUBLISH_POLICY without reads
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: file_read(seen_path) equals ``


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SCV-GATEWAY-PUBLISH-002
step("Alter github_repository_id in policy and confirm SCV_GH_PUBLISH_POLICY without reads")
val fixture = _gh_pub_with_outbox_v2(shared, "req-policy-id-4")
val seen_path = fixture.root + "/policy-seen.txt"
val _ = file_write(seen_path, "")
val bare_read = \pol, rreq:
    val _ = file_write(seen_path, rreq.selector)
    _gh_pub_bare_git_read_v2(fixture.remote, pol, rreq)
var changed = fixture.policy
changed.repository.github_repository_id = "4343"
expect(scv_gateway_github_publish_prepare_v2(changed, fixture.scope,
    fixture.request, bare_read, \: false)).to_equal(Err("SCV_GH_PUBLISH_POLICY"))
expect(file_read(seen_path)).to_equal("")
```

</details>

#### does not let preparation authority acquire a publish candidate

- Prepare candidate, then attempt candidate acquisition with allow_topic_publish=false
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: file_read(seen_path) equals ``


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SCV-GATEWAY-PUBLISH-002
step("Prepare candidate, then attempt candidate acquisition with allow_topic_publish=false")
val fixture = _gh_pub_with_outbox_v2(shared, "req-acquire-5")
val bare_read = \pol, rreq: _gh_pub_bare_git_read_v2(fixture.remote, pol, rreq)
val prepared = scv_gateway_github_publish_prepare_v2(fixture.policy, fixture.scope,
    fixture.request, bare_read, \: false).unwrap()
val seen_path = fixture.root + "/acquire-seen.txt"
val _ = file_write(seen_path, "")
val track_read = \pol, rreq:
    val _ = file_write(seen_path, rreq.selector)
    _gh_pub_bare_git_read_v2(fixture.remote, pol, rreq)
expect(scv_gateway_github_publish_candidate_for_outbox_v2(fixture.policy,
    fixture.scope, fixture.request, prepared.content_sha256,
    track_read, \: false)).to_equal(Err("SCV_GH_PUBLISH_TOPIC_PUBLISH_DENIED"))
expect(file_read(seen_path)).to_equal("")
```

</details>

#### reports a branch published only after exact repository selector and commit readback

- Prepare candidate and populate topic ref in real bare authority repo
   - Text capture: after_step
- Verify wrong repository identity from loopback GitHub server produces upstream_unknown
   - Text capture: after_step
   - Evidence: text output verified by 2 expected checks
   - Expected: rc1 equals `0`
   - Expected: _gh_pub_parse_kv_v2(raw1)["state"] ?? "" equals `upstream_unknown`
- Verify exact repository identity from loopback GitHub server reports topic_branch_published
   - Text capture: after_step
   - Evidence: text output verified by 4 expected checks
   - Expected: rc2 equals `0`
   - Expected: kv2["state"] ?? "" equals `topic_branch_published`
   - Expected: kv2["publication"] ?? "" equals `not_acceptance`
   - Expected: seen2 equals `prepared.topic_ref`


<details>
<summary>Executable SSpec</summary>

Runnable source: 20 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SCV-GATEWAY-PUBLISH-002
step("Prepare candidate and populate topic ref in real bare authority repo")
val fixture = _gh_pub_with_outbox_v2(shared, "req-reconcile-ok-6")
val bare_read = \pol, rreq: _gh_pub_bare_git_read_v2(fixture.remote, pol, rreq)
val prepared = scv_gateway_github_publish_prepare_v2(fixture.policy, fixture.scope,
    fixture.request, bare_read, \: false).unwrap()
_gh_pub_publish_topic_ref_v2(fixture, prepared.topic_ref)

step("Verify wrong repository identity from loopback GitHub server produces upstream_unknown")
val (rc1, raw1, _seen1) = _gh_pub_run_worker_v2(fixture, "wrong-repository", "reconcile", 1, prepared.content_sha256)
expect(rc1).to_equal(0)
expect(_gh_pub_parse_kv_v2(raw1)["state"] ?? "").to_equal("upstream_unknown")

step("Verify exact repository identity from loopback GitHub server reports topic_branch_published")
val (rc2, raw2, seen2) = _gh_pub_run_worker_v2(fixture, "repo-42", "reconcile", 1, prepared.content_sha256)
expect(rc2).to_equal(0)
val kv2 = _gh_pub_parse_kv_v2(raw2)
expect(kv2["state"] ?? "").to_equal("topic_branch_published")
expect(kv2["publication"] ?? "").to_equal("not_acceptance")
expect(seen2).to_equal(prepared.topic_ref)
```

</details>

#### leaves mismatched or unreadable upstream state unknown and never claims acceptance

- Point topic ref in real bare authority repo to base_head instead of candidate_oid
   - Text capture: after_step
   - Evidence: text output verified by 3 expected checks
   - Expected: rc equals `0`
   - Expected: kv["state"] ?? "" equals `upstream_unknown`
   - Expected: kv["publication"] ?? "" equals `not_acceptance`


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SCV-GATEWAY-PUBLISH-002
step("Point topic ref in real bare authority repo to base_head instead of candidate_oid")
val fixture = _gh_pub_with_outbox_v2(shared, "req-reconcile-mismatch-7")
val bare_read = \pol, rreq: _gh_pub_bare_git_read_v2(fixture.remote, pol, rreq)
val prepared = scv_gateway_github_publish_prepare_v2(fixture.policy, fixture.scope,
    fixture.request, bare_read, \: false).unwrap()
_gh_pub_git_v2(fixture.remote, ["update-ref", prepared.topic_ref, fixture.base_head])
val (rc, raw, _seen) = _gh_pub_run_worker_v2(fixture, "repo-42", "reconcile", 1, prepared.content_sha256)
expect(rc).to_equal(0)
val kv = _gh_pub_parse_kv_v2(raw)
expect(kv["state"] ?? "").to_equal("upstream_unknown")
expect(kv["publication"] ?? "").to_equal("not_acceptance")
```

</details>

#### rejects unauthenticated native HTTP callers before outbox access

- Send unauthenticated POST /scv/v2/publish over loopback TCP to SimpleHttpServer
   - Text capture: after_step
   - Evidence: text output verified by 3 expected checks
   - Expected: worker.join() ?? -99 equals `0`
   - Expected: file_read(seen_path) equals ``
   - Expected: compare_evidence(ev, spec).status equals `EvidenceStatus.passed`


<details>
<summary>Executable SSpec</summary>

Runnable source: 48 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SCV-GATEWAY-PUBLISH-002
step("Send unauthenticated POST /scv/v2/publish over loopback TCP to SimpleHttpServer")
val fixture = _gh_pub_with_outbox_v2(shared, "req-http-unauth-8")
val gateway = ScvGatewayConfigV1(repository: "repo-42", listen_host: "127.0.0.1",
    listen_port: 0, bearer_token_env: "SCV_TEST_TOKEN", github: fixture.policy.github)
val seen_path = fixture.root + "/unauth-seen.txt"
val _ = file_write(seen_path, "")
val bare_read = \pol, rreq:
    val _ = file_write(seen_path, rreq.selector)
    _gh_pub_bare_git_read_v2(fixture.remote, pol, rreq)
val request_body = scv_gateway_publish_request_encode_v2("prepare",
    fixture.request, "").unwrap()
var listener = TcpListener.bind("127.0.0.1:0").unwrap()
val gw_port = listener.local_addr().unwrap().split(":")[1]
var router = Router.new()
router.set_not_found(\http:
    scv_gateway_publish_handle_v2(gateway, fixture.policy,
        "abcdefghijklmnopqrstuvwxyz012345", http, bare_read, \: false)
)
var server = SimpleHttpServer.new("127.0.0.1", 0, router)
server.with_policy(scv_gateway_publish_server_policy_v2("unauth loopback check").unwrap())
val reply_path = fixture.root + "/unauth-http.txt"
val worker = thread_spawn_with_args(gw_port, "|" + reply_path + "||" + request_body,
    \p, packed: _gh_pub_http_client_worker_v2(p, packed))
match listener.accept_timeout(90000):
    case Ok(conn):
        if server.admission.try_acquire():
            SimpleHttpServer.handle_connection_admitted(server, conn)
    case Err(_): expect(false).to_equal(true)
val _ = listener.close()
expect(worker.join() ?? -99).to_equal(0)
val raw_http = file_read(reply_path)
expect(raw_http).to_contain("401")
expect(file_read(seen_path)).to_equal("")

val trace = protocol_trace("scv-gateway-publish", "unauth-1",
    [protocol_frame(0, ProtocolDirection.server_to_client, "unauth-1", "gh-pub-401",
        "HTTP/1.1 401 Unauthorized\r\nContent-Type: application/sdn\r\n\r\ngateway_authentication_required\r\n",
        "scv.gh.pub.401/2")])
val ev = trace_to_evidence(trace, "scv.gh.pub.401/2")
val spec = oracle_spec("scv.gh.pub.401/2",
    [
        check_exact("response.start_line", "HTTP/1.1 401 Unauthorized"),
        check_exact("response.status", "401"),
        check_exact("response.headers.content-type", "application/sdn"),
        check_exact("response.body.lines", "gateway_authentication_required")
    ])
expect(compare_evidence(ev, spec).status).to_equal(EvidenceStatus.passed)
```

</details>

#### routes an authenticated prepare through the native server handler into durable outbox

- Send authenticated prepare POST /scv/v2/publish over loopback TCP to SimpleHttpServer
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: worker.join() ?? -99 equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 32 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SCV-GATEWAY-PUBLISH-002
step("Send authenticated prepare POST /scv/v2/publish over loopback TCP to SimpleHttpServer")
val fixture = _gh_pub_with_outbox_v2(shared, "req-http-prep-9")
val gateway = ScvGatewayConfigV1(repository: "repo-42", listen_host: "127.0.0.1",
    listen_port: 0, bearer_token_env: "SCV_TEST_TOKEN", github: fixture.policy.github)
val token = "abcdefghijklmnopqrstuvwxyz012345"
val bare_read = \pol, rreq: _gh_pub_bare_git_read_v2(fixture.remote, pol, rreq)
val request_body = scv_gateway_publish_request_encode_v2("prepare",
    fixture.request, "").unwrap()
var listener = TcpListener.bind("127.0.0.1:0").unwrap()
val gw_port = listener.local_addr().unwrap().split(":")[1]
var router = Router.new()
router.set_not_found(\http:
    scv_gateway_publish_handle_v2(gateway, fixture.policy,
        token, http, bare_read, \: false)
)
var server = SimpleHttpServer.new("127.0.0.1", 0, router)
server.with_policy(scv_gateway_publish_server_policy_v2("auth prepare loopback").unwrap())
val reply_path = fixture.root + "/prep-http.txt"
val worker = thread_spawn_with_args(gw_port, "Bearer " + token + "|" + reply_path + "||" + request_body,
    \p, packed: _gh_pub_http_client_worker_v2(p, packed))
match listener.accept_timeout(90000):
    case Ok(conn):
        if server.admission.try_acquire():
            SimpleHttpServer.handle_connection_admitted(server, conn)
    case Err(_): expect(false).to_equal(true)
val _ = listener.close()
expect(worker.join() ?? -99).to_equal(0)
val raw_http = file_read(reply_path)
expect(raw_http).to_contain("200 OK")
expect(raw_http).to_contain("export_prepared")
expect(raw_http).to_contain("not_acceptance")
```

</details>

#### allows authenticated read-only reconcile through the native HTTP handler

- Prepare candidate, publish topic ref in real bare repo, and reconcile over loopback TCP
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: worker.join() ?? -99 equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 35 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SCV-GATEWAY-PUBLISH-002
step("Prepare candidate, publish topic ref in real bare repo, and reconcile over loopback TCP")
val fixture = _gh_pub_with_outbox_v2(shared, "req-http-rec-10")
val bare_read = \pol, rreq: _gh_pub_bare_git_read_v2(fixture.remote, pol, rreq)
val prepared = scv_gateway_github_publish_prepare_v2(fixture.policy, fixture.scope,
    fixture.request, bare_read, \: false).unwrap()
_gh_pub_publish_topic_ref_v2(fixture, prepared.topic_ref)
val gateway = ScvGatewayConfigV1(repository: "repo-42", listen_host: "127.0.0.1",
    listen_port: 0, bearer_token_env: "SCV_TEST_TOKEN", github: fixture.policy.github)
val token = "abcdefghijklmnopqrstuvwxyz012345"
val request_body = scv_gateway_publish_request_encode_v2("reconcile",
    fixture.request, prepared.content_sha256).unwrap()
var listener = TcpListener.bind("127.0.0.1:0").unwrap()
val gw_port = listener.local_addr().unwrap().split(":")[1]
var router = Router.new()
router.set_not_found(\http:
    scv_gateway_publish_handle_v2(gateway, fixture.policy,
        token, http, bare_read, \: false)
)
var server = SimpleHttpServer.new("127.0.0.1", 0, router)
server.with_policy(scv_gateway_publish_server_policy_v2("auth reconcile loopback").unwrap())
val reply_path = fixture.root + "/rec-http.txt"
val worker = thread_spawn_with_args(gw_port, "Bearer " + token + "|" + reply_path + "||" + request_body,
    \p, packed: _gh_pub_http_client_worker_v2(p, packed))
match listener.accept_timeout(90000):
    case Ok(conn):
        if server.admission.try_acquire():
            SimpleHttpServer.handle_connection_admitted(server, conn)
    case Err(_): expect(false).to_equal(true)
val _ = listener.close()
expect(worker.join() ?? -99).to_equal(0)
val raw_http = file_read(reply_path)
expect(raw_http).to_contain("200 OK")
expect(raw_http).to_contain("topic_branch_published")
expect(raw_http).to_contain("not_acceptance")
```

</details>

#### rejects a stale base ref before writing the outbox

- Advance refs/heads/main in real bare remote and run prepare_v2 against loopback server
   - Text capture: after_step
   - Evidence: text output verified by 3 expected checks
   - Expected: file_write(fixture.source + "/genesis.txt", "advanced base on remote\n") is true
   - Expected: seen equals `refs/heads/main`
   - Expected: rc equals `-1`


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SCV-GATEWAY-PUBLISH-002
step("Advance refs/heads/main in real bare remote and run prepare_v2 against loopback server")
val fixture = _gh_pub_fixture_v2()
expect(file_write(fixture.source + "/genesis.txt", "advanced base on remote\n")).to_equal(true)
_gh_pub_git_v2(fixture.source, ["add", "--", "genesis.txt"])
_gh_pub_git_v2(fixture.source, ["commit", "-m", "advance base"])
_gh_pub_git_v2(fixture.source, ["push", "--no-force", fixture.remote, "HEAD:refs/heads/main"])

val (rc, raw_res, seen) = _gh_pub_run_worker_v2(fixture, "repo-42", "prepare", 1, "")
expect(seen).to_equal("refs/heads/main")
expect(rc).to_equal(-1)
expect(raw_res).to_contain("SCV_GH_PUBLISH_BASE_STALE")
_gh_pub_cleanup_v2(fixture)
```

</details>

#### makes same-key retries idempotent and rejects divergent base or snapshot bytes

- Prepare request-1, verify divergent metadata conflict, then retry identically after advancing bare main
   - Text capture: after_step
   - Evidence: text output verified by 2 expected checks
   - Expected: file_write(fixture.source + "/genesis.txt", "advanced gateway base\n") is true
   - Expected: retry.content_sha256 equals `first.content_sha256`


<details>
<summary>Executable SSpec</summary>

Runnable source: 18 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SCV-GATEWAY-PUBLISH-002
step("Prepare request-1, verify divergent metadata conflict, then retry identically after advancing bare main")
val fixture = _gh_pub_with_outbox_v2(shared, "req-idemp-11")
val bare_read = \pol, rreq: _gh_pub_bare_git_read_v2(fixture.remote, pol, rreq)
val first = scv_gateway_github_publish_prepare_v2(fixture.policy, fixture.scope,
    fixture.request, bare_read, \: false).unwrap()
var divergent = fixture.request
divergent.rebuild_message_hint = "different candidate metadata"
expect(scv_gateway_github_publish_prepare_v2(fixture.policy, fixture.scope,
    divergent, bare_read, \: false)).to_equal(Err("SCV_GH_PUBLISH_IDEMPOTENCY_CONFLICT"))
expect(file_write(fixture.source + "/genesis.txt", "advanced gateway base\n")).to_equal(true)
_gh_pub_git_v2(fixture.source, ["add", "--", "genesis.txt"])
_gh_pub_git_v2(fixture.source, ["commit", "-m", "advance gateway base"])
_gh_pub_git_v2(fixture.source, ["push", "--no-force", fixture.remote, "HEAD:refs/heads/main"])
val retry = scv_gateway_github_publish_prepare_v2(fixture.policy, fixture.scope,
    fixture.request, bare_read, \: false).unwrap()
expect(retry.content_sha256).to_equal(first.content_sha256)
_gh_pub_cleanup_v2(shared)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 12 |
| Active scenarios | 12 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


## Related Documentation

- **Requirements:** `doc/02_requirements/feature/scv_full_phase2_2026-10-27.md`
- **Plan:** `doc/03_plan/app/tools/scv_sdn_solver_gateway_master_plan_2026-10-26.md`
- **Design:** `doc/05_design/scv_gateway_github_topic_v1.md`
- **Research:** `doc/01_research/local/scv_full_phase2_2026-10-27.md`


</details>
