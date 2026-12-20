# SCV Gateway Publish CLI v2 Specification

> Covers strict SDN host policy parsing (`scv_gateway_publish_config_parse_v2`), environment-only credential enforcement, top-level and nested CLI dispatch (`scv_gateway_publish_command_v2`, `scv_gateway_publish_root_command_v2`), fail-closed TLS production refusal, and live loopback `SimpleHttpServer` communication from `scv_gateway_publish_client_call_v2`.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 9 | 9 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# SCV Gateway Publish CLI v2 Specification

Covers strict SDN host policy parsing (`scv_gateway_publish_config_parse_v2`), environment-only credential enforcement, top-level and nested CLI dispatch (`scv_gateway_publish_command_v2`, `scv_gateway_publish_root_command_v2`), fail-closed TLS production refusal, and live loopback `SimpleHttpServer` communication from `scv_gateway_publish_client_call_v2`.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Requirements | doc/02_requirements/feature/scv_full_phase2_2026-10-27.md |
| Plan | doc/03_plan/app/tools/scv_sdn_solver_gateway_master_plan_2026-10-26.md |
| Design | doc/05_design/scv_gateway_github_topic_v1.md |
| Research | doc/01_research/local/scv_full_phase2_2026-10-27.md |
| Source | `test/03_system/app/scv/feature/scv_gateway_publish_cli_v2_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

Covers strict SDN host policy parsing (`scv_gateway_publish_config_parse_v2`),
environment-only credential enforcement, top-level and nested CLI dispatch
(`scv_gateway_publish_command_v2`, `scv_gateway_publish_root_command_v2`),
fail-closed TLS production refusal, and live loopback `SimpleHttpServer`
communication from `scv_gateway_publish_client_call_v2`.

## Examples

```simple
val config = scv_gateway_publish_config_parse_v2(policy_bytes).unwrap()
expect(config.policy.allow_prepare).to_equal(true)
val result = scv_gateway_publish_command_v2(["serve", "--config", "/missing/policy.sdn"])
expect(result.exit_code).to_equal(1)
```

- Inline `github_token` fields and non-GitHub remotes are rejected at policy parse time.
- Legacy v2 policy files without landing capability fields default both landing flags to `false`.
- `scv gateway publish` client calls connect over loopback TCP to `SimpleHttpServer` hosting `/scv/v2/publish`.

## Recovery and troubleshooting

- If `tls_unavailable` occurs on `serve`, add `--tls-terminated-proxy --reason <audit>` or `--development-loopback --reason <audit>` on `127.0.0.1`.
- If `invalid_request` occurs, verify no duplicate `--config` or inline `--token` flags were passed.
- If `publish_client_transport_failed` occurs, confirm the loopback listener is bound and `--url` points to `http://127.0.0.1:<port>/scv/v2/publish`.

## Scenarios

### SCV GitHub publication v2 native CLI and host policy

#### parses one strict native SDN policy with environment-only credentials

- Write policy SDN to disk and parse via scv_gateway_publish_config_parse_v2
   - Artifact capture: after_step
   - Evidence: artifact verified by 11 expected checks
   - Expected: file_write_bytes(policy_path, raw) is true
   - Expected: config.gateway.repository equals `repo-42`
   - Expected: config.gateway.bearer_token_env equals `SCV_GATEWAY_TOKEN`
   - Expected: config.policy.repository.github_repository_id equals `4242`
   - Expected: config.policy.remote equals `https://github.com/simple-org/simple-repo`
   - Expected: config.policy.allow_prepare is true
   - Expected: config.policy.allow_reconcile is true
   - Expected: config.policy.allow_topic_publish is false
   - Expected: config.policy.allow_landing_reconcile is false
   - Expected: config.policy.allow_landing_observation_write is false
   - Expected: config.policy.landing_request_budget equals `12u64`
- Verify policy file artifact against closed file_capture oracle
   - Artifact capture: after_step
   - Evidence: artifact verified by 2 expected checks
   - Expected: compare_evidence(ev, spec).status equals `EvidenceStatus.passed`
   - Expected: dir_remove_all(root) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 33 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SCV-GATEWAY-PUBLISH-CLI-001
step("Write policy SDN to disk and parse via scv_gateway_publish_config_parse_v2")
val base_tmp = path_final_existing(get_temp_dir().replace("\\", "/")).unwrap().path
val root = secure_temp_dir_raw(base_tmp, "scv-pub-cli-policy-")
val policy_path = root + "/publish-policy.sdn"
val raw = _scv_gateway_publish_config_source_v2().bytes()
expect(file_write_bytes(policy_path, raw)).to_equal(true)

val config = scv_gateway_publish_config_parse_v2(raw).unwrap()
expect(config.gateway.repository).to_equal("repo-42")
expect(config.gateway.bearer_token_env).to_equal("SCV_GATEWAY_TOKEN")
expect(config.policy.repository.github_repository_id).to_equal("4242")
expect(config.policy.remote).to_equal("https://github.com/simple-org/simple-repo")
expect(config.policy.allow_prepare).to_equal(true)
expect(config.policy.allow_reconcile).to_equal(true)
expect(config.policy.allow_topic_publish).to_equal(false)
expect(config.policy.allow_landing_reconcile).to_equal(false)
expect(config.policy.allow_landing_observation_write).to_equal(false)
expect(config.policy.landing_request_budget).to_equal(12u64)

step("Verify policy file artifact against closed file_capture oracle")
val ev = file_capture_to_evidence(capture_file(policy_path), "scv.pub.policy")
val spec = oracle_spec(
    "scv.pub.policy",
    [
        check_exact("scv.pub.policy.path", policy_path),
        check_exact("scv.pub.policy.exists", "true"),
        check_exact("scv.pub.policy.size_bytes", "{raw.len()}"),
        check_exact("scv.pub.policy.sha256", sha256_u8_hex(raw))
    ]
)
expect(compare_evidence(ev, spec).status).to_equal(EvidenceStatus.passed)
expect(dir_remove_all(root)).to_equal(true)
```

</details>

#### preserves legacy v2 policy files with landing capabilities defaulted off

- Parse v2 policy without landing capability keys
   - Text capture: after_step
   - Evidence: text output verified by 3 expected checks
   - Expected: config.policy.allow_landing_reconcile is false
   - Expected: config.policy.allow_landing_observation_write is false
   - Expected: config.policy.landing_request_budget equals `12u64`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SCV-GATEWAY-PUBLISH-CLI-001
step("Parse v2 policy without landing capability keys")
val source = _scv_gateway_publish_config_source_v2()
    .replace("allow_landing_reconcile: false\n", "")
    .replace("allow_landing_observation_write: false\n", "")
val config = scv_gateway_publish_config_parse_v2(source.bytes()).unwrap()
expect(config.policy.allow_landing_reconcile).to_equal(false)
expect(config.policy.allow_landing_observation_write).to_equal(false)
expect(config.policy.landing_request_budget).to_equal(12u64)
```

</details>

#### rejects malformed optional capabilities and insufficient landing request budget

- Verify malformed boolean and undersized budget fail closed
   - Text capture: after_step
   - Evidence: text output verified by 2 expected checks
   - Expected: scv_gateway_publish_config_parse_v2(malformed.bytes()).is_err() is true
   - Expected: scv_gateway_publish_config_parse_v2(undersized.bytes()).is_err() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SCV-GATEWAY-PUBLISH-CLI-001
step("Verify malformed boolean and undersized budget fail closed")
val malformed = _scv_gateway_publish_config_source_v2().replace(
    "allow_landing_reconcile: false", "allow_landing_reconcile: maybe")
expect(scv_gateway_publish_config_parse_v2(malformed.bytes()).is_err()).to_equal(true)
val undersized = _scv_gateway_publish_config_source_v2().replace(
    "allow_landing_reconcile: false", "allow_landing_reconcile: true")
    .replace("allow_landing_observation_write: false", "allow_landing_observation_write: true") +
    "landing_request_budget: 4\n"
expect(scv_gateway_publish_config_parse_v2(undersized.bytes()).is_err()).to_equal(true)
```

</details>

#### rejects an inline secret field rather than accepting client-injected credentials

- Inject plaintext github_token into policy bytes and confirm rejection
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: scv_gateway_publish_config_parse_v2(source.bytes()).is_err() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SCV-GATEWAY-PUBLISH-CLI-001
step("Inject plaintext github_token into policy bytes and confirm rejection")
val source = _scv_gateway_publish_config_source_v2() + "github_token: plaintext-secret\n"
expect(scv_gateway_publish_config_parse_v2(source.bytes()).is_err()).to_equal(true)
```

</details>

#### rejects a non-GitHub transport URL in host policy

- Substitute evil.example remote and confirm parse rejection
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: scv_gateway_publish_config_parse_v2(source.bytes()).is_err() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SCV-GATEWAY-PUBLISH-CLI-001
step("Substitute evil.example remote and confirm parse rejection")
val source = _scv_gateway_publish_config_source_v2().replace(
    "https://github.com/simple-org/simple-repo", "https://evil.example/repository")
expect(scv_gateway_publish_config_parse_v2(source.bytes()).is_err()).to_equal(true)
```

</details>

#### keeps production startup refused unless loopback development is explicit

- Invoke serve without loopback or proxy capability and confirm tls_unavailable
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: result.exit_code equals `1`


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SCV-GATEWAY-PUBLISH-CLI-001
step("Invoke serve without loopback or proxy capability and confirm tls_unavailable")
val result = scv_gateway_publish_command_v2(["serve", "--config", "/missing/policy.sdn"])
expect(result.exit_code).to_equal(1)
expect(result.output).to_contain("tls_unavailable")
```

</details>

#### routes the top-level gateway publish-serve command to the v2 owner

- Invoke publish-serve root command and verify tls_unavailable routing
   - Text capture: after_step
   - Evidence: text output verified by 2 expected checks
   - Expected: result.exit_code equals `1`
   - Expected: compare_evidence(ev, spec).status equals `EvidenceStatus.passed`


<details>
<summary>Executable SSpec</summary>

Runnable source: 26 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SCV-GATEWAY-PUBLISH-CLI-001
step("Invoke publish-serve root command and verify tls_unavailable routing")
val result = scv_gateway_publish_root_command_v2(
    ["publish-serve", "--config", "/missing/policy.sdn"])
expect(result.exit_code).to_equal(1)
expect(result.output).to_contain("tls_unavailable")

val trace = protocol_trace(
    "scv-publish-cli",
    "cli-route-1",
    [protocol_frame(0, ProtocolDirection.server_to_client, "cli-route-1", "pub-cli-1",
        "PUBLISH-CLI/2.0 {result.exit_code}\r\nCommand: scv.gateway.publish\r\nStatus: tls_unavailable\r\n\r\nnot_acceptance\r\n",
        "scv.publish.cli/2")]
)
val ev = trace_to_evidence(trace, "scv.publish.cli/2")
val spec = oracle_spec(
    "scv.publish.cli/2",
    [
        check_exact("response.start_line", "PUBLISH-CLI/2.0 1"),
        check_exact("response.status", "1"),
        check_exact("response.headers.command", "scv.gateway.publish"),
        check_exact("response.headers.status", "tls_unavailable"),
        check_exact("response.body.lines", "not_acceptance")
    ]
)
expect(compare_evidence(ev, spec).status).to_equal(EvidenceStatus.passed)
```

</details>

#### rejects unknown or duplicated server command arguments

- Invoke serve with duplicate --config and inline --token and confirm invalid_request
   - Text capture: after_step


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SCV-GATEWAY-PUBLISH-CLI-001
step("Invoke serve with duplicate --config and inline --token and confirm invalid_request")
expect(scv_gateway_publish_command_v2(["serve", "--config", "p.sdn",
    "--config", "other.sdn"]).output).to_contain("invalid_request")
expect(scv_gateway_publish_command_v2(["serve", "--config", "p.sdn",
    "--development-loopback", "--reason", "audit", "--token", "secret"]).output)
    .to_contain("invalid_request")
```

</details>

#### exercises scv gateway publish client against a live loopback SimpleHttpServer

- Provision temporary git source, bare remote, and outbox store
   - Text capture: after_step
   - Evidence: text output verified by 7 expected checks
   - Expected: directory_fsync(root) is true
   - Expected: directory_fsync(outbox) is true
   - Expected: dir_create(source, true) is true
   - Expected: dir_create(remote, true) is true
   - Expected: dir_create(scratch, true) is true
   - Expected: file_write(source + "/genesis.txt", "initial base\n") is true
   - Expected: file_write(commit_path, raw_commit) is true
- Bind loopback SimpleHttpServer for POST /scv/v2/publish and drive real CLI client worker
   - Text capture: after_step
   - Evidence: text output verified by 3 expected checks
   - Expected: serve_ok is true
   - Expected: joined equals `0`
   - Expected: dir_remove_all(root) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 90 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SCV-GATEWAY-PUBLISH-CLI-001
step("Provision temporary git source, bare remote, and outbox store")
val base_tmp = path_final_existing(get_temp_dir().replace("\\", "/")).unwrap().path
val root = secure_temp_dir_raw(base_tmp, "scv-pub-live-cli-")
val source = root + "/source"
val remote = root + "/authority.git"
val scratch = root + "/scratch"
val outbox = secure_temp_dir_raw(root, "outbox-")
expect(directory_fsync(root)).to_equal(true)
expect(directory_fsync(outbox)).to_equal(true)
expect(dir_create(source, true)).to_equal(true)
expect(dir_create(remote, true)).to_equal(true)
expect(dir_create(scratch, true)).to_equal(true)
_pub_cli_git_v2(root, ["init", "--bare", "--template=", "--object-format=sha1", remote])
_pub_cli_git_v2(root, ["init", "--template=", "--object-format=sha1", source])
expect(file_write(source + "/genesis.txt", "initial base\n")).to_equal(true)
_pub_cli_git_v2(source, ["add", "--", "genesis.txt"])
_pub_cli_git_v2(source, ["commit", "-m", "genesis"])
val base_head = _pub_cli_git_v2(source, ["rev-parse", "HEAD"])
_pub_cli_git_v2(source, ["push", "--no-force", remote, "HEAD:refs/heads/main"])

val files = [DbGitCandidateFile(path: "state/proposal.sdn", content: "version: 1\nvalue: proposed\n")]
val cand_req = DbGitCandidateRequest(source_root: source, remote: remote,
    scratch_parent: scratch, expected_head: base_head, object_format: "sha1",
    files: files, message: "SCV candidate")
val cand = db_git_candidate_prepare(cand_req, \: false).unwrap()
val raw_commit = db_git_candidate_commit_bytes(cand).unwrap()
val candidate_oid = cand.candidate_oid
db_git_candidate_cleanup(cand).unwrap()

val repo = ScvGithubRepositoryV1(repository_id: "repo-42", host: "github.com",
    owner: "simple-org", repository: "simple-repo", github_repository_id: "4242")
val github = ScvGithubReadPolicyV1(allowlist: [repo], timeout_ms: 5000,
    maximum_response_bytes: 2097152, maximum_blob_bytes: 1048576, maximum_requests: 3u64)
val policy = ScvGatewayGithubPublishPolicyV2(repository: repo, github: github,
    remote: remote, source_root: source,
    scratch_parent: scratch, outbox_root: outbox, principal_id: "scv-service",
    base_ref: "refs/heads/main", allow_prepare: true, allow_reconcile: true,
    allow_topic_publish: false, allow_landing_reconcile: false,
    allow_landing_observation_write: false, landing_request_budget: 12u64)
val gateway = ScvGatewayConfigV1(repository: "repo-42", listen_host: "127.0.0.1",
    listen_port: 0, bearer_token_env: "SCV_PUB_CLI_TOKEN_V2", github: github)

val commit_path = root + "/candidate.commit"
expect(file_write(commit_path, raw_commit)).to_equal(true)
val _ = env_set("SCV_PUB_CLI_TOKEN_V2", SCV_PUB_CLI_TOKEN_V2)

step("Bind loopback SimpleHttpServer for POST /scv/v2/publish and drive real CLI client worker")
var listener = TcpListener.bind("127.0.0.1:0").unwrap()
val pub_port = listener.local_addr().unwrap().split(":")[1]
val live_read = \pol, rreq:
    val (oid_out, _oid_err, oid_code) = process_run_bounded("git",
        ["--no-replace-objects", "-C", remote, "rev-parse", "--verify", rreq.selector],
        30000, 65536)
    if oid_code != 0:
        return Err("GithubReadRefNotFound")
    Ok(ScvGithubReadResultV1(repository_id: "repo-42",
        github_repository_id: pol.allowlist[0].github_repository_id,
        kind: ScvGithubReadKindV1.Ref, selector: rreq.selector,
        oid: oid_out.trim(), tree_oid: "", parents: [], blob: [],
        requests: 3u64, verification: ScvGithubVerificationV1.RefOidFieldMatched))
var router = Router.new()
router.set_not_found(\http:
    scv_gateway_publish_handle_v2(gateway, policy, SCV_PUB_CLI_TOKEN_V2, http, live_read, \: false)
)
var server = SimpleHttpServer.new("127.0.0.1", 0, router)
server.with_policy(scv_gateway_publish_server_policy_v2("publish cli loopback test").unwrap())

val reply_path = root + "/client-reply.txt"
val worker = thread_spawn_with_args(pub_port,
    base_head + "|" + candidate_oid + "|" + commit_path + "|" + reply_path,
    \p, packed: _pub_cli_client_worker_v2(p, packed))
var serve_ok = false
match listener.accept_timeout(30000):
    case Err(_): serve_ok = false
    case Ok(conn):
        if server.admission.try_acquire():
            SimpleHttpServer.handle_connection_admitted(server, conn)
            serve_ok = true
        else:
            val _ = conn.close()
val joined = worker.join()
val _ = env_unset("SCV_PUB_CLI_TOKEN_V2")
val _ = listener.close()
expect(serve_ok).to_equal(true)
expect(joined).to_equal(0)
val reply_text = file_read(reply_path)
expect(reply_text).to_contain("export_prepared")
expect(reply_text).to_contain("not_acceptance")
expect(dir_remove_all(root)).to_equal(true)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 9 |
| Active scenarios | 9 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


## Related Documentation

- **Requirements:** `doc/02_requirements/feature/scv_full_phase2_2026-10-27.md`
- **Plan:** `doc/03_plan/app/tools/scv_sdn_solver_gateway_master_plan_2026-10-26.md`
- **Design:** `doc/05_design/scv_gateway_github_topic_v1.md`
- **Research:** `doc/01_research/local/scv_full_phase2_2026-10-27.md`


</details>
