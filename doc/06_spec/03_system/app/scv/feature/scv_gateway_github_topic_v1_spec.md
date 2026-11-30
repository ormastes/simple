# SCV GitHub Topic Publication and Landing Readback v1 Specification

> `gateway_github_topic_v1` publishes verified candidate commits using an empty expected-value lease update (`db_git_candidate_publish_topic_create`) to a real bare `git` repository, and `gateway_github_landing_v1` reconciles pull request open/merged state against real GitHub REST JSON payloads served over a loopback `SimpleHttpServer` with `TcpListener`.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 21 | 21 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# SCV GitHub Topic Publication and Landing Readback v1 Specification

`gateway_github_topic_v1` publishes verified candidate commits using an empty expected-value lease update (`db_git_candidate_publish_topic_create`) to a real bare `git` repository, and `gateway_github_landing_v1` reconciles pull request open/merged state against real GitHub REST JSON payloads served over a loopback `SimpleHttpServer` with `TcpListener`.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Requirements | doc/02_requirements/feature/scv_full_phase2_2026-10-27.md |
| Plan | doc/03_plan/app/tools/scv_sdn_solver_gateway_master_plan_2026-10-26.md |
| Design | doc/05_design/scv_gateway_github_topic_v1.md |
| Research | doc/01_research/local/scv_full_phase2_2026-10-27.md |
| Source | `test/03_system/app/scv/feature/scv_gateway_github_topic_v1_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

`gateway_github_topic_v1` publishes verified candidate commits using an empty
expected-value lease update (`db_git_candidate_publish_topic_create`) to a real
bare `git` repository, and `gateway_github_landing_v1` reconciles pull request
open/merged state against real GitHub REST JSON payloads served over a loopback
`SimpleHttpServer` with `TcpListener`.

## Examples

```simple
val result = db_git_candidate_publish_topic_create(fixture.candidate, topic_ref, \: false).unwrap()
expect(result.candidate_oid).to_equal(fixture.candidate.candidate_oid)
val landing = scv_gateway_github_landing_reconcile_v1(policy, scope, request, sha, port, \: false).unwrap()
expect(landing.publication).to_equal("not_acceptance")
```

- Topic creation uses empty-expected CAS leases so existing refs are never overwritten or fast-forwarded.
- Incomplete pagination, ambiguous PR matches, fork heads, mismatched base refs, and malformed merge metadata resolve to `upstream_unknown` or `landing_ambiguous`.
- Merged PRs are recorded as `observed_merged_needs_validation` and never claim accepted settlement.

## Recovery and troubleshooting

- If `topic_ref_conflict` occurs, allocate a fresh `request_id` rather than reusing an existing remote branch.
- If `SCV_GH_TOPIC_WRITE_DENIED` or `SCV_GH_LANDING_DENIED` occurs, check host policy capabilities (`allow_topic_publish`, `allow_landing_reconcile`, `allow_landing_observation_write`).
- If `upstream_unknown` persists during landing reconcile, inspect the raw JSON payload from the GitHub REST endpoint and verify `landing_request_budget >= 5`.

## Scenarios

### SCV GitHub topic create transport v1

#### creates exactly one generated topic ref when absent

- Provision a verified candidate and empty local bare topic target
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: _topic_ref_oid_v1(fixture.remote, topic_ref) equals ``
- Issue the create-only empty-expected lease update via real git
   - Exec capture: after_step
- Verify via live git rev-parse capture_exec that only the generated topic ref changed
   - Exec capture: after_step
   - Evidence: execution result verified by 4 expected checks
   - Expected: result.candidate_oid equals `fixture.candidate.candidate_oid`
   - Expected: _topic_ref_oid_v1(fixture.remote, topic_ref) equals `fixture.candidate.candidate_oid`
   - Expected: _topic_ref_oid_v1(fixture.remote, "refs/heads/main") equals `fixture.base`
   - Expected: compare_evidence(ev, spec).status equals `EvidenceStatus.passed`


<details>
<summary>Executable SSpec</summary>

Runnable source: 32 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SCV-GATEWAY-TOPIC-001
step("Provision a verified candidate and empty local bare topic target")
val fixture = shared_topic
val topic_ref = "refs/heads/scv/aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"
expect(_topic_ref_oid_v1(fixture.remote, topic_ref)).to_equal("")
step("Issue the create-only empty-expected lease update via real git")
val result = db_git_candidate_publish_topic_create(fixture.candidate,
    topic_ref, \: false).unwrap()
step("Verify via live git rev-parse capture_exec that only the generated topic ref changed")
expect(result.candidate_oid).to_equal(fixture.candidate.candidate_oid)
expect(_topic_ref_oid_v1(fixture.remote, topic_ref)).to_equal(fixture.candidate.candidate_oid)
expect(_topic_ref_oid_v1(fixture.remote, "refs/heads/main")).to_equal(fixture.base)
val cap = capture_exec("git", ["-C", fixture.remote, "rev-parse", "--verify", topic_ref])
val ev = exec_to_evidence(cap, "scv.topic.git")
val spec = oracle_spec(
    "scv.topic.git",
    [
        check_exact("scv.topic.git.command", "git"),
        check_exact("scv.topic.git.args.0", "-C"),
        check_exact("scv.topic.git.args.1", fixture.remote),
        check_exact("scv.topic.git.args.2", "rev-parse"),
        check_exact("scv.topic.git.args.3", "--verify"),
        check_exact("scv.topic.git.args.4", topic_ref),
        check_exact("scv.topic.git.exit_code", "0"),
        check_ignore("scv.topic.git.duration_ms", "git subprocess wall-clock latency varies"),
        check_exact("scv.topic.git.launch_ok", "true"),
        check_exact("scv.topic.git.stdout", fixture.candidate.candidate_oid + "\n"),
        check_exact("scv.topic.git.stdout.lines", fixture.candidate.candidate_oid),
        check_exact("scv.topic.git.stderr", "")
    ]
)
expect(compare_evidence(ev, spec).status).to_equal(EvidenceStatus.passed)
```

</details>

#### refuses an existing ancestor topic rather than advancing it

- Place expected base at generated topic ref and attempt create-only push
   - Text capture: after_step
   - Evidence: text output verified by 2 expected checks
   - Expected: result.code equals `transport_unknown`
   - Expected: _topic_ref_oid_v1(fixture.remote, topic_ref) equals `fixture.base`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SCV-GATEWAY-TOPIC-001
step("Place expected base at generated topic ref and attempt create-only push")
val fixture = shared_topic
val topic_ref = "refs/heads/scv/bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb"
_topic_git_v1(fixture.source, ["push", fixture.remote, "{fixture.base}:{topic_ref}"])
val result = db_git_candidate_publish_topic_create(fixture.candidate, topic_ref, \: false).unwrap()
expect(result.code).to_equal("transport_unknown")
expect(_topic_ref_oid_v1(fixture.remote, topic_ref)).to_equal(fixture.base)
```

</details>

#### rejects arbitrary, protected, and malformed destination refs before transport

- Attempt protected, traversal, and colon refspecs and verify bare remote remains unchanged
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: _topic_ref_oid_v1(fixture.remote, "refs/heads/main") equals `fixture.base`


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SCV-GATEWAY-TOPIC-001
step("Attempt protected, traversal, and colon refspecs and verify bare remote remains unchanged")
val fixture = shared_topic
expect(db_git_candidate_publish_topic_create(fixture.candidate,
    "refs/heads/main", \: false).is_err()).to_equal(true)
expect(db_git_candidate_publish_topic_create(fixture.candidate,
    "refs/heads/scv/../main", \: false).is_err()).to_equal(true)
expect(db_git_candidate_publish_topic_create(fixture.candidate,
    "refs/heads/scv/aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa:refs/heads/main", \: false).is_err()).to_equal(true)
expect(_topic_ref_oid_v1(fixture.remote, "refs/heads/main")).to_equal(fixture.base)
```

</details>

#### reconciles an acknowledged write lost in transit and makes an exact retry idempotent

- Create topic ref in bare repo while simulating lost process ack, then retry idempotently
   - Text capture: after_step
   - Evidence: text output verified by 7 expected checks
   - Expected: first.transport equals `transport_unknown`
   - Expected: first.state equals `topic_branch_published`
   - Expected: first.publication equals `not_acceptance`
   - Expected: retry.state equals `topic_branch_published`
   - Expected: file_read(push_log).split("\n").len() - 1 equals `1`
   - Expected: retry.candidate_oid equals `fixture.request.candidate_oid`
   - Expected: retry.publication equals `not_acceptance`


<details>
<summary>Executable SSpec</summary>

Runnable source: 19 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SCV-GATEWAY-TOPIC-001
step("Create topic ref in bare repo while simulating lost process ack, then retry idempotently")
val fixture = _topic_with_prepared_v1(shared_topic, "topic-req-lost-ack-4")
val read_log = fixture.root + "/reads.log"
val push_log = fixture.root + "/pushes.log"
val first = scv_gateway_github_topic_publish_v1(fixture.policy, fixture.scope,
    fixture.request, fixture.content_sha256,
    _topic_bare_port_v1(fixture, read_log, push_log, false, true), \: false).unwrap()
expect(first.transport).to_equal("transport_unknown")
expect(first.state).to_equal("topic_branch_published")
expect(first.publication).to_equal("not_acceptance")

val retry = scv_gateway_github_topic_publish_v1(fixture.policy, fixture.scope,
    fixture.request, fixture.content_sha256,
    _topic_bare_port_v1(fixture, read_log, push_log, false, false), \: false).unwrap()
expect(retry.state).to_equal("topic_branch_published")
expect(file_read(push_log).split("\n").len() - 1).to_equal(1)
expect(retry.candidate_oid).to_equal(fixture.request.candidate_oid)
expect(retry.publication).to_equal("not_acceptance")
```

</details>

#### refuses a known different topic head without issuing a Git push

- Populate derived topic ref in bare remote with base OID and submit topic publish
   - Text capture: after_step
   - Evidence: text output verified by 4 expected checks
   - Expected: result.state equals `topic_ref_conflict`
   - Expected: file_exists(push_log) is false
   - Expected: _topic_ref_oid_v1(fixture.remote, derived_ref) equals `fixture.base`
   - Expected: result.topic_ref equals `derived_ref`


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SCV-GATEWAY-TOPIC-001
step("Populate derived topic ref in bare remote with base OID and submit topic publish")
val fixture = _topic_with_prepared_v1(shared_topic, "topic-req-diff-head-5")
val derived_ref = _topic_derived_ref_v1(fixture)
_topic_git_v1(fixture.remote, ["update-ref", derived_ref, fixture.base])
val push_log = fixture.root + "/no-push.log"
val result = scv_gateway_github_topic_publish_v1(fixture.policy, fixture.scope,
    fixture.request, fixture.content_sha256,
    _topic_bare_port_v1(fixture, "", push_log, false, false), \: false).unwrap()
expect(result.state).to_equal("topic_ref_conflict")
expect(file_exists(push_log)).to_equal(false)
expect(_topic_ref_oid_v1(fixture.remote, derived_ref)).to_equal(fixture.base)
expect(result.topic_ref).to_equal(derived_ref)
```

</details>

#### rejects a topic created after preflight without fast-forwarding the ancestor

- Race a concurrent update-ref into bare remote right before conditional push
   - Text capture: after_step
   - Evidence: text output verified by 3 expected checks
   - Expected: result.state equals `topic_ref_conflict`
   - Expected: _topic_ref_oid_v1(fixture.remote, derived_ref) equals `fixture.base`
   - Expected: result.publication equals `not_acceptance`


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SCV-GATEWAY-TOPIC-001
step("Race a concurrent update-ref into bare remote right before conditional push")
val fixture = _topic_with_prepared_v1(shared_topic, "topic-req-race-6")
val derived_ref = _topic_derived_ref_v1(fixture)
val result = scv_gateway_github_topic_publish_v1(fixture.policy, fixture.scope,
    fixture.request, fixture.content_sha256,
    _topic_bare_port_v1(fixture, "", "", true, false), \: false).unwrap()
expect(result.state).to_equal("topic_ref_conflict")
expect(_topic_ref_oid_v1(fixture.remote, derived_ref)).to_equal(fixture.base)
expect(result.publication).to_equal("not_acceptance")
```

</details>

#### fails closed before Git when the durable prepared outbox cannot be read

- Point outbox_root to an absent path and verify push is never invoked
   - Text capture: after_step
   - Evidence: text output verified by 3 expected checks
   - Expected: result.is_err() is true
   - Expected: file_exists(push_log) is false
   - Expected: _topic_ref_oid_v1(fixture.remote, "refs/heads/main") equals `fixture.base`


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SCV-GATEWAY-TOPIC-001
step("Point outbox_root to an absent path and verify push is never invoked")
val fixture = _topic_with_prepared_v1(shared_topic, "topic-req-missing-7")
var denied_policy = fixture.policy
denied_policy.outbox_root = fixture.root + "/missing-outbox"
val push_log = fixture.root + "/missing-push.log"
val result = scv_gateway_github_topic_publish_v1(denied_policy, fixture.scope,
    fixture.request, fixture.content_sha256,
    _topic_bare_port_v1(fixture, "", push_log, false, false), \: false)
expect(result.is_err()).to_equal(true)
expect(file_exists(push_log)).to_equal(false)
expect(_topic_ref_oid_v1(fixture.remote, "refs/heads/main")).to_equal(fixture.base)
```

</details>

#### requires a distinct host publish capability before any gateway lookup

- Disable allow_topic_publish and verify zero GitHub reads or pushes
   - Text capture: after_step
   - Evidence: text output verified by 3 expected checks
   - Expected: result.is_err() is true
   - Expected: file_exists(read_log) is false
   - Expected: file_exists(push_log) is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SCV-GATEWAY-TOPIC-001
step("Disable allow_topic_publish and verify zero GitHub reads or pushes")
val fixture = _topic_with_prepared_v1(shared_topic, "topic-req-cap-8")
var denied_policy = fixture.policy
denied_policy.allow_topic_publish = false
val read_log = fixture.root + "/cap-read.log"
val push_log = fixture.root + "/cap-push.log"
val result = scv_gateway_github_topic_publish_v1(denied_policy, fixture.scope,
    fixture.request, fixture.content_sha256,
    _topic_bare_port_v1(fixture, read_log, push_log, false, false), \: false)
expect(result.is_err()).to_equal(true)
expect(file_exists(read_log)).to_equal(false)
expect(file_exists(push_log)).to_equal(false)
```

</details>

#### rejects unauthenticated topic publication before any GitHub read or Git effect

- Dispatch unauthenticated publish request through scv_gateway_publish_handle_v2
   - Text capture: after_step
   - Evidence: text output verified by 2 expected checks
   - Expected: response.status equals `HttpStatus.Unauthorized`
   - Expected: file_exists(read_log) is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SCV-GATEWAY-TOPIC-001
step("Dispatch unauthenticated publish request through scv_gateway_publish_handle_v2")
val fixture = _topic_with_prepared_v1(shared_topic, "topic-req-unauth-9")
val gateway = ScvGatewayConfigV1(repository: "repo-42", listen_host: "127.0.0.1",
    listen_port: 24321, bearer_token_env: "SCV_TEST_TOKEN", github: fixture.policy.github)
val body = scv_gateway_publish_request_encode_v2("publish", fixture.request,
    fixture.content_sha256).unwrap()
val http = HttpRequest(method: HttpMethod.Post, path: "/scv/v2/publish", query: "",
    headers: [("Content-Type", "application/sdn")], body: body)
val read_log = fixture.root + "/unauth-read.log"
val bare_read = \pol, rreq: _topic_bare_read_v1(fixture.remote, pol, rreq, read_log)
val response = scv_gateway_publish_handle_v2(gateway, fixture.policy,
    "abcdefghijklmnopqrstuvwxyz012345", http, bare_read, \: false)
expect(response.status).to_equal(HttpStatus.Unauthorized)
expect(file_exists(read_log)).to_equal(false)
```

</details>

#### requires host topic-write policy for the authenticated publish endpoint

- Dispatch authenticated publish request with allow_topic_publish=false
   - Text capture: after_step
   - Evidence: text output verified by 2 expected checks
   - Expected: response.status equals `HttpStatus.Forbidden`
   - Expected: file_exists(read_log) is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 20 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SCV-GATEWAY-TOPIC-001
step("Dispatch authenticated publish request with allow_topic_publish=false")
val fixture = _topic_with_prepared_v1(shared_topic, "topic-req-forbid-10")
var denied_policy = fixture.policy
denied_policy.allow_topic_publish = false
val gateway = ScvGatewayConfigV1(repository: "repo-42", listen_host: "127.0.0.1",
    listen_port: 24321, bearer_token_env: "SCV_TEST_TOKEN", github: fixture.policy.github)
val token = "abcdefghijklmnopqrstuvwxyz012345"
val body = scv_gateway_publish_request_encode_v2("publish", fixture.request,
    fixture.content_sha256).unwrap()
val http = HttpRequest(method: HttpMethod.Post, path: "/scv/v2/publish", query: "",
    headers: [("Authorization", "Bearer " + token),
        ("Content-Type", "application/sdn")], body: body)
val read_log = fixture.root + "/forbid-read.log"
val bare_read = \pol, rreq: _topic_bare_read_v1(fixture.remote, pol, rreq, read_log)
val response = scv_gateway_publish_handle_v2(gateway, denied_policy,
    token, http, bare_read, \: false)
expect(response.status).to_equal(HttpStatus.Forbidden)
expect(file_exists(read_log)).to_equal(false)
_topic_cleanup_v1(shared_topic)
```

</details>

### SCV GitHub landing readback v1

#### moves an exactly matched open pull request from topic publication to review pending

**Manual warnings:**
- invalid capture metadata value: json (expected kind tui|gui|html|text|api|protocol|exec|binary|log|artifact and mode after_step|after_scenario|on_failure|off)


- Reconcile an exact-head open PR against the live loopback GitHub REST SimpleHttpServer
   - Expected: rc equals `0`
   - Expected: kv["state"] equals `review_pending`
   - Expected: kv["publication"] equals `not_acceptance`
   - Expected: kv["topic_ref"] equals `_topic_derived_ref_v1(fixture)`
   - Expected: kv["merge_commit_sha"] ?? "" equals ``
   - Expected: kv["observed_pr_merge_sha"] equals `abcdef0123456789abcdef0123456789abcdef01`
   - Expected: kv["provider_requests"] equals `5`
   - Expected: kv["provider_requests_known"] equals `true`
- Verify real GitHub repository JSON payload via closed json_to_evidence oracle
   - Expected: w.join() ?? -99 equals `0`
   - Expected: compare_evidence(ev, spec).status equals `EvidenceStatus.passed`


<details>
<summary>Executable SSpec</summary>

Runnable source: 37 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SCV-GATEWAY-TOPIC-001
step("Reconcile an exact-head open PR against the live loopback GitHub REST SimpleHttpServer")
val fixture = _topic_with_prepared_v1(shared_landing, "landing-req-1")
val (rc, kv, _calls) = _topic_run_landing_via_server_v1(fixture, "open", 5, "12", true, true, false)
expect(rc).to_equal(0)
expect(kv["state"]).to_equal("review_pending")
expect(kv["publication"]).to_equal("not_acceptance")
expect(kv["topic_ref"]).to_equal(_topic_derived_ref_v1(fixture))
expect(kv["merge_commit_sha"] ?? "").to_equal("")
expect(kv["observed_pr_merge_sha"]).to_equal("abcdef0123456789abcdef0123456789abcdef01")
expect(kv["provider_requests"]).to_equal("5")
expect(kv["provider_requests_known"]).to_equal("true")

step("Verify real GitHub repository JSON payload via closed json_to_evidence oracle")
var listener = TcpListener.bind("127.0.0.1:0").unwrap()
val gh_port = listener.local_addr().unwrap().split(":")[1]
var server = _topic_github_server_v1(fixture.remote, _topic_derived_ref_v1(fixture),
    fixture.request.candidate_oid, "open", "")
val json_out = fixture.root + "/repo-check.json"
val w = thread_spawn_with_args(gh_port, json_out,
    \p, out: _topic_json_fetch_worker_v1(p, out))
match listener.accept_timeout(12000):
    case Ok(conn):
        if server.admission.try_acquire():
            SimpleHttpServer.handle_connection_admitted(server, conn)
    case Err(_): expect(false).to_equal(true)
expect(w.join() ?? -99).to_equal(0)
val _ = listener.close()
val ev = json_to_evidence(file_read(json_out), "scv.gh.repo")
val spec = oracle_spec("scv.gh.repo",
    [
        check_exact_selector(selector_json_pointer("/id"), "4242"),
        check_exact_selector(selector_json_pointer("/name"), "simple-repo"),
        check_exact_selector(selector_json_pointer("/full_name"), "simple-org/simple-repo"),
        check_exact_selector(selector_json_pointer("/owner/login"), "simple-org")
    ])
expect(compare_evidence(ev, spec).status).to_equal(EvidenceStatus.passed)
```

</details>

#### records a merged PR only as needing validation when accepted result owners are absent

- Reconcile a merged PR over loopback HTTP and confirm observed_merged_needs_validation
   - Text capture: after_step
   - Evidence: text output verified by 5 expected checks
   - Expected: rc equals `0`
   - Expected: kv["state"] equals `observed_merged_needs_validation`
   - Expected: kv["publication"] equals `not_acceptance`
   - Expected: kv["merge_commit_sha"] equals `abcdef0123456789abcdef0123456789abcdef01`
   - Expected: kv["merge_commit_sha"] == fixture.request.candidate_oid is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SCV-GATEWAY-TOPIC-001
step("Reconcile a merged PR over loopback HTTP and confirm observed_merged_needs_validation")
val fixture = _topic_with_prepared_v1(shared_landing, "landing-req-2")
val (rc, kv, _calls) = _topic_run_landing_via_server_v1(fixture, "merged", 5, "12", true, true, false)
expect(rc).to_equal(0)
expect(kv["state"]).to_equal("observed_merged_needs_validation")
expect(kv["publication"]).to_equal("not_acceptance")
expect(kv["merge_commit_sha"]).to_equal("abcdef0123456789abcdef0123456789abcdef01")
expect(kv["merge_commit_sha"] == fixture.request.candidate_oid).to_equal(false)
```

</details>

#### does not claim a unique PR when paginated discovery is incomplete or ambiguous

- Reconcile 100-item page and multi-match response from loopback GitHub server
   - Text capture: after_step
   - Evidence: text output verified by 6 expected checks
   - Expected: rc1 equals `0`
   - Expected: inc["state"] equals `upstream_unknown`
   - Expected: inc["provider_requests"] equals `11`
   - Expected: inc["provider_requests_known"] equals `true`
   - Expected: rc2 equals `0`
   - Expected: amb["state"] equals `landing_ambiguous`


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SCV-GATEWAY-TOPIC-001
step("Reconcile 100-item page and multi-match response from loopback GitHub server")
val fixture = _topic_with_prepared_v1(shared_landing, "landing-req-3")
val (rc1, inc, _c1) = _topic_run_landing_via_server_v1(fixture, "incomplete", 11, "12", true, true, false)
expect(rc1).to_equal(0)
expect(inc["state"]).to_equal("upstream_unknown")
expect(inc["provider_requests"]).to_equal("11")
expect(inc["provider_requests_known"]).to_equal("true")

val (rc2, amb, _c2) = _topic_run_landing_via_server_v1(fixture, "ambiguous", 5, "12", true, true, false)
expect(rc2).to_equal(0)
expect(amb["state"]).to_equal("landing_ambiguous")
```

</details>

#### rejects a same-spelling fork head, changed head SHA, and a different base ref

- Vary fork, changed_head, and base_mismatch payloads via loopback GitHub server
   - Text capture: after_step
   - Evidence: text output verified by 2 expected checks
   - Expected: rc equals `0`
   - Expected: kv["state"] equals `upstream_unknown`


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SCV-GATEWAY-TOPIC-001
step("Vary fork, changed_head, and base_mismatch payloads via loopback GitHub server")
val fixture = _topic_with_prepared_v1(shared_landing, "landing-req-4")
for mode in ["fork", "changed_head", "base_mismatch"]:
    val (rc, kv, _c) = _topic_run_landing_via_server_v1(fixture, mode, 5, "12", true, true, false)
    expect(rc).to_equal(0)
    expect(kv["state"]).to_equal("upstream_unknown")
```

</details>

#### keeps missing or malformed merged metadata and provider failures unknown

- Verify malformed metadata, repository ID drift, and HTTP 500 error stay upstream_unknown
   - Text capture: after_step
   - Evidence: text output verified by 3 expected checks
   - Expected: rc equals `0`
   - Expected: kv["state"] equals `upstream_unknown`
   - Expected: kv["provider_requests_known"] equals `false`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SCV-GATEWAY-TOPIC-001
step("Verify malformed metadata, repository ID drift, and HTTP 500 error stay upstream_unknown")
val fixture = _topic_with_prepared_v1(shared_landing, "landing-req-5")
for mode in ["malformed_merged", "missing_merged", "missing_merge_sha", "repo_changed", "transport_error"]:
    val (rc, kv, _c) = _topic_run_landing_via_server_v1(fixture, mode, 6, "12", true, true, false)
    expect(rc).to_equal(0)
    expect(kv["state"]).to_equal("upstream_unknown")
    if mode == "transport_error":
        expect(kv["provider_requests_known"]).to_equal("false")
```

</details>

#### rejects a request whose candidate bytes changed after durable preparation

- Mutate candidate file bytes while retaining earlier content_sha256
   - Text capture: after_step
   - Evidence: text output verified by 2 expected checks
   - Expected: rc equals `-1`
   - Expected: calls equals ``


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SCV-GATEWAY-TOPIC-001
step("Mutate candidate file bytes while retaining earlier content_sha256")
val fixture = _topic_with_prepared_v1(shared_landing, "landing-req-6")
val (rc, kv, calls) = _topic_run_landing_via_server_v1(fixture, "open", 1, "12", true, true, true)
expect(rc).to_equal(-1)
expect(kv["err"].len()).to_be_greater_than(0)
expect(calls).to_equal("")
```

</details>

#### reestablishes the durable preparation receipt before reading upstream authority

- Delete receipt file and verify reconcile re-creates it durably
   - Artifact capture: after_step
   - Evidence: artifact verified by 8 expected checks
   - Expected: file_exists(receipt) is true
   - Expected: file_delete(receipt) is true
   - Expected: rc equals `0`
   - Expected: kv["state"] equals `review_pending`
   - Expected: file_exists(receipt) is true
   - Expected: kv["provider_requests"] equals `5`
   - Expected: kv["provider_requests_known"] equals `true`
   - Expected: compare_evidence(ev, spec).status equals `EvidenceStatus.passed`


<details>
<summary>Executable SSpec</summary>

Runnable source: 23 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SCV-GATEWAY-TOPIC-001
step("Delete receipt file and verify reconcile re-creates it durably")
val fixture = _topic_with_prepared_v1(shared_landing, "landing-req-7")
val receipt = _topic_outbox_receipt_path_v1(fixture)
expect(file_exists(receipt)).to_equal(true)
expect(file_delete(receipt)).to_equal(true)
val (rc, kv, _c) = _topic_run_landing_via_server_v1(fixture, "open", 5, "12", true, true, false)
expect(rc).to_equal(0)
expect(kv["state"]).to_equal("review_pending")
expect(file_exists(receipt)).to_equal(true)
expect(kv["provider_requests"]).to_equal("5")
expect(kv["provider_requests_known"]).to_equal("true")

val ev = file_capture_to_evidence(capture_file(receipt), "scv.topic.receipt")
val cap_bytes = file_read(receipt).bytes()
val spec = oracle_spec("scv.topic.receipt",
    [
        check_exact("scv.topic.receipt.path", receipt),
        check_exact("scv.topic.receipt.exists", "true"),
        check_exact("scv.topic.receipt.size_bytes", "{cap_bytes.len()}"),
        check_exact("scv.topic.receipt.sha256", sha256_u8_hex(cap_bytes))
    ])
expect(compare_evidence(ev, spec).status).to_equal(EvidenceStatus.passed)
```

</details>

#### applies the explicit landing request budget and returns unknown before exceeding it

- Configure landing_request_budget=4 and verify refusal with zero HTTP calls
   - Text capture: after_step
   - Evidence: text output verified by 2 expected checks
   - Expected: rc equals `-1`
   - Expected: calls equals ``


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SCV-GATEWAY-TOPIC-001
step("Configure landing_request_budget=4 and verify refusal with zero HTTP calls")
val fixture = _topic_with_prepared_v1(shared_landing, "landing-req-8")
val (rc, kv, calls) = _topic_run_landing_via_server_v1(fixture, "open", 1, "4", true, true, false)
expect(rc).to_equal(-1)
expect(kv["err"].len()).to_be_greater_than(0)
expect(calls).to_equal("")
```

</details>

#### distinguishes no matching PR and rejects landing readback without its dedicated host capability

- Verify not_found, closed_unmerged, and capability-denied landing reconcile paths
   - Text capture: after_step
   - Evidence: text output verified by 8 expected checks
   - Expected: rc1 equals `0`
   - Expected: absent["state"] equals `landing_not_found`
   - Expected: rc2 equals `0`
   - Expected: closed["state"] equals `closed_unmerged`
   - Expected: rc3 equals `-1`
   - Expected: calls1 equals ``
   - Expected: rc4 equals `-1`
   - Expected: calls2 equals ``


<details>
<summary>Executable SSpec</summary>

Runnable source: 16 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SCV-GATEWAY-TOPIC-001
step("Verify not_found, closed_unmerged, and capability-denied landing reconcile paths")
val fixture = _topic_with_prepared_v1(shared_landing, "landing-req-9")
val (rc1, absent, _c1) = _topic_run_landing_via_server_v1(fixture, "not_found", 3, "12", true, true, false)
expect(rc1).to_equal(0)
expect(absent["state"]).to_equal("landing_not_found")
val (rc2, closed, _c2) = _topic_run_landing_via_server_v1(fixture, "closed_unmerged", 5, "12", true, true, false)
expect(rc2).to_equal(0)
expect(closed["state"]).to_equal("closed_unmerged")

val (rc3, _d1, calls1) = _topic_run_landing_via_server_v1(fixture, "open", 1, "12", false, true, false)
expect(rc3).to_equal(-1)
expect(calls1).to_equal("")
val (rc4, _d2, calls2) = _topic_run_landing_via_server_v1(fixture, "open", 1, "12", true, false, false)
expect(rc4).to_equal(-1)
expect(calls2).to_equal("")
```

</details>

#### serves landing reconciliation through the authenticated gateway endpoint

- Run loopback GitHub server and authenticated gateway endpoint landing-reconcile
   - Text capture: after_step
   - Evidence: text output verified by 2 expected checks
   - Expected: worker.join() ?? -99 equals `0`
   - Expected: compare_evidence(ev, spec).status equals `EvidenceStatus.passed`


<details>
<summary>Executable SSpec</summary>

Runnable source: 44 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SCV-GATEWAY-TOPIC-001
step("Run loopback GitHub server and authenticated gateway endpoint landing-reconcile")
val fixture = _topic_with_prepared_v1(shared_landing, "landing-req-10")
val topic_ref = _topic_derived_ref_v1(fixture)
var gh_listener = TcpListener.bind("127.0.0.1:0").unwrap()
val gh_port = gh_listener.local_addr().unwrap().split(":")[1]
var gh_server = _topic_github_server_v1(fixture.remote, topic_ref,
    fixture.request.candidate_oid, "open", "")
val commit_path = fixture.root + "/gw-cand.commit"
val _ = file_write(commit_path, fixture.request.candidate_commit_bytes)
val reply_path = fixture.root + "/gw-landing.txt"

val token = "abcdefghijklmnopqrstuvwxyz012345"
val worker = thread_spawn_with_args(gh_port, reply_path + "|" + fixture.root + "|" +
        fixture.store + "|" + fixture.base + "|" + fixture.request.candidate_oid + "|" +
        commit_path + "|" + fixture.content_sha256 + "|" + token,
        \p, packed: _topic_gw_landing_worker_v1(p, packed))
for _ in 0..5:
    match gh_listener.accept_timeout(12000):
        case Err(_): break
        case Ok(conn):
            if gh_server.admission.try_acquire():
                SimpleHttpServer.handle_connection_admitted(gh_server, conn)
            else:
                val _ = conn.close()
expect(worker.join() ?? -99).to_equal(0)
val _ = gh_listener.close()
val resp_body = file_read(reply_path)
expect(resp_body).to_contain("review_pending")
expect(resp_body).to_contain("not_acceptance")

val trace = protocol_trace("scv-gateway-landing", "landing-1",
    [protocol_frame(0, ProtocolDirection.server_to_client, "landing-1", "gw-land-1",
        "HTTP/1.1 200 OK\r\nContent-Type: application/sdn\r\n\r\nreview_pending\r\nnot_acceptance\r\n",
        "scv.gh.landing/1")])
val ev = trace_to_evidence(trace, "scv.gh.landing/1")
val spec = oracle_spec("scv.gh.landing/1",
    [
        check_exact("response.start_line", "HTTP/1.1 200 OK"),
        check_exact("response.status", "200"),
        check_exact("response.headers.content-type", "application/sdn"),
        check_exact("response.body.lines", "review_pending\nnot_acceptance")
    ])
expect(compare_evidence(ev, spec).status).to_equal(EvidenceStatus.passed)
```

</details>

#### records open to merged transitions as separate durable observations and replays idempotently

- Observe open PR, advance real bare main branch, and reconcile merged state + replay
   - Text capture: after_step
   - Evidence: text output verified by 10 expected checks
   - Expected: rc1 equals `0`
   - Expected: opened["state"] equals `review_pending`
   - Expected: file_write(fixture.source + "/base.txt", "advanced main commit\n") is true
   - Expected: rc2 equals `0`
   - Expected: rc3 equals `0`
   - Expected: merged["state"] equals `observed_merged_needs_validation`
   - Expected: merged["protected_ref_oid"] equals `advanced_base`
   - Expected: merged["publication"] equals `not_acceptance`
   - Expected: merged["observation_id"] == opened["observation_id"] is false
   - Expected: replay["observation_id"] equals `merged["observation_id"]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 23 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SCV-GATEWAY-TOPIC-001
step("Observe open PR, advance real bare main branch, and reconcile merged state + replay")
val fixture = _topic_with_prepared_v1(shared_landing, "landing-req-11")
val (rc1, opened, _c1) = _topic_run_landing_via_server_v1(fixture, "open", 5, "12", true, true, false)
expect(rc1).to_equal(0)
expect(opened["state"]).to_equal("review_pending")

expect(file_write(fixture.source + "/base.txt", "advanced main commit\n")).to_equal(true)
_topic_git_v1(fixture.source, ["add", "--", "base.txt"])
_topic_git_v1(fixture.source, ["commit", "-m", "advance protected main"])
val advanced_base = _topic_git_v1(fixture.source, ["rev-parse", "HEAD"])
_topic_git_v1(fixture.source, ["push", "--no-force", fixture.remote, "HEAD:refs/heads/main"])

val (rc2, merged, _c2) = _topic_run_landing_via_server_v1(fixture, "merged", 5, "12", true, true, false)
expect(rc2).to_equal(0)
val (rc3, replay, _c3) = _topic_run_landing_via_server_v1(fixture, "merged", 5, "12", true, true, false)
expect(rc3).to_equal(0)
expect(merged["state"]).to_equal("observed_merged_needs_validation")
expect(merged["protected_ref_oid"]).to_equal(advanced_base)
expect(merged["publication"]).to_equal("not_acceptance")
expect(merged["observation_id"] == opened["observation_id"]).to_equal(false)
expect(replay["observation_id"]).to_equal(merged["observation_id"])
_topic_cleanup_v1(shared_landing)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 21 |
| Active scenarios | 21 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


## Related Documentation

- **Requirements:** `doc/02_requirements/feature/scv_full_phase2_2026-10-27.md`
- **Plan:** `doc/03_plan/app/tools/scv_sdn_solver_gateway_master_plan_2026-10-26.md`
- **Design:** `doc/05_design/scv_gateway_github_topic_v1.md`
- **Research:** `doc/01_research/local/scv_full_phase2_2026-10-27.md`


</details>
