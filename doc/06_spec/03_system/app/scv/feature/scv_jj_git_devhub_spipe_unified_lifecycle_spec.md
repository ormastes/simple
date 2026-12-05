# Unified SCV, SJ, DevHub, and Spipe Lifecycle

> This system specification validates the end-to-end unified lifecycle spanning SCV durable identity and envelopes, SJ observe-only protected integration planning, DevHub versioned `devhub/v1` inspection and three-way synchronization, and Spipe canonical `.spipe/policy/vcs.sdn` policy enforcement.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 4 | 4 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Unified SCV, SJ, DevHub, and Spipe Lifecycle

This system specification validates the end-to-end unified lifecycle spanning SCV durable identity and envelopes, SJ observe-only protected integration planning, DevHub versioned `devhub/v1` inspection and three-way synchronization, and Spipe canonical `.spipe/policy/vcs.sdn` policy enforcement.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Other |
| Status | Active |
| Requirements | doc/02_requirements/feature/scv_jj_git_devhub_spipe_unified_lifecycle.md |
| Plan | doc/03_plan/sys_test/scv_jj_git_devhub_spipe_unified_lifecycle.md |
| Design | doc/05_design/app/tools/scv_jj_git_devhub_spipe_unified_lifecycle.md |
| Research | doc/01_research/app/tools/scv/scv_jj_git_devhub_spipe_unified_lifecycle_2026-08-25.md |
| Source | `test\03_system\app\scv\feature\scv_jj_git_devhub_spipe_unified_lifecycle_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

This system specification validates the end-to-end unified lifecycle spanning
SCV durable identity and envelopes, SJ observe-only protected integration
planning, DevHub versioned `devhub/v1` inspection and three-way synchronization,
and Spipe canonical `.spipe/policy/vcs.sdn` policy enforcement.

Every primary workflow operates inside an isolated `secure_temp_dir` workspace
and deliberately performs no remote provider, Git ref, or release tag mutation.
Live evidence is captured via `capture_exec`, `capture_file`, `json_to_evidence`,
and `trace_to_evidence`, and verified against closed `oracle_spec` contracts.

**Requirements:** doc/02_requirements/feature/scv_jj_git_devhub_spipe_unified_lifecycle.md

**Plan:** doc/03_plan/sys_test/scv_jj_git_devhub_spipe_unified_lifecycle.md

**Design:** doc/05_design/app/tools/scv_jj_git_devhub_spipe_unified_lifecycle.md

**Research:** doc/01_research/app/tools/scv/scv_jj_git_devhub_spipe_unified_lifecycle_2026-08-25.md

## Operator Flow

1. Load and validate the canonical protected-ref policy (`.spipe/policy/vcs.sdn`)
   and push-blocking gate manifest (`config/check/must_check_gates.sdn`).
2. Derive deterministic `ChangeIdentity` (`chg_*`) and immutable
   `RevisionIdentity` (`rev_*`) records with `SCV-Change-Id` interoperability
   trailers, and persist them into `.scv/lifecycle/`.
3. Open a review session, attach an exact-revision approval and non-vacuous
   `GateBundle`, and run `sj plan` (`--dry-run`) to produce a nine-step plan
   and an operation audit `.scvl` envelope.
4. Inspect the persisted records with `devhub lifecycle inspect`, test
   three-way field synchronization (`devhub lifecycle sync`), verify provider
   capabilities (`local_scv` and fail-closed `github`), and verify immutable
   release transitions and entity separation.

## Examples

Run this system specification with the configured Simple binary:

```text
SIMPLE_BINARY=src/compiler_rust/target/release/simple.exe
SIMPLE_LIB=src
simple.exe test test/03_system/app/scv/feature/scv_jj_git_devhub_spipe_unified_lifecycle_spec.spl
```

Expected typed-evidence checks verified by closed oracles:

- Canonical `spipe-vcs/3` policy yields `status: ok` and 7 protected ref classes.
- `sj_plan_run` emits an admitted dry-run plan with `compare_and_swap_integration_ref`
  and writes a digest-verified `operation_audit` `.scvl` file on disk.
- `lifecycle_inspect_root_json` returns `output_version: devhub/v1`,
  `status: found`, `mutation: none`, and an explain message.
- `lifecycle_sync_json` preserves concurrent local vs. remote edits as a
  durable `conflict` with an idempotent outbox event rather than overwriting.
- `capture_exec` executes `sj review open` as a real child process and writes
  a verifiable `review` `.scvl` artifact on disk.

## Evidence Contract

- **Process capture (`exec_capture`):** Captures real subprocess exit code,
  launch status, command, argument vector, and duration.
- **File capture (`file_capture`):** Captures real existence, byte size, and
  recomputed SHA-256 of persisted `.scvl` envelopes.
- **JSON pointer evidence (`json_document`):** Evaluates `devhub/v1` and
  `sj review` JSON payloads against closed RFC 6901 pointer oracles that reject
  undeclared fields.
- **Text protocol evidence (`text_protocol`):** Validates `SCV-Change-Id`
  trailer headers in a commit envelope frame.

## Acceptance Boundaries

- No live Git refs, tags, or remote GitHub/GitLab endpoints are mutated.
- Stale remote compare-and-swap state must return `SJ_REMOTE_STALE`.
- Rewriting an immutable published release must fail with
  `LIFECYCLE_RELEASE_IMMUTABLE`, while withdrawal transitions to `withdrawn`.
- Ephemeral `LifecycleRun` records cannot replace `Feature` or `Task` IDs.

## Verification Guidance and Troubleshooting

- `SJ_POLICY_UNKNOWN` indicates a non-canonical or unparseable `.spipe/policy/vcs.sdn`;
  verify all 7 protected ref classes (`main`, `integration/main`, `release/*`,
  `refs/tags/v*`, `review/*`, `candidate/*`, `recovery/*`) and `spipe-vcs/3` clauses.
- `SJ_REMOTE_STALE` means the observed remote revision diverged from the
  expected CAS precondition; refresh and re-review instead of forcing a ref.
- `LIFECYCLE_GATE_INCOMPLETE` means a gate run lacks retained evidence objects,
  failed its verdict, or has a missing/stale exact-revision approval.
- A sync `conflict` is durable work stored under `.scv/lifecycle/sync_conflict/`,
  never permission to silently discard one side of an edit.
- A closed-oracle failure (`undeclared field present under a closed oracle`)
  means a JSON payload gained or lost a field relative to the contract.

## Requirement Traceability

| Requirement | Scenario Coverage | Evidence Surface |
|---|---|---|
| `REQ-001` | Change & revision identity, `SCV-Change-Id` trailer, `fsck` | `file_capture`, `text_protocol` |
| `REQ-002` | Observe-only 9-step `sj plan` dry-run | `file_capture`, `sj_plan_run` |
| `REQ-003` | Exact-revision approval, manifest gate bundle, revalidation | `json_document` |
| `REQ-004` | `local_scv` and `github` capability status | `json_document` |
| `REQ-005` | Three-way `field_split` sync conflict & outbox enqueue | `json_document` |
| `REQ-006` | Immutable published release withdrawal vs. rewrite refusal | `lifecycle_release_transition` |
| `REQ-007` | Distinct `Feature`, `Task`, and `LifecycleRun` validation | `work` validators |
| `REQ-008` | Canonical `spipe-vcs/3` policy check | `json_document` |
| `REQ-009` | Compatibility `sj review open` subprocess invocation | `exec_capture`, `file_capture` |
| `REQ-010` | Remote mutation disabled by default | `devhub/v1` `mutation: none` |

## Scenarios

### Unified SCV, SJ, DevHub, and Spipe lifecycle

#### plans an exact reviewed integration without mutating protected state

_Requirements: `REQ-001`, `REQ-002`, `REQ-003`, `REQ-008`, `REQ-010`_

**Manual warnings:**
- invalid manual visibility metadata: # @manual_section: Exact reviewed integration planning (expected show, folded, detail, or skip)


- Validate canonical Spipe protected-ref policy and gate manifest
   - Protocol capture: after_step
   - Evidence: protocol response verified by 4 expected checks
   - Expected: policy.schema equals `spipe-vcs/3`
   - Expected: pol_code equals `0`
   - Expected: pol_ev.parse_ok is true
   - Expected: compare_evidence(pol_ev, pol_oracle).status equals `EvidenceStatus.passed`
- Derive stable change and immutable revision identities with SCV-Change-Id trailer
   - Protocol capture: after_step
   - Evidence: protocol response verified by 5 expected checks
   - Expected: lifecycle_identity_fsck(root) equals `PASS — 2 identity record(s) checked, 0 error(s)`
   - Expected: trailer equals `"SCV-Change-Id: " + change.change_id`
   - Expected: scv_change_id_trailer_parse(commit_frame).unwrap() equals `change.change_id`
   - Expected: trailer_ev.parse_ok is true
   - Expected: compare_evidence(trailer_ev, trailer_oracle).status equals `EvidenceStatus.passed`
- Bind review approval and non-vacuous gate evidence to the exact revision
   - Protocol capture: after_step
- Plan protected dry-run integration and verify persisted store envelopes
   - Protocol capture: after_step
   - Evidence: protocol response verified by 6 expected checks
   - Expected: plan.message equals `dry-run only; no refs mutated`
   - Expected: plan.gate_invocation_ids equals `expected_gate_ids`
   - Expected: plan_exit equals `0`
   - Expected: compare_evidence(change_ev, change_oracle).status equals `EvidenceStatus.passed`
   - Expected: insp_code equals `0`
   - Expected: compare_evidence(insp_ev, insp_oracle).status equals `EvidenceStatus.passed`


<details>
<summary>Executable SSpec</summary>

Runnable source: 140 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Validate canonical Spipe protected-ref policy and gate manifest")
val policy_payload = file_read(PROTECTED_REF_POLICY_PATH)
val manifest_payload = file_read(PROTECTED_GATE_MANIFEST_PATH)
val policy = parse_canonical_lifecycle_vcs_policy(policy_payload)
expect(policy.valid).to_be(true)
expect(policy.schema).to_equal("spipe-vcs/3")
expect(lifecycle_policy_ref(policy, "integration/main") != nil).to_be(true)

val (pol_json, pol_code) = lifecycle_policy_json(PROTECTED_REF_POLICY_PATH)
expect(pol_code).to_equal(0)
val pol_ev = json_to_evidence(pol_json, "devhub/policy-check")
expect(pol_ev.parse_ok).to_equal(true)
val pol_oracle = oracle_spec("devhub/policy-check", [
    check_exact_selector(selector_json_pointer("/output_version"), "devhub/v1"),
    check_exact_selector(selector_json_pointer("/status"), "ok"),
    check_exact_selector(selector_json_pointer("/schema"), "spipe-vcs/3"),
    check_exact_selector(selector_json_pointer("/protected_ref_count"), "7"),
    check_exact_selector(selector_json_pointer("/mutation"), "observe-only")
])
expect(compare_evidence(pol_ev, pol_oracle).status).to_equal(EvidenceStatus.passed)

step("Derive stable change and immutable revision identities with SCV-Change-Id trailer")
val root = _ul_spec_temp_root("scv-ul-sys-plan-")
val change = lifecycle_change_identity("agent-base", "Unified lifecycle", "dev-infra", "typed observe-only base")
val revision = lifecycle_revision_identity(
    change.change_id,
    "tree-1",
    ["rev-base"],
    "policy-significant metadata",
    lifecycle_aliases("jj-change-1", "jj-commit-1", "1234567abcdef", ["github:42:1234567"])
)
expect(change.change_id).to_start_with("chg_")
expect(revision.revision_id).to_start_with("rev_")
expect(lifecycle_store_write(root, change_record(change))).to_be(true)
expect(lifecycle_store_write(root, revision_record(revision))).to_be(true)
expect(lifecycle_identity_fsck(root)).to_equal("PASS — 2 identity record(s) checked, 0 error(s)")

val trailer = scv_change_id_trailer_format(change.change_id)
expect(trailer).to_equal("SCV-Change-Id: " + change.change_id)
val commit_frame = "COMMIT " + revision.revision_id + "\n" + trailer + "\n\nTyped observe-only commit body\n"
expect(scv_change_id_trailer_parse(commit_frame).unwrap()).to_equal(change.change_id)
val trailer_trace = protocol_trace("scv-trailer", "commit-1", [
    protocol_frame(0, ProtocolDirection.client_to_server, "commit-1", change.change_id, commit_frame, "scv-trailer/1")
])
val trailer_ev = trace_to_evidence(trailer_trace, "scv-trailer/1")
expect(trailer_ev.parse_ok).to_equal(true)
val trailer_oracle = oracle_spec("scv-trailer/1", [
    check_exact("request.start_line", "COMMIT " + revision.revision_id),
    check_exact("request.headers.scv-change-id", change.change_id),
    check_exact("request.body.lines", "Typed observe-only commit body")
])
expect(compare_evidence(trailer_ev, trailer_oracle).status).to_equal(EvidenceStatus.passed)

step("Bind review approval and non-vacuous gate evidence to the exact revision")
val manifest_entries = parse_gate_manifest(manifest_payload)
val gate_plan = plan_protected_gate_manifest(manifest_entries, "rev-base", revision.revision_id)
expect(gate_plan.valid).to_be(true)

val review = lifecycle_open_review("rvw_sys_101", change.change_id, "rev-base", revision.revision_id, "integration/main", "standard")
val approval = lifecycle_approval(review, ApprovalEvidence(
    revision_id: revision.revision_id,
    tree_digest: "tree-1",
    reviewer: "independent-reviewer",
    authority: "maintainer",
    policy_digest: policy.digest,
    evidence_digest: "evidence-1",
    created_at: "2026-08-25T00:00:00Z"
))
var gate_runs: [GateRun] = []
var expected_gate_ids: [text] = []
for inv in gate_plan.invocations:
    gate_runs.push(GateRun(
        gate_run_id: "gr_" + inv.gate_id,
        revision_id: revision.revision_id,
        gate_id: inv.gate_id,
        policy_digest: policy.digest,
        tool_digest: "tool-1",
        environment_digest: "env-1",
        verdict: "pass",
        evidence_objects: ["obj_" + inv.gate_id]
    ))
    expected_gate_ids.push(inv.gate_id)
val bundle = lifecycle_gate_bundle("gb_sys_1", revision.revision_id, gate_runs, [approval], policy.digest)
expect(bundle.complete).to_be(true)

step("Plan protected dry-run integration and verify persisted store envelopes")
val request = IntegrateRequest(
    change_id: change.change_id,
    revision_id: revision.revision_id,
    base_revision_id: "rev-base",
    expected_remote_revision: "git-main-1",
    observed_remote_revision: "git-main-1",
    target_ref: "integration/main",
    policy_digest: policy.digest,
    gate_profile: "standard",
    actor: "agent",
    authority: "maintainer",
    dry_run: true
)
val plan = plan_integration_with_policy(request, [approval], gate_runs, bundle, policy_payload, gate_plan)
expect(plan.admitted).to_be(true)
expect(plan.message).to_equal("dry-run only; no refs mutated")
expect(plan.steps).to_contain("compare_and_swap_integration_ref")
expect(plan.steps).to_contain("record_durable_audit_operation")
expect(plan.gate_invocation_ids).to_equal(expected_gate_ids)

val plan_exit = sj_plan_run([
    "integrate", change.change_id, "integration/main",
    "--dry-run", "--root", root,
    "--rev", revision.revision_id, "--base", "rev-base", "--expected", "rev-base",
    "--actor", "agent", "--gate", "manifest"
])
expect(plan_exit).to_equal(0)

val change_path = lifecycle_store_path(root, change_record(change))
val change_cap = capture_file(change_path)
val change_ev = file_capture_to_evidence(change_cap, "store/change")
val change_oracle = oracle_spec("store/change", [
    check_exact("store/change.path", change_path),
    check_exact("store/change.exists", "true"),
    check_full_pattern("store/change.size_bytes", "digit:*"),
    check_full_pattern("store/change.sha256", "hex:64")
])
expect(compare_evidence(change_ev, change_oracle).status).to_equal(EvidenceStatus.passed)

val (insp_json, insp_code) = lifecycle_inspect_root_json(root, "change", change.change_id, "idem-sys-1", true)
expect(insp_code).to_equal(0)
val insp_ev = json_to_evidence(insp_json, "devhub/inspect-change")
val insp_oracle = oracle_spec("devhub/inspect-change", [
    check_exact_selector(selector_json_pointer("/output_version"), "devhub/v1"),
    check_exact_selector(selector_json_pointer("/status"), "found"),
    check_exact_selector(selector_json_pointer("/domain"), "change"),
    check_exact_selector(selector_json_pointer("/entity_id"), change.change_id),
    check_exact_selector(selector_json_pointer("/idempotency_key"), "idem-sys-1"),
    check_exact_selector(selector_json_pointer("/mutation"), "none"),
    check_exact_selector(selector_json_pointer("/record_digest"), change_record(change).digest),
    check_exact_selector(selector_json_pointer("/explain"), "inspection is local and read-only; remote projection requires an explicit binding")
])
expect(compare_evidence(insp_ev, insp_oracle).status).to_equal(EvidenceStatus.passed)
dir_remove_all(root)
```

</details>

#### refuses stale remote compare-and-swap state and stale revision approvals

_Requirements: `REQ-003`, `NFR-001`_

**Manual warnings:**
- invalid manual visibility metadata: # @manual_section: Stale CAS and stale approval refusal (expected show, folded, detail, or skip)


- Reject a stale remote compare-and-swap precondition
   - Protocol capture: after_step
   - Evidence: protocol response verified by 1 expected check
   - Expected: plan_integration(request, [approval], bundle, true).code equals `SJ_REMOTE_STALE`
- Invalidate prior approval when revision changes via sj review revalidate
   - Protocol capture: after_step
   - Evidence: protocol response verified by 7 expected checks
   - Expected: open_rc equals `0`
   - Expected: apr_rc equals `0`
   - Expected: apr_ev.parse_ok is true
   - Expected: reval_rc equals `1`
   - Expected: reval_ev.parse_ok is true
   - Expected: compare_evidence(reval_ev, reval_oracle).status equals `EvidenceStatus.passed`
   - Expected: lifecycle_revalidate_approval(approval, "rev_rewritten_2", "policy-1", "evidence-1").state equals `stale_revision`


<details>
<summary>Executable SSpec</summary>

Runnable source: 68 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Reject a stale remote compare-and-swap precondition")
val change = lifecycle_change_identity("stale-agent", "Stale integration", "dev-infra", "reject stale CAS")
val revision = lifecycle_revision_identity(change.change_id, "tree-2", ["rev-base"], "metadata", lifecycle_aliases("", "", "", []))
val review = lifecycle_open_review("rvw_stale_1", change.change_id, "rev-base", revision.revision_id, "integration/main", "standard")
val approval = lifecycle_approval(review, ApprovalEvidence(
    revision_id: revision.revision_id,
    tree_digest: "tree-2",
    reviewer: "reviewer",
    authority: "maintainer",
    policy_digest: "policy-1",
    evidence_digest: "evidence-1",
    created_at: "2026-08-25T00:00:00Z"
))
val run = GateRun(
    gate_run_id: "gr_stale",
    revision_id: revision.revision_id,
    gate_id: "changed-scope",
    policy_digest: "policy-1",
    tool_digest: "tool-1",
    environment_digest: "env-1",
    verdict: "pass",
    evidence_objects: ["log-1"]
)
val bundle = lifecycle_gate_bundle("gb_stale", revision.revision_id, [run], [approval], "policy-1")
val request = IntegrateRequest(
    change_id: change.change_id,
    revision_id: revision.revision_id,
    base_revision_id: "rev-base",
    expected_remote_revision: "git-main-1",
    observed_remote_revision: "git-main-2",
    target_ref: "integration/main",
    policy_digest: "policy-1",
    gate_profile: "standard",
    actor: "agent",
    authority: "maintainer",
    dry_run: true
)
expect(plan_integration(request, [approval], bundle, true).code).to_equal("SJ_REMOTE_STALE")

step("Invalidate prior approval when revision changes via sj review revalidate")
val root = _ul_spec_temp_root("scv-ul-sys-stale-")
val (open_json, open_rc) = sj_review_exec(root, ["open", "--review", "rvw_reval_1", "--change", change.change_id, "--base", "rev-base", "--head", revision.revision_id, "--profile", "R2"])
expect(open_rc).to_equal(0)
expect(open_json).to_contain('"state":"reviewing"')
val (apr_json, apr_rc) = sj_review_exec(root, ["approve", "--review", "rvw_reval_1", "--rev", revision.revision_id, "--reviewer", "bob", "--author", "alice", "--policy", "policy-1"])
expect(apr_rc).to_equal(0)
val apr_ev = json_to_evidence(apr_json, "sj/review-approve")
expect(apr_ev.parse_ok).to_equal(true)
var apr_id = ""
for node in apr_ev.nodes:
    if node.path == "/approval_id":
        apr_id = node.value

val (reval_json, reval_rc) = sj_review_exec(root, ["revalidate", "--approval", apr_id, "--rev", "rev_rewritten_2", "--policy", "policy-1"])
expect(reval_rc).to_equal(1)
val reval_ev = json_to_evidence(reval_json, "sj/review-revalidate")
expect(reval_ev.parse_ok).to_equal(true)
val reval_oracle = oracle_spec("sj/review-revalidate", [
    check_exact_selector(selector_json_pointer("/status"), "stale"),
    check_exact_selector(selector_json_pointer("/approval_id"), apr_id),
    check_exact_selector(selector_json_pointer("/revision_id"), revision.revision_id),
    check_exact_selector(selector_json_pointer("/current_revision_id"), "rev_rewritten_2"),
    check_exact_selector(selector_json_pointer("/state"), "stale_revision"),
    check_ignore("/operation_id", "operation id is derived from audit digest")
])
expect(compare_evidence(reval_ev, reval_oracle).status).to_equal(EvidenceStatus.passed)
expect(lifecycle_revalidate_approval(approval, "rev_rewritten_2", "policy-1", "evidence-1").state).to_equal("stale_revision")
dir_remove_all(root)
```

</details>

#### projects three-way sync conflicts durably and preserves provider capabilities

_Requirements: `REQ-004`, `REQ-005`_

**Manual warnings:**
- invalid manual visibility metadata: # @manual_section: Three-way sync conflict and provider capability honesty (expected show, folded, detail, or skip)


- Run three-way field sync on a concurrent local and remote edit
   - Protocol capture: after_step
   - Evidence: protocol response verified by 3 expected checks
   - Expected: sync_rc equals `0`
   - Expected: sync_ev.parse_ok is true
   - Expected: compare_evidence(sync_ev, sync_oracle).status equals `EvidenceStatus.passed`
- Verify provider-status preserves capability distinctions and fails closed when disabled
   - Protocol capture: after_step
   - Evidence: protocol response verified by 3 expected checks
   - Expected: ps_rc equals `0`
   - Expected: ps_ev.parse_ok is true
   - Expected: compare_evidence(ps_ev, ps_oracle).status equals `EvidenceStatus.passed`


<details>
<summary>Executable SSpec</summary>

Runnable source: 51 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Run three-way field sync on a concurrent local and remote edit")
val root = _ul_spec_temp_root("scv-ul-sys-sync-")
val (sync_json, sync_rc) = lifecycle_sync_json(
    root, "bind_sys_1", "review", "rvw_sys_1", "status",
    "open", "approved", "changes_requested", "field_split",
    "idem-sync-1", "2026-08-25T00:00:00Z", true
)
expect(sync_rc).to_equal(0)
val sync_ev = json_to_evidence(sync_json, "devhub/sync")
expect(sync_ev.parse_ok).to_equal(true)
val sync_oracle = oracle_spec("devhub/sync", [
    check_exact_selector(selector_json_pointer("/output_version"), "devhub/v1"),
    check_exact_selector(selector_json_pointer("/status"), "conflict"),
    check_exact_selector(selector_json_pointer("/binding_id"), "bind_sys_1"),
    check_exact_selector(selector_json_pointer("/field"), "status"),
    check_exact_selector(selector_json_pointer("/action"), "conflict"),
    check_exact_selector(selector_json_pointer("/value"), ""),
    check_ignore("/event_id", "SHA-256 derived event identity"),
    check_ignore("/conflict_id", "SHA-256 derived conflict identity"),
    check_exact_selector(selector_json_pointer("/conflict_persisted"), "true"),
    check_exact_selector(selector_json_pointer("/outbox_enqueued"), "true")
])
expect(compare_evidence(sync_ev, sync_oracle).status).to_equal(EvidenceStatus.passed)

step("Verify provider-status preserves capability distinctions and fails closed when disabled")
val (ps_json, ps_rc) = lifecycle_provider_status_json(root, "", "ormastes/simple", false)
expect(ps_rc).to_equal(0)
val ps_ev = json_to_evidence(ps_json, "devhub/provider-status")
expect(ps_ev.parse_ok).to_equal(true)
val ps_oracle = oracle_spec("devhub/provider-status", [
    check_exact_selector(selector_json_pointer("/output_version"), "devhub/v1"),
    check_exact_selector(selector_json_pointer("/status"), "ok"),
    check_exact_selector(selector_json_pointer("/providers/0/provider_id"), "local_scv"),
    check_exact_selector(selector_json_pointer("/providers/0/api_version"), "scv-lifecycle/1"),
    check_exact_selector(selector_json_pointer("/providers/0/available"), "true"),
    check_exact_selector(selector_json_pointer("/providers/0/status"), "available"),
    check_exact_selector(selector_json_pointer("/providers/0/code"), ""),
    check_exact_selector(selector_json_pointer("/providers/0/inline_threads"), "false"),
    check_exact_selector(selector_json_pointer("/providers/0/merge_queue"), "false"),
    check_exact_selector(selector_json_pointer("/providers/1/provider_id"), "github"),
    check_exact_selector(selector_json_pointer("/providers/1/api_version"), "github-rest-v3"),
    check_exact_selector(selector_json_pointer("/providers/1/available"), "false"),
    check_exact_selector(selector_json_pointer("/providers/1/status"), "unavailable"),
    check_exact_selector(selector_json_pointer("/providers/1/code"), "PROVIDER_EXPERIMENTAL_DISABLED"),
    check_exact_selector(selector_json_pointer("/providers/1/pre_commit_review"), "false"),
    check_exact_selector(selector_json_pointer("/providers/1/patchsets"), "false"),
    check_exact_selector(selector_json_pointer("/providers/1/inline_threads"), "true"),
    check_exact_selector(selector_json_pointer("/providers/1/merge_queue"), "true")
])
expect(compare_evidence(ps_ev, ps_oracle).status).to_equal(EvidenceStatus.passed)
dir_remove_all(root)
```

</details>

#### enforces release immutability, distinct entities, and live sj review subprocess capture

_Requirements: `REQ-006`, `REQ-007`, `REQ-009`_

**Manual warnings:**
- invalid manual visibility metadata: # @manual_section: Release immutability, entity separation, and live sj CLI subprocess (expected show, folded, detail, or skip)


- Verify release candidate transitions and immutable published release withdrawal
   - Artifact capture: after_step
   - Evidence: artifact verified by 2 expected checks
   - Expected: lifecycle_release_transition(rel, "publication_ready").code equals `LIFECYCLE_RELEASE_IMMUTABLE`
   - Expected: lifecycle_release_transition(rel, "withdrawn").status equals `withdrawn`
- Verify Feature, Task, and LifecycleRun remain distinct linked entities
   - Artifact capture: after_step
- Execute real sj review open subprocess via capture_exec and verify disk envelope
   - Artifact capture: after_step
   - Evidence: artifact verified by 2 expected checks
   - Expected: compare_evidence(exec_ev, exec_oracle).status equals `EvidenceStatus.passed`
   - Expected: compare_evidence(scvl_ev, scvl_oracle).status equals `EvidenceStatus.passed`


<details>
<summary>Executable SSpec</summary>

Runnable source: 83 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Verify release candidate transitions and immutable published release withdrawal")
val cand = ReleaseCandidate(
    candidate_id: "rc_1", version: "1.0.0-rc.1", line_id: "release/1.0",
    source_revision_id: "rev_1", gate_bundle_id: "gb_1", artifact_set_id: "art_1",
    review_id: "rvw_1", state: "reviewed"
)
expect(lifecycle_candidate_transition(cand, "publication_ready").ok).to_be(true)
expect(lifecycle_candidate_transition(cand, "abandoned").ok).to_be(true)
val rel = ReleaseIdentity(
    release_id: "rel_1", version: "1.0.0", line_id: "release/1.0",
    source_revision_id: "rev_1", source_tree_hash: "tree_1",
    git_commit_oid: "0123456789abcdef", git_tag_object_oid: "fedcba9876543210",
    gate_bundle_id: "gb_1", artifact_set_id: "art_1",
    sbom_ids: ["sbom_1"], provenance_ids: ["prov_1"], publication_ids: ["pub_1"],
    state: "published", immutable: true
)
expect(lifecycle_release_transition(rel, "publication_ready").code).to_equal("LIFECYCLE_RELEASE_IMMUTABLE")
expect(lifecycle_release_transition(rel, "withdrawn").status).to_equal("withdrawn")

step("Verify Feature, Task, and LifecycleRun remain distinct linked entities")
val feat = Feature(
    feature_id: "FEAT-100", title: "Unified lifecycle", state: "active", owner: "scv-team",
    goal: "Typed lifecycle", acceptance_ids: ["AC-1"], document_paths: ["doc/05_design/app/tools/scv_jj_git_devhub_spipe_unified_lifecycle.md"],
    task_ids: ["TASK-100"]
)
val task = Task(task_id: "TASK-100", feature_id: "FEAT-100", title: "Verify lifecycle", state: "open", owner: "scv-team", change_ids: ["chg_1"])
val run = LifecycleRun(run_id: "RUN-100", feature_id: "FEAT-100", task_id: "TASK-100", change_id: "chg_1", base_revision_id: "rev_0", state: "running")
expect(lifecycle_feature_validate(feat).ok).to_be(true)
expect(lifecycle_task_validate(task, feat).ok).to_be(true)
expect(lifecycle_run_validate(run, task).ok).to_be(true)

step("Execute real sj review open subprocess via capture_exec and verify disk envelope")
val root = _ul_spec_temp_root("scv-ul-sys-exec-")
val simple_bin = _ul_spec_simple_bin()
val exec_cap = capture_exec(simple_bin, [
    "run", "src/app/sj/review_main.spl", "open",
    "--root", root,
    "--review", "rvw_exec_1",
    "--change", "chg_exec_1",
    "--base", "rev_base_0",
    "--head", "rev_head_1",
    "--profile", "R2"
])
val exec_ev = exec_to_evidence(exec_cap, "exec/sj-review-open")
val exec_oracle = oracle_spec("exec/sj-review-open", [
    check_exact("exec/sj-review-open.command", simple_bin),
    check_exact("exec/sj-review-open.args.0", "run"),
    check_exact("exec/sj-review-open.args.1", "src/app/sj/review_main.spl"),
    check_exact("exec/sj-review-open.args.2", "open"),
    check_exact("exec/sj-review-open.args.3", "--root"),
    check_exact("exec/sj-review-open.args.4", root),
    check_exact("exec/sj-review-open.args.5", "--review"),
    check_exact("exec/sj-review-open.args.6", "rvw_exec_1"),
    check_exact("exec/sj-review-open.args.7", "--change"),
    check_exact("exec/sj-review-open.args.8", "chg_exec_1"),
    check_exact("exec/sj-review-open.args.9", "--base"),
    check_exact("exec/sj-review-open.args.10", "rev_base_0"),
    check_exact("exec/sj-review-open.args.11", "--head"),
    check_exact("exec/sj-review-open.args.12", "rev_head_1"),
    check_exact("exec/sj-review-open.args.13", "--profile"),
    check_exact("exec/sj-review-open.args.14", "R2"),
    check_exact("exec/sj-review-open.exit_code", "0"),
    check_ignore("exec/sj-review-open.duration_ms", "wall clock duration varies per host"),
    check_exact("exec/sj-review-open.launch_ok", "true"),
    check_ignore("exec/sj-review-open.stdout", "stdout includes compiler startup diagnostics alongside JSON line"),
    _ul_spec_ignore_optional("exec/sj-review-open.stdout.lines", "variable diagnostic lines from runner"),
    check_ignore("exec/sj-review-open.stderr", "runtime process_run captures stdout only"),
    _ul_spec_ignore_optional("exec/sj-review-open.stderr.lines", "optional stderr lines")
])
expect(compare_evidence(exec_ev, exec_oracle).status).to_equal(EvidenceStatus.passed)

val review_scvl_path = root + "/.scv/lifecycle/review/rvw_exec_1.scvl"
val scvl_cap = capture_file(review_scvl_path)
val scvl_ev = file_capture_to_evidence(scvl_cap, "store/review")
val scvl_oracle = oracle_spec("store/review", [
    check_exact("store/review.path", review_scvl_path),
    check_exact("store/review.exists", "true"),
    check_full_pattern("store/review.size_bytes", "digit:*"),
    check_full_pattern("store/review.sha256", "hex:64")
])
expect(compare_evidence(scvl_ev, scvl_oracle).status).to_equal(EvidenceStatus.passed)
expect(scvl_cap.raw_text).to_contain("scv-lifecycle/1|review|rvw_exec_1|")
dir_remove_all(root)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 4 |
| Active scenarios | 4 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


## Related Documentation

- **Requirements:** `doc/02_requirements/feature/scv_jj_git_devhub_spipe_unified_lifecycle.md`
- **Plan:** `doc/03_plan/sys_test/scv_jj_git_devhub_spipe_unified_lifecycle.md`
- **Design:** `doc/05_design/app/tools/scv_jj_git_devhub_spipe_unified_lifecycle.md`
- **Research:** `doc/01_research/app/tools/scv/scv_jj_git_devhub_spipe_unified_lifecycle_2026-08-25.md`


</details>
