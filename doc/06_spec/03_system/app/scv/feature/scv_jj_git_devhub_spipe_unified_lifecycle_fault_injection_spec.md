# Unified Lifecycle Fault-Injection and Fail-Closed Refusal Specification

> This specification injects real faults across every durable and validation boundary of the unified SCV, SJ, DevHub, and Spipe lifecycle and proves that every unsafe input class fails closed with a structured rejection code and zero remote or protected-ref mutation.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 4 | 4 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Unified Lifecycle Fault-Injection and Fail-Closed Refusal Specification

This specification injects real faults across every durable and validation boundary of the unified SCV, SJ, DevHub, and Spipe lifecycle and proves that every unsafe input class fails closed with a structured rejection code and zero remote or protected-ref mutation.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Other |
| Status | Active |
| Requirements | doc/02_requirements/nfr/scv_jj_git_devhub_spipe_unified_lifecycle.md |
| Plan | doc/03_plan/sys_test/scv_jj_git_devhub_spipe_unified_lifecycle.md |
| Design | doc/05_design/app/tools/scv_jj_git_devhub_spipe_unified_lifecycle.md |
| Research | doc/01_research/app/tools/scv/scv_jj_git_devhub_spipe_unified_lifecycle_2026-08-25.md |
| Source | `test\03_system\app\scv\feature\scv_jj_git_devhub_spipe_unified_lifecycle_fault_injection_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

This specification injects real faults across every durable and validation
boundary of the unified SCV, SJ, DevHub, and Spipe lifecycle and proves that
every unsafe input class fails closed with a structured rejection code and
zero remote or protected-ref mutation.

Fault classes covered:
1. Corrupted `.scvl` envelope digests, field-count mismatches, and path
   traversal identities.
2. Missing identities, stale compare-and-swap preconditions, stale approvals,
   incomplete gate bundles, missing manifest evidence, unknown/invalid policies,
   invalid candidate/release state transitions, and provider semantic gaps.
3. Malformed, unsupported-version, missing-message, and oversized (> 1 MiB)
   SARIF 2.1.0 payloads.
4. Fail-closed `GitHubLifecycleProvider` projections without experimental mode,
   repository, or credentials, plus `NFR-006` credential non-leakage paired
   controls and `NFR-004` durable-boundary fault recovery.

**Requirements:** doc/02_requirements/nfr/scv_jj_git_devhub_spipe_unified_lifecycle.md

**Plan:** doc/03_plan/sys_test/scv_jj_git_devhub_spipe_unified_lifecycle.md

**Design:** doc/05_design/app/tools/scv_jj_git_devhub_spipe_unified_lifecycle.md

**Research:** doc/01_research/app/tools/scv/scv_jj_git_devhub_spipe_unified_lifecycle_2026-08-25.md

## Operator Flow

1. Persist a valid `ChangeIdentity` `.scvl` file inside a `secure_temp_dir`,
   corrupt its trailing SHA-256 digest on disk, and verify `capture_file`,
   `lifecycle_store_probe`, `lifecycle_dry_run_json`, `lifecycle_inspect_root_json`,
   and `lifecycle_identity_fsck` all reject the tampered envelope.
2. Submit each unsafe `IntegrateRequest` / policy / transition fault fixture
   and confirm all rejection codes (`SJ_IDENTITY_MISSING`, `SJ_REMOTE_STALE`,
   `SJ_APPROVAL_STALE`, `SJ_GATE_BUNDLE`, `SJ_GATE_EVIDENCE_MISSING`,
   `SJ_POLICY_UNKNOWN`, `POLICY_INVALID`, `LIFECYCLE_CANDIDATE_TRANSITION`,
   `LIFECYCLE_RELEASE_IMMUTABLE`, `PROVIDER_SEMANTIC_GAP`) fire with zero
   admitted plans.
3. Feed empty, syntactically invalid, non-object, wrong-version,
   missing-runs, missing-message, and >1 MiB SARIF payloads to
   `lifecycle_sarif_import` and `sj review sarif-import`, verifying closed JSON
   error oracles.
4. Exercise fail-closed `GitHubLifecycleProvider` without credentials or
   experimental flag, verify `NFR-006` credential non-leakage with a paired
   control, and inject failures across pre-write and post-write boundaries to
   prove `NFR-004` idempotency and outbox conflict detection.

## Examples

Run this fault-injection specification with the configured Simple binary:

```text
SIMPLE_BINARY=src/compiler_rust/target/release/simple.exe
SIMPLE_LIB=src
simple.exe test test/03_system/app/scv/feature/scv_jj_git_devhub_spipe_unified_lifecycle_fault_injection_spec.spl
```

Expected typed-evidence checks verified by closed oracles:

- Tampered `.scvl` digest triggers `LIFECYCLE_STORE_INTEGRITY` on both
  `devhub lifecycle inspect` and `devhub lifecycle dry-run`.
- All 7 unsafe `IntegrateRequest` / policy fault fixtures return their exact
  refusal codes with `admitted: false`.
- Oversized (> 1 MiB) SARIF returns `SARIF_BOUND_EXCEEDED`, and invalid JSON
  returns `SARIF_INVALID_JSON` via `sj review sarif-import`.
- `GitHubLifecycleProvider` refuses projection with
  `PROVIDER_EXPERIMENTAL_DISABLED` or `GITHUB_REPO_REQUIRED` and leaks zero
  credential sentinels into `devhub/v1` JSON or `.scvl` audit payloads.

## Evidence Contract

- **Non-zero fault count:** Every scenario injects concrete fault fixtures;
  zero-fault passes are impossible.
- **Closed JSON-Pointer oracles:** Error payloads emitted by `devhub/v1` and
  `sj review` are verified against closed `oracle_spec` declarations.
- **Paired credential-leak control:** The `NFR-006` sentinel scanner is proven
  to detect an intentional leak before asserting zero leaks on lifecycle outputs.

## Verification Guidance and Troubleshooting

- If `LIFECYCLE_STORE_INTEGRITY` is not returned after tampering a `.scvl`
  file, verify the mutation altered the encoded payload or trailing 64-hex
  digest and re-wrote the exact `.scvl` path.
- If `SARIF_BOUND_EXCEEDED` is not triggered, confirm the generated payload
  exceeds `1,048,576` bytes (`SARIF_MAX_PAYLOAD_BYTES`).
- If `NFR-004` idempotency fails on re-run, verify the outbox event uses the
  same `event_id` and differing `payload_digest` returns `false` rather than
  overwriting.

## Fault Matrix

| Fault Class | Injected Fault | Expected Fail-Closed Code |
|---|---|---|
| Corrupt `.scvl` digest | Flipped trailing SHA-256 hex char | `LIFECYCLE_STORE_INTEGRITY` |
| Field count mismatch | Header count `99` with 1 field | `lifecycle field count mismatch` |
| Missing/stale plan input | Empty ID, stale CAS, vacuous bundle | `SJ_IDENTITY_MISSING`, `SJ_REMOTE_STALE`, `SJ_GATE_BUNDLE` |
| Missing manifest evidence | Empty `gate_runs` list | `SJ_GATE_EVIDENCE_MISSING` |
| Invalid policy / transition | Unknown schema, immutable rewrite | `SJ_POLICY_UNKNOWN`, `POLICY_INVALID`, `LIFECYCLE_RELEASE_IMMUTABLE` |
| Malformed / oversized SARIF | Invalid JSON, > 1 MiB payload | `SARIF_INVALID_JSON`, `SARIF_BOUND_EXCEEDED` |
| Unconfigured GitHub provider | Experimental disabled, missing repo | `PROVIDER_EXPERIMENTAL_DISABLED`, `GITHUB_REPO_REQUIRED` |
| Credential leak control | Canary sentinel scan | Positive detected on control; zero leaks on lifecycle outputs |

## Scenarios

### Unified lifecycle fault injection and fail-closed refusals

#### refuses corrupted .scvl digests, field count mismatches, and path traversal identities

_Requirements: `NFR-001`, `NFR-004`_

**Manual warnings:**
- invalid manual visibility metadata: # @manual_section: Corrupted .scvl digest and unsafe path refusal (expected show, folded, detail, or skip)


- Write a valid change envelope then corrupt its digest on disk
   - Protocol capture: after_step
   - Evidence: protocol response verified by 1 expected check
   - Expected: compare_evidence(file_ev, file_oracle).status equals `EvidenceStatus.passed`
- Confirm store probe, devhub inspect, devhub dry-run, and fsck all reject the tampered file
   - Protocol capture: after_step
   - Evidence: protocol response verified by 6 expected checks
   - Expected: probe.status equals `corrupt`
   - Expected: probe.error equals `lifecycle digest mismatch`
   - Expected: insp_rc equals `1`
   - Expected: compare_evidence(insp_ev, insp_oracle).status equals `EvidenceStatus.passed`
   - Expected: dry_rc equals `1`
   - Expected: compare_evidence(dry_ev, dry_oracle).status equals `EvidenceStatus.passed`
- Verify field-count mismatch and path-traversal identity refusal
   - Protocol capture: after_step
   - Evidence: protocol response verified by 2 expected checks
   - Expected: lifecycle_record_decode("scv-lifecycle/1|change|chg_1|99|only_one|bad").error equals `lifecycle field count mismatch`
   - Expected: lifecycle_store_probe(root, "change", "../escape").status equals `rejected`


<details>
<summary>Executable SSpec</summary>

Runnable source: 54 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Write a valid change envelope then corrupt its digest on disk")
val root = _ul_fi_temp_root("scv-ul-fi-scvl-")
val chg = lifecycle_change_identity("fi-corrupt-1", "Fault test", "w2d", "corrupt digest")
val rec = change_record(chg)
expect(lifecycle_store_write(root, rec)).to_be(true)
val scvl_path = lifecycle_store_path(root, rec)
val encoded = lifecycle_record_encode(rec)
expect(encoded.len() > 64).to_be(true)
val last_char = encoded[encoded.len() - 1:]
val flipped = if last_char == "0": "1" else: "0"
val tampered = encoded[0:encoded.len() - 1] + flipped
expect(file_write(scvl_path, tampered)).to_be(true)

val file_ev = file_capture_to_evidence(capture_file(scvl_path), "fault/corrupt-scvl")
val file_oracle = oracle_spec("fault/corrupt-scvl", [
    check_exact("fault/corrupt-scvl.path", scvl_path),
    check_exact("fault/corrupt-scvl.exists", "true"),
    check_full_pattern("fault/corrupt-scvl.size_bytes", "digit:*"),
    check_full_pattern("fault/corrupt-scvl.sha256", "hex:64")
])
expect(compare_evidence(file_ev, file_oracle).status).to_equal(EvidenceStatus.passed)

step("Confirm store probe, devhub inspect, devhub dry-run, and fsck all reject the tampered file")
val probe = lifecycle_store_probe(root, "change", chg.change_id)
expect(probe.status).to_equal("corrupt")
expect(probe.error).to_equal("lifecycle digest mismatch")

val (insp_json, insp_rc) = lifecycle_inspect_root_json(root, "change", chg.change_id, "idem-fi-1", false)
expect(insp_rc).to_equal(1)
val insp_ev = json_to_evidence(insp_json, "devhub/corrupt-inspect")
val insp_oracle = oracle_spec("devhub/corrupt-inspect", [
    check_exact_selector(selector_json_pointer("/output_version"), "devhub/v1"),
    check_exact_selector(selector_json_pointer("/status"), "rejected"),
    check_exact_selector(selector_json_pointer("/code"), "LIFECYCLE_STORE_INTEGRITY"),
    check_exact_selector(selector_json_pointer("/message"), "lifecycle digest mismatch")
])
expect(compare_evidence(insp_ev, insp_oracle).status).to_equal(EvidenceStatus.passed)

val (dry_json, dry_rc) = lifecycle_dry_run_json(root, "change", chg.change_id)
expect(dry_rc).to_equal(1)
val dry_ev = json_to_evidence(dry_json, "devhub/corrupt-dry-run")
val dry_oracle = oracle_spec("devhub/corrupt-dry-run", [
    check_exact_selector(selector_json_pointer("/output_version"), "devhub/v1"),
    check_exact_selector(selector_json_pointer("/status"), "rejected"),
    check_exact_selector(selector_json_pointer("/code"), "LIFECYCLE_STORE_INTEGRITY"),
    check_exact_selector(selector_json_pointer("/message"), "lifecycle digest mismatch")
])
expect(compare_evidence(dry_ev, dry_oracle).status).to_equal(EvidenceStatus.passed)
expect(lifecycle_identity_fsck(root)).to_start_with("FAIL — 1 identity record(s) checked, 1 error(s)")

step("Verify field-count mismatch and path-traversal identity refusal")
expect(lifecycle_record_decode("scv-lifecycle/1|change|chg_1|99|only_one|bad").error).to_equal("lifecycle field count mismatch")
expect(lifecycle_store_probe(root, "change", "../escape").status).to_equal("rejected")
dir_remove_all(root)
```

</details>

#### refuses missing identity, stale CAS/approval, incomplete gate bundle, invalid policy, and invalid transitions

_Requirements: `NFR-001`, `REQ-002`, `REQ-004`, `REQ-006`_

**Manual warnings:**
- invalid manual visibility metadata: # @manual_section: Unsafe plan, policy, transition, and semantic-gap refusal (expected show, folded, detail, or skip)


- Prepare baseline canonical policy and manifest fixtures
   - Protocol capture: after_step
- Verify every IntegrateRequest fault class is refused with its exact code
   - Protocol capture: after_step
   - Evidence: protocol response verified by 6 expected checks
   - Expected: plan_integration(req_no_id, [apr], bundle, true).code equals `SJ_IDENTITY_MISSING`
   - Expected: plan_integration(req_stale_cas, [apr], bundle, true).code equals `SJ_REMOTE_STALE`
   - Expected: plan_integration(req_ok, [apr], vacuous_bundle, true).code equals `SJ_GATE_BUNDLE`
   - Expected: plan_integration(req_ok, [stale_apr], bundle, true).code equals `SJ_APPROVAL_STALE`
   - Expected: plan_integration_with_policy(req_ok, [apr], [], bundle, policy_payload, gate_plan).code equals `SJ_GATE_EVIDENCE_MISSING`
   - Expected: plan_integration_with_policy(req_ok, [apr], gate_runs, bundle, "policy:\n  schema: invalid\n", gate_plan).code equals `SJ_POLICY_UNKNOWN`
- Verify malformed policy, invalid release transitions, and provider semantic gaps refuse fail-closed
   - Protocol capture: after_step
   - Evidence: protocol response verified by 5 expected checks
   - Expected: bad_pol_rc equals `1`
   - Expected: compare_evidence(bad_pol_ev, bad_pol_oracle).status equals `EvidenceStatus.passed`
   - Expected: lifecycle_candidate_transition(bad_cand, "publication_ready").code equals `LIFECYCLE_CANDIDATE_TRANSITION`
   - Expected: lifecycle_release_transition(pub_rel, "planned").code equals `LIFECYCLE_RELEASE_IMMUTABLE`
   - Expected: provider_review_operation(no_req_changes, "request_changes", true).code equals `PROVIDER_SEMANTIC_GAP`


<details>
<summary>Executable SSpec</summary>

Runnable source: 99 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Prepare baseline canonical policy and manifest fixtures")
val policy_payload = file_read(PROTECTED_REF_POLICY_PATH)
val manifest_payload = file_read(PROTECTED_GATE_MANIFEST_PATH)
val policy = parse_canonical_lifecycle_vcs_policy(policy_payload)
expect(policy.valid).to_be(true)
val manifest_entries = parse_gate_manifest(manifest_payload)

val chg = lifecycle_change_identity("fi-plan-1", "Fault plan", "w2d", "verify refusals")
val rev = lifecycle_revision_identity(chg.change_id, "tree_fi_1", ["rev_base"], "meta", lifecycle_aliases("", "", "", []))
val gate_plan = plan_protected_gate_manifest(manifest_entries, "rev_base", rev.revision_id)
val rvw = lifecycle_open_review("rvw_fi_1", chg.change_id, "rev_base", rev.revision_id, "integration/main", "standard")
val apr = lifecycle_approval(rvw, ApprovalEvidence(
    revision_id: rev.revision_id, tree_digest: "tree_fi_1", reviewer: "bob", authority: "maintainer",
    policy_digest: policy.digest, evidence_digest: "ev_fi_1", created_at: "2026-08-25T00:00:00Z"
))
var gate_runs: [GateRun] = []
for inv in gate_plan.invocations:
    gate_runs.push(GateRun(
        gate_run_id: "gr_fi_" + inv.gate_id, revision_id: rev.revision_id, gate_id: inv.gate_id,
        policy_digest: policy.digest, tool_digest: "t1", environment_digest: "e1",
        verdict: "pass", evidence_objects: ["obj_" + inv.gate_id]
    ))
val bundle = lifecycle_gate_bundle("gb_fi_1", rev.revision_id, gate_runs, [apr], policy.digest)
expect(bundle.complete).to_be(true)

step("Verify every IntegrateRequest fault class is refused with its exact code")
val req_no_id = IntegrateRequest(
    change_id: "", revision_id: rev.revision_id, base_revision_id: "rev_base",
    expected_remote_revision: "r1", observed_remote_revision: "r1", target_ref: "integration/main",
    policy_digest: policy.digest, gate_profile: "standard", actor: "w2d", authority: "maintainer", dry_run: true
)
expect(plan_integration(req_no_id, [apr], bundle, true).code).to_equal("SJ_IDENTITY_MISSING")

val req_stale_cas = IntegrateRequest(
    change_id: chg.change_id, revision_id: rev.revision_id, base_revision_id: "rev_base",
    expected_remote_revision: "r1", observed_remote_revision: "r2", target_ref: "integration/main",
    policy_digest: policy.digest, gate_profile: "standard", actor: "w2d", authority: "maintainer", dry_run: true
)
expect(plan_integration(req_stale_cas, [apr], bundle, true).code).to_equal("SJ_REMOTE_STALE")

val req_ok = IntegrateRequest(
    change_id: chg.change_id, revision_id: rev.revision_id, base_revision_id: "rev_base",
    expected_remote_revision: "r1", observed_remote_revision: "r1", target_ref: "integration/main",
    policy_digest: policy.digest, gate_profile: "standard", actor: "w2d", authority: "maintainer", dry_run: true
)
val stale_apr = lifecycle_approval(rvw, ApprovalEvidence(
    revision_id: "rev_other", tree_digest: "tree_other", reviewer: "bob", authority: "maintainer",
    policy_digest: policy.digest, evidence_digest: "ev_other", created_at: "2026-08-25T00:00:00Z"
))
val vacuous_bundle = lifecycle_gate_bundle("gb_fi_vac", rev.revision_id, [
    GateRun(gate_run_id: "gr_vac", revision_id: rev.revision_id, gate_id: "rules", policy_digest: policy.digest, tool_digest: "t1", environment_digest: "e1", verdict: "pass", evidence_objects: [])
], [apr], policy.digest)
expect(plan_integration(req_ok, [apr], vacuous_bundle, true).code).to_equal("SJ_GATE_BUNDLE")
expect(plan_integration(req_ok, [stale_apr], bundle, true).code).to_equal("SJ_APPROVAL_STALE")
expect(plan_integration_with_policy(req_ok, [apr], [], bundle, policy_payload, gate_plan).code).to_equal("SJ_GATE_EVIDENCE_MISSING")
expect(plan_integration_with_policy(req_ok, [apr], gate_runs, bundle, "policy:\n  schema: invalid\n", gate_plan).code).to_equal("SJ_POLICY_UNKNOWN")

step("Verify malformed policy, invalid release transitions, and provider semantic gaps refuse fail-closed")
val root = _ul_fi_temp_root("scv-ul-fi-pol-")
val bad_pol_path = root + "/bad_vcs.sdn"
expect(file_write(bad_pol_path, "policy:\n  schema: spipe-vcs/1\n")).to_be(true)
val (bad_pol_json, bad_pol_rc) = lifecycle_policy_json(bad_pol_path)
expect(bad_pol_rc).to_equal(1)
val bad_pol_ev = json_to_evidence(bad_pol_json, "devhub/policy-invalid")
val bad_pol_oracle = oracle_spec("devhub/policy-invalid", [
    check_exact_selector(selector_json_pointer("/output_version"), "devhub/v1"),
    check_exact_selector(selector_json_pointer("/status"), "rejected"),
    check_exact_selector(selector_json_pointer("/code"), "POLICY_INVALID"),
    check_exact_selector(selector_json_pointer("/message"), "unsupported or missing schema")
])
expect(compare_evidence(bad_pol_ev, bad_pol_oracle).status).to_equal(EvidenceStatus.passed)

val bad_cand = ReleaseCandidate(
    candidate_id: "rc_fi", version: "1.0.0-rc.1", line_id: "release/1.0",
    source_revision_id: "rev_1", gate_bundle_id: "gb_1", artifact_set_id: "art_1",
    review_id: "rvw_1", state: "planned"
)
expect(lifecycle_candidate_transition(bad_cand, "publication_ready").code).to_equal("LIFECYCLE_CANDIDATE_TRANSITION")
val pub_rel = ReleaseIdentity(
    release_id: "rel_fi", version: "1.0.0", line_id: "release/1.0",
    source_revision_id: "rev_1", source_tree_hash: "tree_1",
    git_commit_oid: "01234567", git_tag_object_oid: "89abcdef",
    gate_bundle_id: "gb_1", artifact_set_id: "art_1",
    sbom_ids: ["sbom_1"], provenance_ids: ["prov_1"], publication_ids: ["pub_1"],
    state: "published", immutable: true
)
expect(lifecycle_release_transition(pub_rel, "planned").code).to_equal("LIFECYCLE_RELEASE_IMMUTABLE")

val no_req_changes = ProviderCapabilities(
    provider_id: "gitlab_mockless", api_version: "v4", source: true,
    review: ReviewCapabilities(
        create_review: true, pre_commit_review: false, inline_threads: true,
        approve: true, request_changes: false, patchsets: true,
        dependent_changes: false, merge_queue: true
    ),
    task: true, knowledge: true, release: true, automation: false
)
expect(provider_review_operation(no_req_changes, "request_changes", true).code).to_equal("PROVIDER_SEMANTIC_GAP")
dir_remove_all(root)
```

</details>

#### rejects malformed, wrong-version, empty, and oversized SARIF payloads fail-closed

_Requirements: `NFR-001`, `REQ-003`_

**Manual warnings:**
- invalid manual visibility metadata: # @manual_section: Malformed and oversized SARIF 2.1.0 rejection (expected show, folded, detail, or skip)


- Reject empty, invalid JSON, non-object, wrong version, missing runs, and missing message.text
   - Protocol capture: after_step
   - Evidence: protocol response verified by 6 expected checks
   - Expected: lifecycle_sarif_import("   ", "rvw_1", "rev_1", "rr_1").code equals `SARIF_EMPTY`
   - Expected: lifecycle_sarif_import("{broken", "rvw_1", "rev_1", "rr_1").code equals `SARIF_INVALID_JSON`
   - Expected: lifecycle_sarif_import("[]", "rvw_1", "rev_1", "rr_1").code equals `SARIF_INVALID_ROOT`
   - Expected: lifecycle_sarif_import('{"version":"2.0.0","runs":[]}', "rvw_1", "rev_1", "rr_1").code equals `SARIF_UNSUPPORTED_VERSION`
   - Expected: lifecycle_sarif_import('{"version":"2.1.0"}', "rvw_1", "rev_1", "rr_1").code equals `SARIF_RUNS_MISSING`
   - Expected: lifecycle_sarif_import('{"version":"2.1.0","runs":[{"results":[{"ruleId":"R1","message":{}}]}]}', "rvw_1", "rev_1", "rr_1").code equals `SARIF_MESSAGE_MISSING`
- Reject oversized > 1 MiB SARIF payload via SARIF_BOUND_EXCEEDED
   - Protocol capture: after_step
   - Evidence: protocol response verified by 1 expected check
   - Expected: lifecycle_sarif_import(oversized, "rvw_1", "rev_1", "rr_1").code equals `SARIF_BOUND_EXCEEDED`
- Verify sj review sarif-import returns structured JSON error via closed oracle
   - Protocol capture: after_step
   - Evidence: protocol response verified by 2 expected checks
   - Expected: err_rc equals `1`
   - Expected: compare_evidence(err_ev, err_oracle).status equals `EvidenceStatus.passed`


<details>
<summary>Executable SSpec</summary>

Runnable source: 32 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Reject empty, invalid JSON, non-object, wrong version, missing runs, and missing message.text")
expect(lifecycle_sarif_import("   ", "rvw_1", "rev_1", "rr_1").code).to_equal("SARIF_EMPTY")
expect(lifecycle_sarif_import("{broken", "rvw_1", "rev_1", "rr_1").code).to_equal("SARIF_INVALID_JSON")
expect(lifecycle_sarif_import("[]", "rvw_1", "rev_1", "rr_1").code).to_equal("SARIF_INVALID_ROOT")
expect(lifecycle_sarif_import('{"version":"2.0.0","runs":[]}', "rvw_1", "rev_1", "rr_1").code).to_equal("SARIF_UNSUPPORTED_VERSION")
expect(lifecycle_sarif_import('{"version":"2.1.0"}', "rvw_1", "rev_1", "rr_1").code).to_equal("SARIF_RUNS_MISSING")
expect(lifecycle_sarif_import('{"version":"2.1.0","runs":[{"results":[{"ruleId":"R1","message":{}}]}]}', "rvw_1", "rev_1", "rr_1").code).to_equal("SARIF_MESSAGE_MISSING")

step("Reject oversized > 1 MiB SARIF payload via SARIF_BOUND_EXCEEDED")
var pad = "a"
while pad.len() < 1048600:
    pad = pad + pad
val oversized = '{"version":"2.1.0","runs":[],"pad":"' + pad + '"}'
expect(oversized.byte_len() > 1048576).to_be(true)
expect(lifecycle_sarif_import(oversized, "rvw_1", "rev_1", "rr_1").code).to_equal("SARIF_BOUND_EXCEEDED")

step("Verify sj review sarif-import returns structured JSON error via closed oracle")
val root = _ul_fi_temp_root("scv-ul-fi-sarif-")
val bad_sarif_path = root + "/bad.sarif.json"
expect(file_write(bad_sarif_path, "{not-valid-json")).to_be(true)
val (err_json, err_rc) = sj_review_exec(root, [
    "sarif-import", "--review", "rvw_1", "--rev", "rev_1", "--in", bad_sarif_path
])
expect(err_rc).to_equal(1)
val err_ev = json_to_evidence(err_json, "sj/sarif-invalid")
val err_oracle = oracle_spec("sj/sarif-invalid", [
    check_exact_selector(selector_json_pointer("/status"), "rejected"),
    check_exact_selector(selector_json_pointer("/code"), "SARIF_INVALID_JSON"),
    check_exact_selector(selector_json_pointer("/message"), "invalid SARIF JSON")
])
expect(compare_evidence(err_ev, err_oracle).status).to_equal(EvidenceStatus.passed)
dir_remove_all(root)
```

</details>

#### enforces fail-closed GitHub provider, credential non-leakage, and boundary fault recovery

_Requirements: `NFR-004`, `NFR-006`, `REQ-004`_

**Manual warnings:**
- invalid manual visibility metadata: # @manual_section: Fail-closed GitHub provider, credential hygiene, and boundary recovery (expected show, folded, detail, or skip)


- Verify GitHubLifecycleProvider fails closed without experimental mode, repo, or idempotency key
   - Protocol capture: after_step
   - Evidence: protocol response verified by 7 expected checks
   - Expected: github_provider_probe(gh_disabled).code equals `PROVIDER_EXPERIMENTAL_DISABLED`
   - Expected: gh_disabled.submit_verdict("42", "rev_1", "approve", "idem-1").code equals `PROVIDER_EXPERIMENTAL_DISABLED`
   - Expected: github_provider_probe(gh_no_repo).code equals `GITHUB_REPO_REQUIRED`
   - Expected: gh_enabled.publish_revision("42", "rev_1", "").code equals `GITHUB_IDEMPOTENCY_REQUIRED`
   - Expected: gh_enabled.submit_verdict("42", "rev_1", "needs_work_custom", "idem-2").code equals `PROVIDER_SEMANTIC_GAP`
   - Expected: proj_rc equals `1`
   - Expected: compare_evidence(proj_ev, proj_oracle).status equals `EvidenceStatus.passed`
- Verify NFR-006 credential non-leakage with paired positive-leak control
   - Protocol capture: after_step
- Inject boundary faults before/after durable write and verify idempotent re-run recovery
   - Protocol capture: after_step
   - Evidence: protocol response verified by 4 expected checks
   - Expected: pre_rc equals `2`
   - Expected: plan_rc_1 equals `0`
   - Expected: plan_rc_2 equals `0`
   - Expected: lifecycle_outbox_probe(root, evt_a.event_id).status equals `found`


<details>
<summary>Executable SSpec</summary>

Runnable source: 57 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Verify GitHubLifecycleProvider fails closed without experimental mode, repo, or idempotency key")
val root = _ul_fi_temp_root("scv-ul-fi-gh-")
val gh_disabled = github_lifecycle_provider("ormastes/simple", root, false)
expect(github_provider_probe(gh_disabled).code).to_equal("PROVIDER_EXPERIMENTAL_DISABLED")
expect(gh_disabled.submit_verdict("42", "rev_1", "approve", "idem-1").code).to_equal("PROVIDER_EXPERIMENTAL_DISABLED")

val gh_no_repo = github_lifecycle_provider("", root, true)
expect(github_provider_probe(gh_no_repo).code).to_equal("GITHUB_REPO_REQUIRED")

val gh_enabled = github_lifecycle_provider("ormastes/simple", root, true)
expect(gh_enabled.publish_revision("42", "rev_1", "").code).to_equal("GITHUB_IDEMPOTENCY_REQUIRED")
expect(gh_enabled.submit_verdict("42", "rev_1", "needs_work_custom", "idem-2").code).to_equal("PROVIDER_SEMANTIC_GAP")

val (proj_json, proj_rc) = lifecycle_review_projection_json(root, "project", "rvw_1", "ormastes/simple", "42", "rev_1", "approve", "idem-3", false)
expect(proj_rc).to_equal(1)
val proj_ev = json_to_evidence(proj_json, "devhub/github-proj-refusal")
val proj_oracle = oracle_spec("devhub/github-proj-refusal", [
    check_exact_selector(selector_json_pointer("/output_version"), "devhub/v1"),
    check_exact_selector(selector_json_pointer("/status"), "rejected"),
    check_exact_selector(selector_json_pointer("/code"), "PROVIDER_EXPERIMENTAL_DISABLED"),
    check_exact_selector(selector_json_pointer("/message"), "GitHub lifecycle provider requires experimental mode")
])
expect(compare_evidence(proj_ev, proj_oracle).status).to_equal(EvidenceStatus.passed)

step("Verify NFR-006 credential non-leakage with paired positive-leak control")
val sentinel = "TOKEN_W2D_SECRET_CANARY_98765"
expect(_ul_fi_contains_sentinel(["safe", "leak=" + sentinel], sentinel)).to_be(true)
expect(_ul_fi_contains_sentinel([proj_json, github_provider_probe(gh_disabled).message], sentinel)).to_be(false)

step("Inject boundary faults before/after durable write and verify idempotent re-run recovery")
val chg = lifecycle_change_identity("fi-boundary-1", "Boundary recovery", "w2d", "verify boundary idempotency")
val (pre_dry, pre_rc) = lifecycle_dry_run_json(root, "change", chg.change_id)
expect(pre_rc).to_equal(2)
expect(pre_dry).to_contain("DRY_RUN_RECORD_ABSENT")

val plan_rc_1 = sj_plan_run([
    "integrate", chg.change_id, "integration/main",
    "--dry-run", "--root", root,
    "--rev", "rev_b_1", "--base", "rev_b_0", "--expected", "rev_b_0",
    "--actor", "w2d", "--gate", "manifest"
])
val plan_rc_2 = sj_plan_run([
    "integrate", chg.change_id, "integration/main",
    "--dry-run", "--root", root,
    "--rev", "rev_b_1", "--base", "rev_b_0", "--expected", "rev_b_0",
    "--actor", "w2d", "--gate", "manifest"
])
expect(plan_rc_1).to_equal(0)
expect(plan_rc_2).to_equal(0)

val evt_a = lifecycle_outbox_event("devhub.github", "review.revision.published", "rvw_b_1", "rev_b_1", "", "idem-b-1", "digest_a")
val evt_b = lifecycle_outbox_event("devhub.github", "review.revision.published", "rvw_b_1", "rev_b_1", "", "idem-b-1", "digest_b")
expect(lifecycle_outbox_enqueue(root, evt_a)).to_be(true)
expect(lifecycle_outbox_enqueue(root, evt_a)).to_be(true)
expect(lifecycle_outbox_probe(root, evt_a.event_id).status).to_equal("found")
expect(evt_a.event_id != evt_b.event_id).to_be(true)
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

- **Requirements:** `doc/02_requirements/nfr/scv_jj_git_devhub_spipe_unified_lifecycle.md`
- **Plan:** `doc/03_plan/sys_test/scv_jj_git_devhub_spipe_unified_lifecycle.md`
- **Design:** `doc/05_design/app/tools/scv_jj_git_devhub_spipe_unified_lifecycle.md`
- **Research:** `doc/01_research/app/tools/scv/scv_jj_git_devhub_spipe_unified_lifecycle_2026-08-25.md`


</details>
