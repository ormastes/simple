# SCV Config Solver, Conflict Store, Validated Host, and Multi-Hash Specification

> Covers end-to-end acceptance for SDN 3-way config merging (`solve_config_v1`, `scv solve config`), durable conflict storage and guarded resolution reuse (`solver_conflict_store_v1`, `scv solve conflicts` / `resolve`), registered validated solving (`solve_registered_validated_v1`, `solve_registered_config_validated_v1`), and purpose-separated multi-hashing (`hash_v1` SHA-256, BLAKE3-256, XXH3-128, and GXHash-128 capability status).

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 4 | 4 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# SCV Config Solver, Conflict Store, Validated Host, and Multi-Hash Specification

Covers end-to-end acceptance for SDN 3-way config merging (`solve_config_v1`, `scv solve config`), durable conflict storage and guarded resolution reuse (`solver_conflict_store_v1`, `scv solve conflicts` / `resolve`), registered validated solving (`solve_registered_validated_v1`, `solve_registered_config_validated_v1`), and purpose-separated multi-hashing (`hash_v1` SHA-256, BLAKE3-256, XXH3-128, and GXHash-128 capability status).

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Requirements | doc/02_requirements/feature/scv_full_phase2_2026-10-27.md |
| Plan | doc/03_plan/app/tools/scv_sdn_solver_gateway_master_plan_2026-10-26.md |
| Design | doc/05_design/scv_solver_host_v1_2026-10-27.md |
| Research | doc/01_research/local/scv_full_phase2_2026-10-27.md |
| Source | `test/03_system/app/scv/feature/scv_config_solver_and_conflicts_v1_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

Covers end-to-end acceptance for SDN 3-way config merging (`solve_config_v1`,
`scv solve config`), durable conflict storage and guarded resolution reuse
(`solver_conflict_store_v1`, `scv solve conflicts` / `resolve`), registered
validated solving (`solve_registered_validated_v1`,
`solve_registered_config_validated_v1`), and purpose-separated multi-hashing
(`hash_v1` SHA-256, BLAKE3-256, XXH3-128, and GXHash-128 capability status).

## Examples

```simple
val solved = solve_config_v1(req, pol, base, left, right)
expect(solved.result.conflicts).to_equal([])
expect(solved.candidate_sdn).to_contain("edit_debounce_ms: 250")
```

- Disjoint non-protected `config.sdn` edits merge cleanly and pass validated solve with a deterministic result key.
- Protected security/privacy policy downgrades emit `CONFIG_POLICY_DOWNGRADE` and refuse candidate output.
- Resolved conflict entries allow guarded reuse only when `base_model_id`, `left_model_id`, `right_model_id`, `policy_revision`, and `input_binding_key` match identically.
- `hash_v1` produces consistent SHA-256, BLAKE3-256, and XXH3-128 digests and refuses malformed or mismatched alias verification fail-closed.

## Recovery and troubleshooting

- If `CONFIG_POLICY_DOWNGRADE` occurs, revert weakening edits to `allow_secure_downgrade`, `record_private_transcripts`, `llm_proposals`, `mandatory_grammar_download`, or `nested_thread_pools`.
- If `scv_conflict_reuse_guarded_v1` returns `""`, the conflict is either unresolved or one of the model digests, `policy_revision`, or `routing_revision` changed; re-run conflict resolution under the new binding.
- If `solve_registered_validated_v1` returns `needs_inputs`, verify `--lock-sha256` matches the SHA-256 of `config/scv-providers.lock.sdn`.

## Scenarios

### SCV config solver, validated host, conflict store, and multi-hash v1

#### merges disjoint config preferences cleanly and runs validated scv solve config

- Prepare base, left, and right config.sdn variants plus registered provider lock
   - Artifact capture: after_step
- Verify direct solve_config_v1 and validated registered solve_registered_config_validated_v1
   - Artifact capture: after_step
   - Evidence: artifact verified by 8 expected checks
   - Expected: solved.result.conflicts equals `[]`
   - Expected: solved.candidate.is_some() is true
   - Expected: solved.result.execution_status equals `unqualified-builtin-execution`
   - Expected: validated.result.status equals `proposed`
   - Expected: validated.result.complete_proposal is true
   - Expected: validated.result.validation_status equals `validated`
   - Expected: validated.result.deterministic_result_key.len() equals `64`
   - Expected: validated.result.required_checks.len() equals `4`
- Execute scv solve config CLI with --validate and capture merged SDN artifact
   - Artifact capture: after_step
   - Evidence: artifact verified by 6 expected checks
   - Expected: file_write_bytes(root + "/base.sdn", base.bytes()) is true
   - Expected: file_write_bytes(root + "/left.sdn", left.bytes()) is true
   - Expected: file_write_bytes(root + "/right.sdn", right.bytes()) is true
   - Expected: cli.exit_code equals `0`
   - Expected: compare_evidence(file_ev, file_spec).status equals `EvidenceStatus.passed`
   - Expected: dir_remove_all(root) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 52 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req SCVN-C05
# @req SCVN-P04
# @req AT-C01
# @req AT-C03
step("Prepare base, left, and right config.sdn variants plus registered provider lock")
val root = cfg_solver_temp_root_v1("scv-cfg-solve-")
val (lock_pin, p_sha, m_sha, s_sha) = write_config_lock_fixtures_v1(root, "policy-v1")
val base = scv_config_fixture_source_v1()
val left = base.replace("gateway_profile: \"team_gateway\"", "gateway_profile: \"edge_gateway\"")
val right = base.replace("edit_debounce_ms: 150", "edit_debounce_ms: 250")

step("Verify direct solve_config_v1 and validated registered solve_registered_config_validated_v1")
val (req, pol) = make_cfg_solve_req_policy_v1(base, left, right, "policy-v1", p_sha, m_sha, s_sha)
val solved = solve_config_v1(req, pol, base, left, right)
expect(solved.result.conflicts).to_equal([])
expect(solved.candidate.is_some()).to_equal(true)
expect(solved.candidate_sdn).to_contain("edge_gateway")
expect(solved.candidate_sdn).to_contain("edit_debounce_ms: 250")
expect(solved.result.execution_status).to_equal("unqualified-builtin-execution")

val validated = solve_registered_config_validated_v1(root, lock_pin, req, pol, base, left, right, SdnStrictLimitsV1())
expect(validated.result.status).to_equal("proposed")
expect(validated.result.complete_proposal).to_equal(true)
expect(validated.result.validation_status).to_equal("validated")
expect(validated.result.deterministic_result_key.len()).to_equal(64)
expect(validated.result.required_checks.len()).to_equal(4)

step("Execute scv solve config CLI with --validate and capture merged SDN artifact")
expect(file_write_bytes(root + "/base.sdn", base.bytes())).to_equal(true)
expect(file_write_bytes(root + "/left.sdn", left.bytes())).to_equal(true)
expect(file_write_bytes(root + "/right.sdn", right.bytes())).to_equal(true)
val out_path = root + "/merged.sdn"
val cli = scv_solver_command_v1(root, [
    "config", "--base", root + "/base.sdn", "--left", root + "/left.sdn", "--right", root + "/right.sdn",
    "--lock-sha256", lock_pin, "--validate", "--out", out_path
])
expect(cli.exit_code).to_equal(0)
expect(cli.output).to_contain("status: proposed")
expect(cli.output).to_contain("validation_status: validated")

val file_ev = file_capture_to_evidence(capture_file(out_path), "scv.cfg.merged")
val file_spec = oracle_spec(
    "scv.cfg.merged",
    [
        check_exact("scv.cfg.merged.path", out_path),
        check_exact("scv.cfg.merged.exists", "true"),
        check_full_pattern("scv.cfg.merged.size_bytes", "digit:*"),
        check_full_pattern("scv.cfg.merged.sha256", "hex:64")
    ]
)
expect(compare_evidence(file_ev, file_spec).status).to_equal(EvidenceStatus.passed)
expect(dir_remove_all(root)).to_equal(true)
```

</details>

#### emits CONFIG_KEY_CONFLICT and CONFIG_POLICY_DOWNGRADE and enforces validated lock gates

- Verify CONFIG_KEY_CONFLICT on conflicting edits to the same config key
   - Text capture: after_step
   - Evidence: text output verified by 4 expected checks
   - Expected: solved_k.candidate.is_none() is true
   - Expected: solved_k.result.conflicts.len() equals `1`
   - Expected: solved_k.result.conflicts[0].code equals `CONFIG_KEY_CONFLICT`
   - Expected: solved_k.result.conflicts[0].subject equals `scv.capture.edit_debounce_ms`
- Verify protected-policy monotonicity across all five security/privacy flags
   - Text capture: after_step
   - Evidence: text output verified by 3 expected checks
   - Expected: solved_d.candidate.is_none() is true
   - Expected: solved_d.result.conflicts.len() equals `5`
   - Expected: c.code equals `CONFIG_POLICY_DOWNGRADE`
- Verify wrong lock SHA-256 fails closed to needs_inputs and bad policy invariant fails closed to conflicted
   - Text capture: after_step
   - Evidence: text output verified by 6 expected checks
   - Expected: bad_lock.status equals `needs_inputs`
   - Expected: bad_lock.deterministic_result_key equals ``
   - Expected: bad_val.status equals `conflicted`
   - Expected: bad_val.conflicts[0].code equals `VALIDATOR_FAILED:config.sdn:policy-invariants`
   - Expected: compare_evidence(proto_ev, proto_spec).status equals `EvidenceStatus.passed`
   - Expected: dir_remove_all(root) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 63 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req SCVN-C05
# @req SCVN-P04
# @req AT-C02
# @req AT-C04
# @req AT-C05
step("Verify CONFIG_KEY_CONFLICT on conflicting edits to the same config key")
val root = cfg_solver_temp_root_v1("scv-cfg-conflict-")
val (lock_pin, p_sha, m_sha, s_sha) = write_config_lock_fixtures_v1(root, "policy-v1")
val base = scv_config_fixture_source_v1()
val left_k = base.replace("edit_debounce_ms: 150", "edit_debounce_ms: 200")
val right_k = base.replace("edit_debounce_ms: 150", "edit_debounce_ms: 300")
val (req_k, pol_k) = make_cfg_solve_req_policy_v1(base, left_k, right_k, "policy-v1", p_sha, m_sha, s_sha)
val solved_k = solve_config_v1(req_k, pol_k, base, left_k, right_k)
expect(solved_k.candidate.is_none()).to_equal(true)
expect(solved_k.result.conflicts.len()).to_equal(1)
expect(solved_k.result.conflicts[0].code).to_equal("CONFIG_KEY_CONFLICT")
expect(solved_k.result.conflicts[0].subject).to_equal("scv.capture.edit_debounce_ms")

step("Verify protected-policy monotonicity across all five security/privacy flags")
var left_d = base.replace("allow_secure_downgrade: false", "allow_secure_downgrade: true")
left_d = left_d.replace("record_private_transcripts: false", "record_private_transcripts: true")
left_d = left_d.replace("llm_proposals: false", "llm_proposals: true")
var right_d = base.replace("mandatory_grammar_download: false", "mandatory_grammar_download: true")
right_d = right_d.replace("nested_thread_pools: false", "nested_thread_pools: true")
val (req_d, pol_d) = make_cfg_solve_req_policy_v1(base, left_d, right_d, "policy-v1", p_sha, m_sha, s_sha)
val solved_d = solve_config_v1(req_d, pol_d, base, left_d, right_d)
expect(solved_d.candidate.is_none()).to_equal(true)
expect(solved_d.result.conflicts.len()).to_equal(5)
for c in solved_d.result.conflicts:
    expect(c.code).to_equal("CONFIG_POLICY_DOWNGRADE")

step("Verify wrong lock SHA-256 fails closed to needs_inputs and bad policy invariant fails closed to conflicted")
val (req_v, pol_v) = make_cfg_solve_req_policy_v1(base, base, base, "policy-v1", p_sha, m_sha, s_sha)
val valid_cfg = "schema_version: 1\nallow_secure_downgrade: false\n"
val bad_lock = solve_registered_validated_v1(root, "0".repeat(64), req_v, pol_v, valid_cfg, valid_cfg, [], SdnStrictLimitsV1())
expect(bad_lock.status).to_equal("needs_inputs")
expect(bad_lock.deterministic_result_key).to_equal("")

val bad_cfg = "schema_version: 1\nallow_secure_downgrade: true\n"
val bad_val = solve_registered_validated_v1(root, lock_pin, req_v, pol_v, valid_cfg, bad_cfg, [], SdnStrictLimitsV1())
expect(bad_val.status).to_equal("conflicted")
expect(bad_val.conflicts[0].code).to_equal("VALIDATOR_FAILED:config.sdn:policy-invariants")

val trace = protocol_trace(
    "scv-config-solver",
    "policy-guard-1",
    [protocol_frame(0, ProtocolDirection.server_to_client, "policy-guard-1", "cfg-2",
        "CFG-SOLVER/1.0 guarded\r\nDowngrade-Conflicts: 5\r\nBad-Lock-Status: {bad_lock.status}\r\nValidator-Status: {bad_val.status}\r\n\r\n{bad_val.conflicts[0].code}\r\n",
        "scv.cfg.guard/1")]
)
val proto_ev = trace_to_evidence(trace, "scv.cfg.guard/1")
val proto_spec = oracle_spec(
    "scv.cfg.guard/1",
    [
        check_exact("response.start_line", "CFG-SOLVER/1.0 guarded"),
        check_exact("response.headers.downgrade-conflicts", "5"),
        check_exact("response.headers.bad-lock-status", "needs_inputs"),
        check_exact("response.headers.validator-status", "conflicted"),
        check_exact("response.body.lines", "VALIDATOR_FAILED:config.sdn:policy-invariants")
    ]
)
expect(compare_evidence(proto_ev, proto_spec).status).to_equal(EvidenceStatus.passed)
expect(dir_remove_all(root)).to_equal(true)
```

</details>

#### persists conflicts and refuses guarded reuse on any binding or policy revision change

- Save a bound conflict under .scv/conflicts and verify unresolved refusal
   - Artifact capture: after_step
   - Evidence: artifact verified by 1 expected check
   - Expected: scv_conflict_reuse_guarded_v1(root, req, "policy-rev-1") equals ``
- Resolve conflict and verify reuse succeeds ONLY on exact binding and policy match
   - Artifact capture: after_step
   - Evidence: artifact verified by 8 expected checks
   - Expected: resolved_digest.len() equals `64`
   - Expected: scv_conflict_reuse_guarded_v1(root, req, "policy-rev-1") equals `resolved-root-abc`
   - Expected: scv_conflict_reuse_guarded_v1(root, make_conflict_req_v1("base-digest-2", "left-digest-1", "right-digest-1", "policy-rev-1"), "policy-rev-1") equals ``
   - Expected: scv_conflict_reuse_guarded_v1(root, make_conflict_req_v1("base-digest-1", "left-digest-2", "right-digest-1", "policy-rev-1"), "policy-rev-1") equals ``
   - Expected: scv_conflict_reuse_guarded_v1(root, make_conflict_req_v1("base-digest-1", "left-digest-1", "right-digest-2", "policy-rev-1"), "policy-rev-1") equals ``
   - Expected: scv_conflict_reuse_guarded_v1(root, req, "policy-rev-2") equals ``
   - Expected: scv_conflict_reuse_guarded_v1(root, make_conflict_req_v1("base-digest-1", "left-digest-1", "right-digest-1", "policy-rev-2"), "policy-rev-1") equals ``
   - Expected: scv_conflict_reuse_guarded_v1(root, diff_route, "policy-rev-1") equals ``
- Verify scv solve conflicts and resolve CLI plus capture conflict SDN artifact
   - Artifact capture: after_step
   - Evidence: artifact verified by 4 expected checks
   - Expected: cli_save.exit_code equals `0`
   - Expected: cli_res.exit_code equals `0`
   - Expected: compare_evidence(file_ev, file_spec).status equals `EvidenceStatus.passed`
   - Expected: dir_remove_all(root) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 53 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req SCVN-P05
# @req AT-P02
# @req AT-P06
step("Save a bound conflict under .scv/conflicts and verify unresolved refusal")
val root = cfg_solver_temp_root_v1("scv-conflict-reuse-")
val req = make_conflict_req_v1("base-digest-1", "left-digest-1", "right-digest-1", "policy-rev-1")
val key = scv_conflict_binding_key_v1(req)
val conflict = SolverConflictV1(domain: "source.bytes", code: "SOURCE_BYTE_CONFLICT", subject: "file-A", input_key: key)
val saved_path = scv_conflict_store_save_bound_v1(root, req, conflict, "", "policy-rev-1")
expect(saved_path).to_contain(".scv/conflicts/" + key + ".sdn")
expect(scv_conflict_store_load_v1(root, key)).to_contain("status: unresolved")
expect(scv_conflict_reuse_guarded_v1(root, req, "policy-rev-1")).to_equal("")

step("Resolve conflict and verify reuse succeeds ONLY on exact binding and policy match")
val resolved_digest = scv_conflict_resolve_v1(root, key, "resolved-root-abc", "reviewer-alice")
expect(resolved_digest.len()).to_equal(64)
expect(scv_conflict_reuse_guarded_v1(root, req, "policy-rev-1")).to_equal("resolved-root-abc")

expect(scv_conflict_reuse_guarded_v1(root, make_conflict_req_v1("base-digest-2", "left-digest-1", "right-digest-1", "policy-rev-1"), "policy-rev-1")).to_equal("")
expect(scv_conflict_reuse_guarded_v1(root, make_conflict_req_v1("base-digest-1", "left-digest-2", "right-digest-1", "policy-rev-1"), "policy-rev-1")).to_equal("")
expect(scv_conflict_reuse_guarded_v1(root, make_conflict_req_v1("base-digest-1", "left-digest-1", "right-digest-2", "policy-rev-1"), "policy-rev-1")).to_equal("")
expect(scv_conflict_reuse_guarded_v1(root, req, "policy-rev-2")).to_equal("")
expect(scv_conflict_reuse_guarded_v1(root, make_conflict_req_v1("base-digest-1", "left-digest-1", "right-digest-1", "policy-rev-2"), "policy-rev-1")).to_equal("")
var diff_route = req
diff_route.binding.routing_revision = "route-2"
expect(scv_conflict_reuse_guarded_v1(root, diff_route, "policy-rev-1")).to_equal("")

step("Verify scv solve conflicts and resolve CLI plus capture conflict SDN artifact")
val cli_save = scv_solver_command_v1(root, [
    "conflicts", "--save", "--key", "cli-conflict-1", "--domain", "config.sdn",
    "--code", "CONFIG_KEY_CONFLICT", "--subject", "scv.capture.edit_debounce_ms",
    "--policy-revision", "policy-rev-1"
])
expect(cli_save.exit_code).to_equal(0)
expect(scv_solver_command_v1(root, ["conflicts"]).output).to_contain("cli-conflict-1")
val cli_res = scv_solver_command_v1(root, [
    "resolve", "--key", "cli-conflict-1", "--resolution-root", "sha256_res_1", "--resolver", "reviewer-1"
])
expect(cli_res.exit_code).to_equal(0)
expect(cli_res.output).to_contain("conflict_resolved")

val file_ev = file_capture_to_evidence(capture_file(saved_path), "scv.conflict.record")
val file_spec = oracle_spec(
    "scv.conflict.record",
    [
        check_exact("scv.conflict.record.path", saved_path),
        check_exact("scv.conflict.record.exists", "true"),
        check_full_pattern("scv.conflict.record.size_bytes", "digit:*"),
        check_full_pattern("scv.conflict.record.sha256", "hex:64")
    ]
)
expect(compare_evidence(file_ev, file_spec).status).to_equal(EvidenceStatus.passed)
expect(dir_remove_all(root)).to_equal(true)
```

</details>

#### computes SHA-256, BLAKE3-256, and XXH3-128 digests and verifies dual aliases fail-closed

- Compute multi-hash digests for empty and hello inputs
   - Text capture: after_step
   - Evidence: text output verified by 6 expected checks
   - Expected: empty_d.sha256 equals `EMPTY_SHA256_V1`
   - Expected: empty_d.blake3 equals `EMPTY_BLAKE3_V1`
   - Expected: empty_d.xxh3 equals `EMPTY_XXH3_V1`
   - Expected: hello_d.sha256 equals `HELLO_SHA256_V1`
   - Expected: hello_d.blake3 equals `HELLO_BLAKE3_V1`
   - Expected: hello_d.xxh3 equals `HELLO_XXH3_V1`
- Verify dual SHA-256 + BLAKE3 alias admission and fail-closed rejection on mismatch/non-crypto
   - Text capture: after_step
   - Evidence: text output verified by 9 expected checks
   - Expected: scv_digest_alias_verify_v1(HELLO_SHA256_V1, HELLO_BLAKE3_V1, "hello") is true
   - Expected: scv_digest_alias_verify_v1(EMPTY_SHA256_V1, HELLO_BLAKE3_V1, "hello") is false
   - Expected: scv_digest_alias_verify_v1(HELLO_SHA256_V1, EMPTY_BLAKE3_V1, "hello") is false
   - Expected: scv_digest_alias_verify_v1(HELLO_XXH3_V1, HELLO_BLAKE3_V1, "hello") is false
   - Expected: scv_digest_alias_verify_v1("Z".repeat(64), HELLO_BLAKE3_V1, "hello") is false
   - Expected: durable.status equals `ok`
   - Expected: durable.hex equals `HELLO_BLAKE3_V1`
   - Expected: gxhash.status == "unavailable" or gxhash.status == "ok" is true
   - Expected: compare_evidence(proto_ev, proto_spec).status equals `EvidenceStatus.passed`


<details>
<summary>Executable SSpec</summary>

Runnable source: 50 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req SCVN-H01
# @req SCVN-H02
# @req SCVN-H03
# @req SCVN-H04
# @req AT-M01
# @req AT-M05
step("Compute multi-hash digests for empty and hello inputs")
val empty_d = scv_multi_hash_bytes_v1([])
expect(empty_d.sha256).to_equal(EMPTY_SHA256_V1)
expect(empty_d.blake3).to_equal(EMPTY_BLAKE3_V1)
expect(empty_d.xxh3).to_equal(EMPTY_XXH3_V1)

val hello_d = scv_multi_hash_text_v1("hello")
expect(hello_d.sha256).to_equal(HELLO_SHA256_V1)
expect(hello_d.blake3).to_equal(HELLO_BLAKE3_V1)
expect(hello_d.xxh3).to_equal(HELLO_XXH3_V1)

step("Verify dual SHA-256 + BLAKE3 alias admission and fail-closed rejection on mismatch/non-crypto")
expect(scv_digest_alias_verify_v1(HELLO_SHA256_V1, HELLO_BLAKE3_V1, "hello")).to_equal(true)
expect(scv_digest_alias_verify_v1(EMPTY_SHA256_V1, HELLO_BLAKE3_V1, "hello")).to_equal(false)
expect(scv_digest_alias_verify_v1(HELLO_SHA256_V1, EMPTY_BLAKE3_V1, "hello")).to_equal(false)
expect(scv_digest_alias_verify_v1(HELLO_XXH3_V1, HELLO_BLAKE3_V1, "hello")).to_equal(false)
expect(scv_digest_alias_verify_v1("Z".repeat(64), HELLO_BLAKE3_V1, "hello")).to_equal(false)

val durable = scv_hash_for_purpose_v1("durable", "hello".bytes())
expect(durable.status).to_equal("ok")
expect(durable.hex).to_equal(HELLO_BLAKE3_V1)
val gxhash = scv_hash_for_purpose_v1("lookup-gxhash", "hello".bytes())
expect(gxhash.status == "unavailable" or gxhash.status == "ok").to_equal(true)

val trace = protocol_trace(
    "scv-hash-v1",
    "multi-hash-1",
    [protocol_frame(0, ProtocolDirection.server_to_client, "multi-hash-1", "hash-1",
        "SCV-HASH/1.0 ok\r\nSHA256: {hello_d.sha256}\r\nBLAKE3: {hello_d.blake3}\r\nXXH3: {hello_d.xxh3}\r\nAlias-Valid: true\r\n\r\nverified\r\n",
        "scv.hash.v1/1")]
)
val proto_ev = trace_to_evidence(trace, "scv.hash.v1/1")
val proto_spec = oracle_spec(
    "scv.hash.v1/1",
    [
        check_exact("response.start_line", "SCV-HASH/1.0 ok"),
        check_exact("response.headers.sha256", HELLO_SHA256_V1),
        check_exact("response.headers.blake3", HELLO_BLAKE3_V1),
        check_exact("response.headers.xxh3", HELLO_XXH3_V1),
        check_exact("response.headers.alias-valid", "true"),
        check_exact("response.body.lines", "verified")
    ]
)
expect(compare_evidence(proto_ev, proto_spec).status).to_equal(EvidenceStatus.passed)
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

- **Requirements:** `doc/02_requirements/feature/scv_full_phase2_2026-10-27.md`
- **Plan:** `doc/03_plan/app/tools/scv_sdn_solver_gateway_master_plan_2026-10-26.md`
- **Design:** `doc/05_design/scv_solver_host_v1_2026-10-27.md`
- **Research:** `doc/01_research/local/scv_full_phase2_2026-10-27.md`


</details>
