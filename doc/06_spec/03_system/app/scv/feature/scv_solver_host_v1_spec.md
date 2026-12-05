# SCV Solver Host v1 Specification

> The shared SCV solver host (`solver_host_v1`, `solver_registered_host_v1`, and `solver_validator_v1`) enforces fail-closed provider isolation, exact input binding, bounded work/memory accounting, and separation between proposal synthesis and independent validation.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 17 | 17 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# SCV Solver Host v1 Specification

The shared SCV solver host (`solver_host_v1`, `solver_registered_host_v1`, and `solver_validator_v1`) enforces fail-closed provider isolation, exact input binding, bounded work/memory accounting, and separation between proposal synthesis and independent validation.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Requirements | doc/02_requirements/feature/scv_full_phase2_2026-10-27.md |
| Plan | doc/03_plan/app/tools/scv_sdn_solver_gateway_master_plan_2026-10-26.md |
| Design | doc/05_design/scv_solver_host_v1_2026-10-27.md |
| Research | doc/01_research/local/scv_full_phase2_2026-10-27.md |
| Source | `test/03_system/app/scv/feature/scv_solver_host_v1_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

The shared SCV solver host (`solver_host_v1`, `solver_registered_host_v1`, and
`solver_validator_v1`) enforces fail-closed provider isolation, exact input
binding, bounded work/memory accounting, and separation between proposal
synthesis and independent validation.

Direct calls to `solve_source_v1` stay explicitly unqualified
(`status: needs_inputs`, `execution_status: unqualified-builtin-execution`,
`deterministic_result_key: ""`). Registered validated execution through
`solve_registered_validated_v1` issues `status: proposed` and a 64-hex
`deterministic_result_key` only when the accepted provider lockfile and all
real domain validators pass.

## Examples

```simple
val solved = solve_source_v1(request, policy, input)
expect(solved.result.execution_status).to_equal("unqualified-builtin-execution")

val validated = solve_registered_validated_v1(
    root, lock_sha256, reg_request, reg_policy, base_text, cand_text, [], limits
)
expect(validated.status).to_equal("proposed")
expect(validated.complete_proposal).to_equal(true)
```

- Direct `solve_source_v1` preserves raw/invalid bytes and move evidence while refusing candidate self-approval.
- `solve_registered_validated_v1` executes `exact-byte-reconstruction` and `policy-invariants` under a pinned `scv-providers.lock.sdn`.
- `solver_compose_disjoint_v1` composes disjoint plans in accepted order and rejects overlapping byte ranges.

## Recovery and troubleshooting

- If `solve_registered_validated_v1` returns `needs_inputs`, verify `--lock-sha256` matches `config/scv-providers.lock.sdn` and all plugin manifest/artifact digests match.
- If `solve_registered_validated_v1` returns `conflicted`, inspect `conflicts[i].code` (such as `VALIDATOR_FAILED:source.bytes:exact-byte-reconstruction`) and `conflicts[i].subject`.
- If `solve_source_v1` returns `resource_limited`, verify `logical_work_budget` and `memory_budget` cover input metadata and payload sizes.

## Scenarios

### Reviewed source built-in through the shared solver host

#### combines an exact evidenced move with an independent body edit as a draft

- Setup source merge fixture and freeze candidate request under accepted policy
   - Text capture: after_step
- Exercise solve_source_v1 and collect typed host evidence
   - Text capture: after_step
- Verify unqualified draft proposal, exact subject binding, byte preservation, and cold/warm equivalence
   - Text capture: after_step
   - Evidence: text output verified by 6 expected checks
   - Expected: evidence.status equals `needs_inputs`
   - Expected: evidence.execution_status equals `unqualified-builtin-execution`
   - Expected: evidence.complete_proposal is false
   - Expected: solved.candidate.unwrap().path equals `input.left.path`
   - Expected: solved.candidate.unwrap().file_uid equals `input.base.file_uid`
   - Expected: compare_evidence(ev, spec).status equals `EvidenceStatus.passed`


<details>
<summary>Executable SSpec</summary>

Runnable source: 42 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req SCVN-S02
# @req SCVN-P01
# @req AT-S01
step("Setup source merge fixture and freeze candidate request under accepted policy")
val input = setup_scv_fixture()
val request = freeze_scv_candidate(input)
val policy = setup_scv_policy(request.binding)

step("Exercise solve_source_v1 and collect typed host evidence")
val solved = exercise_scv_operation(request, policy, input)
val evidence = collect_scv_evidence(solved)

step("Verify unqualified draft proposal, exact subject binding, byte preservation, and cold/warm equivalence")
expect(evidence.status).to_equal("needs_inputs")
expect(evidence.execution_status).to_equal("unqualified-builtin-execution")
expect(evidence.complete_proposal).to_equal(false)
expect(solved.candidate.unwrap().path).to_equal(input.left.path)
expect(solved.candidate.unwrap().file_uid).to_equal(input.base.file_uid)
check_exact_subject(evidence, request, policy)
check_byte_preservation(solved, input, input.right.bytes)
check_expected_conflicts(evidence, [])
check_cold_warm_equivalence(request, policy, input)

val trace = protocol_trace(
    "scv-solver",
    "host-direct-1",
    [protocol_frame(0, ProtocolDirection.server_to_client, "host-direct-1", "dir-1",
        "SOLVE/1.0 {evidence.status}\r\nExecution-Status: {evidence.execution_status}\r\nValidation-Status: {evidence.validation_status}\r\nComplete-Proposal: {evidence.complete_proposal}\r\n\r\n{solved.candidate.unwrap().path}\r\n",
        "scv.solver.host.direct/1")]
)
val ev = trace_to_evidence(trace, "scv.solver.host.direct/1")
val spec = oracle_spec(
    "scv.solver.host.direct/1",
    [
        check_exact("response.start_line", "SOLVE/1.0 needs_inputs"),
        check_exact("response.headers.execution-status", "unqualified-builtin-execution"),
        check_exact("response.headers.validation-status", "external-validation-required"),
        check_exact("response.headers.complete-proposal", "false"),
        check_exact("response.body.lines", "src/new.spl")
    ]
)
expect(compare_evidence(ev, spec).status).to_equal(EvidenceStatus.passed)
```

</details>

#### preserves both incompatible byte edits as a typed source conflict

- Create incompatible byte edits on left and right branches
   - Text capture: after_step
- Solve and verify SOURCE_BYTE_CONFLICT preserves both inputs
   - Text capture: after_step
   - Evidence: text output verified by 3 expected checks
   - Expected: solved.inputs.left.bytes equals `[108u8]`
   - Expected: solved.inputs.right.bytes equals `input.right.bytes`
   - Expected: solved.result.conflicts[0].input_key equals `solved.result.input_binding_key`


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req SCVN-P05
# @req AT-S02
step("Create incompatible byte edits on left and right branches")
var input = setup_scv_fixture()
input.left.bytes = [108u8]
input.moves[0].expected_side_bytes_digest = sha256_u8_hex(input.left.bytes)
val request = freeze_scv_candidate(input)

step("Solve and verify SOURCE_BYTE_CONFLICT preserves both inputs")
val solved = solve_source_v1(request, setup_scv_policy(request.binding), input)
check_expected_conflicts(solved.result, ["SOURCE_BYTE_CONFLICT"])
expect(solved.inputs.left.bytes).to_equal([108u8])
expect(solved.inputs.right.bytes).to_equal(input.right.bytes)
expect(solved.result.conflicts[0].input_key).to_equal(solved.result.input_binding_key)
```

</details>

#### retains empty and invalid byte sequences without making an AST claim

- Run source.bytes solver on empty and non-UTF8 byte payloads
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: solved.result.status equals `needs_inputs`
- Verify non-UTF8 bytes survive verbatim and language-parse check stays unavailable
   - Text capture: after_step
   - Evidence: text output verified by 2 expected checks
   - Expected: solved.result.required_checks[6].check_id equals `source.bytes:language-parse`
   - Expected: solved.result.required_checks[6].required_producer_id equals `unavailable:source.bytes:language-parse`


<details>
<summary>Executable SSpec</summary>

Runnable source: 17 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req SCVN-O01
# @req AT-S06
step("Run source.bytes solver on empty and non-UTF8 byte payloads")
var input = setup_scv_fixture()
input.right.bytes = []
var request = freeze_scv_candidate(input)
var solved = solve_source_v1(request, setup_scv_policy(request.binding), input)
check_byte_preservation(solved, input, [])
expect(solved.result.status).to_equal("needs_inputs")

step("Verify non-UTF8 bytes survive verbatim and language-parse check stays unavailable")
input.right.bytes = [0u8, 255u8, 254u8]
request = freeze_scv_candidate(input)
solved = solve_source_v1(request, setup_scv_policy(request.binding), input)
check_byte_preservation(solved, input, [0u8, 255u8, 254u8])
expect(solved.result.required_checks[6].check_id).to_equal("source.bytes:language-parse")
expect(solved.result.required_checks[6].required_producer_id).to_equal("unavailable:source.bytes:language-parse")
```

</details>

#### binds actual bytes before giving an outcome a reusable cache key

- Mutate input bytes after freezing the candidate request
   - Text capture: after_step
- Verify the host fails the mismatched byte binding with no deterministic key
   - Text capture: after_step
   - Evidence: text output verified by 3 expected checks
   - Expected: solved.result.status equals `failed`
   - Expected: solved.result.deterministic_result_key equals ``
   - Expected: solved.inputs.right.bytes equals `[0u8]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req SCVN-P03
# @req AT-P05
step("Mutate input bytes after freezing the candidate request")
var input = setup_scv_fixture()
val request = freeze_scv_candidate(input)
val policy = setup_scv_policy(request.binding)
input.right.bytes = [0u8]

step("Verify the host fails the mismatched byte binding with no deterministic key")
val solved = solve_source_v1(request, policy, input)
expect(solved.result.status).to_equal("failed")
expect(solved.result.deterministic_result_key).to_equal("")
expect(solved.candidate).to_be_nil()
expect(solved.inputs.right.bytes).to_equal([0u8])
```

</details>

#### cannot approve a candidate policy or provider edit through the request

- Submit a request claiming a candidate self-approved policy revision
   - Text capture: after_step
- Verify the host rejects the unauthorized policy edit
   - Text capture: after_step
   - Evidence: text output verified by 2 expected checks
   - Expected: solved.result.status equals `failed`
   - Expected: solved.result.required_checks.len() equals `10`


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req SCVN-C03
# @req AT-C04
step("Submit a request claiming a candidate self-approved policy revision")
val input = setup_scv_fixture()
var request = freeze_scv_candidate(input)
val accepted = setup_scv_policy(request.binding)
request.binding.policy_revision = "candidate-self-approved-policy"

step("Verify the host rejects the unauthorized policy edit")
val solved = solve_source_v1(request, accepted, input)
expect(solved.result.status).to_equal("failed")
expect(solved.candidate).to_be_nil()
expect(solved.result.required_checks.len()).to_equal(10)
```

</details>

#### retains the old accepted provider pins when a request substitutes an artifact

- Freeze a source proposal under the accepted policy and substitute parser_lock_digest
   - Text capture: after_step
- Verify the host refuses candidate generation and requests trusted inputs
   - Text capture: after_step
   - Evidence: text output verified by 4 expected checks
   - Expected: solved.result.status equals `needs_inputs`
   - Expected: solved.result.execution_status equals `unqualified-builtin-execution`
   - Expected: solved.result.deterministic_result_key equals ``
   - Expected: solved.result.complete_proposal is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 16 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req SCVN-C04
# @req AT-C04
step("Freeze a source proposal under the accepted policy and substitute parser_lock_digest")
val input = setup_scv_fixture()
val request = freeze_scv_candidate(input)
val accepted = setup_scv_policy(request.binding)
var substituted = request
substituted.binding.parser_lock_digest = "replaced-artifact-pin"

step("Verify the host refuses candidate generation and requests trusted inputs")
val solved = solve_source_v1(substituted, accepted, input)
expect(solved.result.status).to_equal("needs_inputs")
expect(solved.result.execution_status).to_equal("unqualified-builtin-execution")
expect(solved.result.deterministic_result_key).to_equal("")
expect(solved.result.complete_proposal).to_equal(false)
expect(solved.candidate).to_be_nil()
```

</details>

#### keeps host validators separate from solver output and incomplete until validation runs

- Build a source proposal with an unattested validator declaration in policy
   - Text capture: after_step
- Verify solver output stays incomplete and requires external validation
   - Text capture: after_step
   - Evidence: text output verified by 4 expected checks
   - Expected: solved.result.status equals `needs_inputs`
   - Expected: solved.result.validation_status equals `external-validation-required`
   - Expected: solved.result.complete_proposal is false
   - Expected: solved.result.deterministic_result_key equals ``


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req SCVN-P04
# @req AT-P06
step("Build a source proposal with an unattested validator declaration in policy")
val input = setup_scv_fixture()
val request = freeze_scv_candidate(input)
var policy = setup_scv_policy(request.binding)
policy.validators = [ValidatorProvider(provider_id: "scv.validator.source.bytes.language-parse", lock_digest: "unattested-validator-pin")]

step("Verify solver output stays incomplete and requires external validation")
val solved = solve_source_v1(request, policy, input)
expect(solved.result.status).to_equal("needs_inputs")
expect(solved.result.validation_status).to_equal("external-validation-required")
expect(solved.result.complete_proposal).to_equal(false)
expect(solved.result.deterministic_result_key).to_equal("")
```

</details>

#### does not treat matching arbitrary malformed or nonsecure pins as an executing artifact

- Test arbitrary, malformed, and md5 lock strings in direct host execution
   - Text capture: after_step
   - Evidence: text output verified by 4 expected checks
   - Expected: solved.result.status equals `needs_inputs`
   - Expected: solved.result.execution_status equals `unqualified-builtin-execution`
   - Expected: solved.result.deterministic_result_key equals ``
   - Expected: solved.result.complete_proposal is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req SCVN-H01
# @req AT-P06
step("Test arbitrary, malformed, and md5 lock strings in direct host execution")
val input = setup_scv_fixture()
for pin in ["arbitrary-label", "sha256:malformed", "md5:00000000000000000000000000000000"]:
    var request = freeze_scv_candidate(input)
    request.binding.parser_lock_digest = pin
    request.binding.solver_lock_digest = pin
    val policy = setup_scv_policy(request.binding)
    val solved = solve_source_v1(request, policy, input)
    expect(solved.result.status).to_equal("needs_inputs")
    expect(solved.result.execution_status).to_equal("unqualified-builtin-execution")
    expect(solved.result.deterministic_result_key).to_equal("")
    expect(solved.result.complete_proposal).to_equal(false)
    check_byte_preservation(solved, input, input.right.bytes)
```

</details>

#### refuses unsupported third-party providers without implying isolation

- Request an unsupported third-party native solver provider
   - Text capture: after_step
- Verify unsupported status and intact base bytes
   - Text capture: after_step
   - Evidence: text output verified by 2 expected checks
   - Expected: solved.result.status equals `unsupported`
   - Expected: solved.inputs.base.bytes equals `input.base.bytes`


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req SCVN-P01
# @req AT-P01
step("Request an unsupported third-party native solver provider")
val input = setup_scv_fixture()
val request = freeze_scv_candidate(input)
var policy = setup_scv_policy(request.binding)
policy.solver.provider_id = "thirdparty.native.solver"

step("Verify unsupported status and intact base bytes")
val solved = solve_source_v1(request, policy, input)
expect(solved.result.status).to_equal("unsupported")
expect(solved.candidate).to_be_nil()
expect(solved.inputs.base.bytes).to_equal(input.base.bytes)
```

</details>

#### rejects moves with stale byte, path, identity or revision preconditions

- Invalidate each move precondition field in turn and verify SOURCE_MOVE_EVIDENCE_REQUIRED
   - Text capture: after_step


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req SCVN-S02
# @req AT-S01
step("Invalidate each move precondition field in turn and verify SOURCE_MOVE_EVIDENCE_REQUIRED")
for field in ["byte", "path", "identity", "revision"]:
    var input = setup_scv_fixture()
    if field == "byte": input.moves[0].expected_base_bytes_digest = "stale"
    elif field == "path": input.moves[0].from_path = "other.spl"
    elif field == "identity": input.moves[0].file_uid = "other-id"
    else: input.moves[0].base_revision = "stale-revision"
    val request = freeze_scv_candidate(input)
    val solved = solve_source_v1(request, setup_scv_policy(request.binding), input)
    check_expected_conflicts(solved.result, ["SOURCE_MOVE_EVIDENCE_REQUIRED"])
```

</details>

#### gives copies distinct identity and never aligns them as an evidenced move

- Create a distinct copy proposal and verify SOURCE_IDENTITY_MISMATCH on merge
   - Text capture: after_step
   - Evidence: text output verified by 3 expected checks
   - Expected: copied.file_uid equals `copy-B`
   - Expected: copied.bytes equals `input.base.bytes`
   - Expected: source_copy_proposal_v1(input.base, input.base.file_uid, "copy.spl").is_err() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req SCVN-S02
# @req AT-S02
step("Create a distinct copy proposal and verify SOURCE_IDENTITY_MISMATCH on merge")
var input = setup_scv_fixture()
val copied = source_copy_proposal_v1(input.base, "copy-B", "src/copy.spl").unwrap()
expect(copied.file_uid).to_equal("copy-B")
expect(copied.bytes).to_equal(input.base.bytes)
expect(source_copy_proposal_v1(input.base, input.base.file_uid, "copy.spl").is_err()).to_equal(true)
input.left = copied
val request = freeze_scv_candidate(input)
val solved = solve_source_v1(request, setup_scv_policy(request.binding), input)
check_expected_conflicts(solved.result, ["SOURCE_IDENTITY_MISMATCH"])
```

</details>

#### preserves inputs on cancellation and logical or payload resource refusal

- Drive cancelled, zero work budget, and zero memory budget refusals
   - Text capture: after_step
- Verify explicit non-success statuses and retained input bytes
   - Text capture: after_step
   - Evidence: text output verified by 5 expected checks
   - Expected: cancelled.result.status equals `cancelled`
   - Expected: limited.result.status equals `resource_limited`
   - Expected: memory.result.status equals `resource_limited`
   - Expected: cancelled.inputs.right.bytes equals `input.right.bytes`
   - Expected: limited.result.deterministic_result_key equals ``


<details>
<summary>Executable SSpec</summary>

Runnable source: 21 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req SCVN-P02
# @req AT-P03
step("Drive cancelled, zero work budget, and zero memory budget refusals")
val input = setup_scv_fixture()
var request = freeze_scv_candidate(input)
val policy = setup_scv_policy(request.binding)
request.cancelled = true
val cancelled = solve_source_v1(request, policy, input)
request.cancelled = false
request.logical_work_budget = 0
val limited = solve_source_v1(request, policy, input)
request.logical_work_budget = 1000000
request.memory_budget = 0
val memory = solve_source_v1(request, policy, input)

step("Verify explicit non-success statuses and retained input bytes")
expect(cancelled.result.status).to_equal("cancelled")
expect(limited.result.status).to_equal("resource_limited")
expect(memory.result.status).to_equal("resource_limited")
expect(cancelled.inputs.right.bytes).to_equal(input.right.bytes)
expect(limited.result.deterministic_result_key).to_equal("")
```

</details>

#### changes cache keys for accepted routing schema policy and producer pins

- Perturb each binding dimension and verify solver_result_key_v1 changes
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: solver_result_key_v1(changed, pinned) == key is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 18 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req SCVN-P03
# @req AT-C05
step("Perturb each binding dimension and verify solver_result_key_v1 changes")
val request = freeze_scv_candidate(setup_scv_fixture())
val policy = setup_scv_policy(request.binding)
val key = solver_result_key_v1(request, policy)
for field in ["routing", "schema", "policy", "provider", "identity", "profile", "config", "scope"]:
    var changed = request
    var pinned = policy
    if field == "routing": changed.binding.routing_revision = "route-B"
    elif field == "schema": changed.binding.schema_revision = "schema-B"
    elif field == "policy": changed.binding.policy_revision = "policy-B"
    elif field == "provider": pinned.solver.lock_digest = "artifact-B"
    elif field == "identity": changed.binding.identity_map_revision = "identity-B"
    elif field == "profile": changed.binding.profile_digest = "profile-B"
    elif field == "config": changed.binding.configuration_digest = "config-B"
    else: changed.binding.authorization_scope = "scope-B"
    expect(solver_result_key_v1(changed, pinned) == key).to_equal(false)
```

</details>

#### refuses oversized metadata before hashing even when raw contents are empty

- Submit oversized path and routing_revision strings with empty byte payloads
   - Text capture: after_step
- Verify pre-hash resource_limited refusal
   - Text capture: after_step
   - Evidence: text output verified by 4 expected checks
   - Expected: solved.result.status equals `resource_limited`
   - Expected: solved.result.deterministic_result_key equals ``
   - Expected: solved.inputs.base.path.len() equals `20000`
   - Expected: solve_source_v1(malicious, policy, setup_scv_fixture()).result.status equals `resource_limited`


<details>
<summary>Executable SSpec</summary>

Runnable source: 20 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req SCVN-P02
# @req AT-P03
step("Submit oversized path and routing_revision strings with empty byte payloads")
var input = setup_scv_fixture()
val request = freeze_scv_candidate(input)
val policy = setup_scv_policy(request.binding)
input.base.bytes = []
input.left.bytes = []
input.right.bytes = []
input.base.path = "p".repeat(20000)

step("Verify pre-hash resource_limited refusal")
val solved = solve_source_v1(request, policy, input)
expect(solved.result.status).to_equal("resource_limited")
expect(solved.result.deterministic_result_key).to_equal("")
expect(solved.candidate).to_be_nil()
expect(solved.inputs.base.path.len()).to_equal(20000)
var malicious = request
malicious.binding.routing_revision = "r".repeat(20000)
expect(solve_source_v1(malicious, policy, setup_scv_fixture()).result.status).to_equal("resource_limited")
```

</details>

#### charges aggregate metadata without arithmetic overflow

- Charge budget near i64 max and verify overflow fails closed
   - Text capture: after_step
   - Evidence: text output verified by 3 expected checks
   - Expected: refused.limited is true
   - Expected: refused.spent equals `budget.spent`
   - Expected: solver_budget_charge_v1(SolverBudgetV1(limit: 100, spent: 0, limited: false), 9223372036854775807).limited is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req SCVN-P02
# @req AT-P03
step("Charge budget near i64 max and verify overflow fails closed")
val budget = SolverBudgetV1(limit: 9223372036854775807, spent: 9223372036854775800, limited: false)
val refused = solver_budget_charge_v1(budget, 100)
expect(refused.limited).to_equal(true)
expect(refused.spent).to_equal(budget.spent)
expect(solver_budget_charge_v1(SolverBudgetV1(limit: 100, spent: 0, limited: false), 9223372036854775807).limited).to_equal(true)
```

</details>

#### composes disjoint plans in accepted order and rejects overlapping effects

- Compose two disjoint plans and reject a third plan whose read range overlaps
   - Text capture: after_step
   - Evidence: text output verified by 2 expected checks
   - Expected: solver_compose_disjoint_v1([one, two]).unwrap() equals `["first", "second"]`
   - Expected: solver_compose_disjoint_v1([one, bad]).is_err() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req SCVN-P03
# @req AT-P04
step("Compose two disjoint plans and reject a third plan whose read range overlaps")
val first = SolverAccessV1(domain: "source.bytes", object_id: "file-A", start_byte: 0, end_byte: 2, whole_object: false)
val disjoint = SolverAccessV1(domain: "source.bytes", object_id: "file-A", start_byte: 3, end_byte: 4, whole_object: false)
val overlap = SolverAccessV1(domain: "source.bytes", object_id: "file-A", start_byte: 1, end_byte: 3, whole_object: false)
val one = SolverPlanAccessV1(plan_id: "first", reads: [], writes: [first])
val two = SolverPlanAccessV1(plan_id: "second", reads: [], writes: [disjoint])
val bad = SolverPlanAccessV1(plan_id: "overlap", reads: [overlap], writes: [])
expect(solver_compose_disjoint_v1([one, two]).unwrap()).to_equal(["first", "second"])
expect(solver_compose_disjoint_v1([one, bad]).is_err()).to_equal(true)
```

</details>

#### executes registered source proposal and attested domain validators through solve_registered_validated_v1

- Provision a pinned source.bytes provider lockfile and manifests on disk
   - Artifact capture: after_step
   - Evidence: artifact verified by 1 expected check
   - Expected: lock_ev.parse_ok is true
- Run solve_registered_source_v1 and verify candidate synthesis stays unqualified
   - Artifact capture: after_step
   - Evidence: artifact verified by 3 expected checks
   - Expected: reg_solved.result.status equals `needs_inputs`
   - Expected: reg_solved.result.complete_proposal is false
   - Expected: reg_solved.candidate.is_some() is true
- Execute solve_registered_validated_v1 on the valid candidate and capture closed protocol evidence
   - Artifact capture: after_step
   - Evidence: artifact verified by 6 expected checks
   - Expected: validated.status equals `proposed`
   - Expected: validated.complete_proposal is true
   - Expected: validated.validation_status equals `validated`
   - Expected: validated.execution_status equals `registered-validated-v1`
   - Expected: validated.deterministic_result_key.len() equals `64`
   - Expected: validated.required_checks.len() equals `3`
- Verify wrong lock SHA-256 and empty candidate fail closed without deterministic_result_key
   - Artifact capture: after_step
   - Evidence: artifact verified by 9 expected checks
   - Expected: bad_lock.status equals `needs_inputs`
   - Expected: bad_lock.complete_proposal is false
   - Expected: bad_lock.deterministic_result_key equals ``
   - Expected: conflict_cand.status equals `conflicted`
   - Expected: conflict_cand.complete_proposal is false
   - Expected: conflict_cand.deterministic_result_key equals ``
   - Expected: conflict_cand.conflicts[0].code equals `VALIDATOR_FAILED:source.bytes:exact-byte-reconstruction`
   - Expected: compare_evidence(ev, spec).status equals `EvidenceStatus.passed`
   - Expected: dir_remove_all(root) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 71 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req SCVN-P04
# @req AT-P06
step("Provision a pinned source.bytes provider lockfile and manifests on disk")
val (root, lock_sha, p_sha, m_sha, s_sha) = setup_registered_source_lock_v1("policy-reg-1")
val lock_path = root + "/config/scv-providers.lock.sdn"
val lock_cap = capture_file(lock_path)
val lock_ev = file_capture_to_evidence(lock_cap, "scv.solver.lock")
expect(lock_ev.parse_ok).to_equal(true)

step("Run solve_registered_source_v1 and verify candidate synthesis stays unqualified")
val input = setup_scv_fixture()
var req = freeze_scv_candidate(input)
req.binding.policy_revision = "policy-reg-1"
req.binding.parser_lock_digest = p_sha
req.binding.solver_lock_digest = s_sha
req.binding.configuration_digest = lock_sha
var pol = setup_scv_policy(req.binding)
pol.model.lock_digest = m_sha
val limits = sdn_strict_limits_v1()

val reg_solved = solve_registered_source_v1(root, lock_sha, req, pol, input, limits)
expect(reg_solved.result.status).to_equal("needs_inputs")
expect(reg_solved.result.complete_proposal).to_equal(false)
expect(reg_solved.candidate.is_some()).to_equal(true)

step("Execute solve_registered_validated_v1 on the valid candidate and capture closed protocol evidence")
val cand_bytes = reg_solved.candidate.unwrap().bytes
var cand_text = ""
for b in cand_bytes:
    cand_text = cand_text + char_from_code(b as i64)
val validated = solve_registered_validated_v1(root, lock_sha, req, pol, "fn\n", cand_text, [], limits)
expect(validated.status).to_equal("proposed")
expect(validated.complete_proposal).to_equal(true)
expect(validated.validation_status).to_equal("validated")
expect(validated.execution_status).to_equal("registered-validated-v1")
expect(validated.deterministic_result_key.len()).to_equal(64)
expect(validated.required_checks.len()).to_equal(3)

step("Verify wrong lock SHA-256 and empty candidate fail closed without deterministic_result_key")
val bad_lock = solve_registered_validated_v1(root, "0".repeat(64), req, pol, "fn\n", cand_text, [], limits)
expect(bad_lock.status).to_equal("needs_inputs")
expect(bad_lock.complete_proposal).to_equal(false)
expect(bad_lock.deterministic_result_key).to_equal("")

val conflict_cand = solve_registered_validated_v1(root, lock_sha, req, pol, "fn\n", "<<<<<<< left\n", [], limits)
expect(conflict_cand.status).to_equal("conflicted")
expect(conflict_cand.complete_proposal).to_equal(false)
expect(conflict_cand.deterministic_result_key).to_equal("")
expect(conflict_cand.conflicts[0].code).to_equal("VALIDATOR_FAILED:source.bytes:exact-byte-reconstruction")

val trace = protocol_trace(
    "scv-solver",
    "validated-1",
    [protocol_frame(0, ProtocolDirection.server_to_client, "validated-1", "val-1",
        "VALIDATE/1.0 {validated.status}\r\nValidation-Status: {validated.validation_status}\r\nExecution-Status: {validated.execution_status}\r\nComplete-Proposal: {validated.complete_proposal}\r\nDet-Key: {validated.deterministic_result_key}\r\n\r\n{validated.required_checks.len()}\r\n",
        "scv.solver.validated/1")]
)
val ev = trace_to_evidence(trace, "scv.solver.validated/1")
val spec = oracle_spec(
    "scv.solver.validated/1",
    [
        check_exact("response.start_line", "VALIDATE/1.0 proposed"),
        check_exact("response.headers.validation-status", "validated"),
        check_exact("response.headers.execution-status", "registered-validated-v1"),
        check_exact("response.headers.complete-proposal", "true"),
        check_full_pattern("response.headers.det-key", "hex:64"),
        check_exact("response.body.lines", "3")
    ]
)
expect(compare_evidence(ev, spec).status).to_equal(EvidenceStatus.passed)
expect(dir_remove_all(root)).to_equal(true)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 17 |
| Active scenarios | 17 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


## Related Documentation

- **Requirements:** `doc/02_requirements/feature/scv_full_phase2_2026-10-27.md`
- **Plan:** `doc/03_plan/app/tools/scv_sdn_solver_gateway_master_plan_2026-10-26.md`
- **Design:** `doc/05_design/scv_solver_host_v1_2026-10-27.md`
- **Research:** `doc/01_research/local/scv_full_phase2_2026-10-27.md`


</details>
