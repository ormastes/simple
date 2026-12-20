# SCV Simple Entity Solver v1 Specification

> `solve_simple_source_v1`, `solve_registered_simple_source_v1`, and `solve_registered_validated_v1` reconstruct disjoint function/entity edits in Simple source files while preserving exact bytes, refusing same-entity or overlapping-range conflicts, enforcing operation-count and work budgets, and requiring external domain validation before proposal completion.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 18 | 18 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# SCV Simple Entity Solver v1 Specification

`solve_simple_source_v1`, `solve_registered_simple_source_v1`, and `solve_registered_validated_v1` reconstruct disjoint function/entity edits in Simple source files while preserving exact bytes, refusing same-entity or overlapping-range conflicts, enforcing operation-count and work budgets, and requiring external domain validation before proposal completion.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Requirements | doc/02_requirements/feature/scv_full_phase2_2026-10-27.md |
| Plan | doc/03_plan/app/tools/scv_sdn_solver_gateway_master_plan_2026-10-26.md |
| Design | doc/05_design/scv_simple_entity_solver_v1.md |
| Research | doc/01_research/local/scv_full_phase2_2026-10-27.md |
| Source | `test/03_system/app/scv/feature/scv_solver_simple_v1_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

`solve_simple_source_v1`, `solve_registered_simple_source_v1`, and
`solve_registered_validated_v1` reconstruct disjoint function/entity edits in
Simple source files while preserving exact bytes, refusing same-entity or
overlapping-range conflicts, enforcing operation-count and work budgets, and
requiring external domain validation before proposal completion.

## Examples

```simple
val input = setup_simple_source_fixture()
val solved = exercise_simple_source_fixture(input)
expect(solved.candidate.unwrap().bytes).to_equal(
    text_to_bytes("fn alpha() -> i64:\n    10\n\nfn beta() -> i64:\n    20\n")
)
```

- Disjoint entity edits + verified file moves combine cleanly regardless of producer traversal order.
- Same-entity concurrent edits, duplicate operation IDs, stale revisions, and overlapping byte ranges emit typed conflicts (`SIMPLE_ENTITY_CONFLICT`, `SIMPLE_DUPLICATE_OPERATION`, `SIMPLE_EDIT_PRECONDITION`, `SIMPLE_RANGE_CONFLICT`).
- Mismatched file extensions (`.sdn`) fail closed with `SIMPLE_PROFILE_MISMATCH`.

## Recovery and troubleshooting

- If `SIMPLE_SIDE_RECONSTRUCTION` fires, ensure every byte difference between base and side is covered by admitted entity edits.
- If `SIMPLE_RANGE_CONFLICT` fires on adjacent point insertions, resolve the boundary order manually before re-solving.
- If `VALIDATOR_FAILED:source.simple:language-parse` fires during registered validation, repair unbalanced delimiters or duplicate top-level declarations in the candidate file.

## Scenarios

### Simple admitted entity edits produce drafts through the source host

#### combines disjoint function body edits with exact byte reconstruction

- Freeze exact base and side revisions for two disjoint entity edits
   - Artifact capture: after_step
- Replay admitted independent entity edits through solve_simple_source_v1
   - Artifact capture: after_step
   - Evidence: artifact verified by 8 expected checks
   - Expected: solved.candidate.unwrap().bytes equals `expected_bytes`
   - Expected: solved.result.status equals `needs_inputs`
   - Expected: solved.result.execution_status equals `unqualified-builtin-execution`
   - Expected: solved.result.complete_proposal is false
   - Expected: solved.result.deterministic_result_key equals ``
   - Expected: solved.result.required_checks.len() equals `10`
   - Expected: solved.result.required_checks[6].required_producer_id equals `unavailable:source.simple:language-parse`
   - Expected: solved.inputs.raw.base.bytes equals `input.raw.base.bytes`
- Persist reconstructed candidate bytes to disk and verify via closed file-capture oracle
   - Artifact capture: after_step
   - Evidence: artifact verified by 3 expected checks
   - Expected: file_write_bytes(out_path, solved.candidate.unwrap().bytes) is true
   - Expected: compare_evidence(ev, spec).status equals `EvidenceStatus.passed`
   - Expected: dir_remove_all(root) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 36 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req SCVN-S02
# @req AT-S01
step("Freeze exact base and side revisions for two disjoint entity edits")
val input = setup_simple_source_fixture()

step("Replay admitted independent entity edits through solve_simple_source_v1")
val solved = exercise_simple_source_fixture(input)
val expected_text = "fn alpha() -> i64:\n    10\n\nfn beta() -> i64:\n    20\n"
val expected_bytes = text_to_bytes(expected_text)
expect(solved.candidate.unwrap().bytes).to_equal(expected_bytes)
expect(solved.result.status).to_equal("needs_inputs")
expect(solved.result.execution_status).to_equal("unqualified-builtin-execution")
expect(solved.result.complete_proposal).to_equal(false)
expect(solved.result.deterministic_result_key).to_equal("")
expect(solved.result.required_checks.len()).to_equal(10)
expect(solved.result.required_checks[6].required_producer_id).to_equal("unavailable:source.simple:language-parse")
expect(solved.inputs.raw.base.bytes).to_equal(input.raw.base.bytes)

step("Persist reconstructed candidate bytes to disk and verify via closed file-capture oracle")
val base_tmp = path_final_existing(get_temp_dir().replace("\\", "/")).unwrap().path
val root = secure_temp_dir_raw(base_tmp, "scv-simple-cand-")
val out_path = root + "/reconstructed.spl"
expect(file_write_bytes(out_path, solved.candidate.unwrap().bytes)).to_equal(true)
val cap = capture_file(out_path)
val ev = file_capture_to_evidence(cap, "scv.simple.cand")
val spec = oracle_spec(
    "scv.simple.cand",
    [
        check_exact("scv.simple.cand.path", out_path),
        check_exact("scv.simple.cand.exists", "true"),
        check_exact("scv.simple.cand.size_bytes", "{expected_bytes.len()}"),
        check_exact("scv.simple.cand.sha256", sha256_u8_hex(expected_bytes))
    ]
)
expect(compare_evidence(ev, spec).status).to_equal(EvidenceStatus.passed)
expect(dir_remove_all(root)).to_equal(true)
```

</details>

#### combines a verified file move and both independent body edits

- Attach verified SourceMoveEvidenceV1 alongside disjoint entity edits
   - Text capture: after_step
   - Evidence: text output verified by 2 expected checks
   - Expected: solved.candidate.unwrap().path equals `src/moved.spl`
   - Expected: solved.candidate.unwrap().file_uid equals `input.raw.base.file_uid`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req SCVN-S02
# @req AT-S01
step("Attach verified SourceMoveEvidenceV1 alongside disjoint entity edits")
var input = setup_simple_source_fixture()
input.raw.left.path = "src/moved.spl"
input.raw.moves = [SourceMoveEvidenceV1(operation_id: "move-file", producer_id: "accepted-editor", file_uid: input.raw.base.file_uid, base_revision: input.raw.base.revision, side_revision: input.raw.left.revision, from_path: input.raw.base.path, to_path: input.raw.left.path, expected_base_bytes_digest: sha256_u8_hex(input.raw.base.bytes), expected_side_bytes_digest: sha256_u8_hex(input.raw.left.bytes))]
val solved = exercise_simple_source_fixture(input)
expect(solved.candidate.unwrap().path).to_equal("src/moved.spl")
expect(solved.candidate.unwrap().file_uid).to_equal(input.raw.base.file_uid)
```

</details>

#### keeps the exact unchanged-side rule when no structural edits were supplied

- Leave left identical to base with empty edit operations
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: solved.candidate.unwrap().bytes equals `input.raw.right.bytes`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req SCVN-S02
# @req AT-S01
step("Leave left identical to base with empty edit operations")
var input = setup_simple_source_fixture()
input.edits = []
input.raw.left.bytes = input.raw.base.bytes
val solved = exercise_simple_source_fixture(input)
expect(solved.candidate.unwrap().bytes).to_equal(input.raw.right.bytes)
```

</details>

#### permits empty files under the exact byte profile without a parse claim

- Solve an empty right-hand file against unchanged left base
   - Text capture: after_step
   - Evidence: text output verified by 2 expected checks
   - Expected: solved.candidate.unwrap().bytes equals `[]`
   - Expected: solved.result.status equals `needs_inputs`


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req SCVN-O01
# @req AT-S06
step("Solve an empty right-hand file against unchanged left base")
var input = setup_simple_source_fixture()
input.edits = []
input.raw.left.bytes = input.raw.base.bytes
input.raw.right.bytes = []
val solved = exercise_simple_source_fixture(input)
expect(solved.candidate.unwrap().bytes).to_equal([])
expect(solved.result.status).to_equal("needs_inputs")
```

</details>

#### rejects concurrent changes to the same entity even at disjoint ranges

- Assign the same entity_uid to two disjoint edits and verify SIMPLE_ENTITY_CONFLICT
   - Text capture: after_step


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req SCVN-S02
# @req AT-S02
step("Assign the same entity_uid to two disjoint edits and verify SIMPLE_ENTITY_CONFLICT")
var input = setup_simple_source_fixture()
input.edits[1].entity_uid = input.edits[0].entity_uid
check_simple_source_conflict(input, "SIMPLE_ENTITY_CONFLICT")
```

</details>

#### requires full side replay including all unrecorded bytes

- Append unrecorded bytes to left side and verify SIMPLE_SIDE_RECONSTRUCTION
   - Text capture: after_step


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req SCVN-S02
# @req AT-E04
step("Append unrecorded bytes to left side and verify SIMPLE_SIDE_RECONSTRUCTION")
var input = setup_simple_source_fixture()
input.raw.left.bytes = input.raw.left.bytes + text_to_bytes("# unrecorded edit\n")
check_simple_source_conflict(input, "SIMPLE_SIDE_RECONSTRUCTION")
```

</details>

#### rejects duplicate operation IDs across source moves and edits

- Duplicate operation IDs between edits and between move+edit and verify SIMPLE_DUPLICATE_OPERATION
   - Text capture: after_step


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req SCVN-S02
# @req AT-I04
step("Duplicate operation IDs between edits and between move+edit and verify SIMPLE_DUPLICATE_OPERATION")
var input = setup_simple_source_fixture()
input.edits[1].operation_id = input.edits[0].operation_id
check_simple_source_conflict(input, "SIMPLE_DUPLICATE_OPERATION")
input = setup_simple_source_fixture()
input.raw.left.path = "src/moved.spl"
input.raw.moves = [SourceMoveEvidenceV1(operation_id: input.edits[0].operation_id, producer_id: "accepted-editor", file_uid: input.raw.base.file_uid, base_revision: input.raw.base.revision, side_revision: input.raw.left.revision, from_path: input.raw.base.path, to_path: input.raw.left.path, expected_base_bytes_digest: sha256_u8_hex(input.raw.base.bytes), expected_side_bytes_digest: sha256_u8_hex(input.raw.left.bytes))]
check_simple_source_conflict(input, "SIMPLE_DUPLICATE_OPERATION")
```

</details>

#### rejects stale revision identity-map and content preconditions

- Test stale base_revision, identity_map_revision, and expected_base_digest
   - Text capture: after_step


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req SCVN-S02
# @req AT-S01
step("Test stale base_revision, identity_map_revision, and expected_base_digest")
var stale = setup_simple_source_fixture()
stale.edits[0].base_revision = "stale-base"
check_simple_source_conflict(stale, "SIMPLE_EDIT_PRECONDITION")
var identity = setup_simple_source_fixture()
identity.edits[0].identity_map_revision = "stale-map"
check_simple_source_conflict(identity, "SIMPLE_EDIT_PRECONDITION")
var content = setup_simple_source_fixture()
content.edits[0].expected_base_digest = "stale-content"
check_simple_source_conflict(content, "SIMPLE_EDIT_PRECONDITION")
```

</details>

#### rejects invalid and overlapping ranges before slicing

- Reject negative start_byte and overlapping span edits
   - Text capture: after_step


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req SCVN-S02
# @req AT-P04
step("Reject negative start_byte and overlapping span edits")
var input = setup_simple_source_fixture()
input.edits[0].start_byte = -1
check_simple_source_conflict(input, "SIMPLE_EDIT_PRECONDITION")
input = setup_simple_source_fixture()
input.edits[1].start_byte = input.edits[0].start_byte
input.edits[1].end_byte = input.edits[0].end_byte
input.edits[1].expected_base_digest = input.edits[0].expected_base_digest
input.raw.right.bytes = input.raw.base.bytes[0:input.edits[1].start_byte] + input.edits[1].replacement + input.raw.base.bytes[input.edits[1].end_byte:]
check_simple_source_conflict(input, "SIMPLE_RANGE_CONFLICT")
```

</details>

#### refuses two point insertions at the same base boundary

- Submit two zero-width insertions at the same base byte offset
   - Text capture: after_step


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req SCVN-S02
# @req AT-P04
step("Submit two zero-width insertions at the same base byte offset")
var input = setup_simple_source_fixture()
input.edits[0].end_byte = input.edits[0].start_byte
input.edits[0].expected_base_digest = sha256_u8_hex([])
input.raw.left.bytes = input.raw.base.bytes[0:input.edits[0].start_byte] + input.edits[0].replacement + input.raw.base.bytes[input.edits[0].start_byte:]
input.edits[1].start_byte = input.edits[0].start_byte
input.edits[1].end_byte = input.edits[0].start_byte
input.edits[1].expected_base_digest = sha256_u8_hex([])
input.raw.right.bytes = input.raw.base.bytes[0:input.edits[1].start_byte] + input.edits[1].replacement + input.raw.base.bytes[input.edits[1].start_byte:]
check_simple_source_conflict(input, "SIMPLE_RANGE_CONFLICT")
```

</details>

#### binds operations against the separately accepted policy

- Modify entity_uid after freezing request binding and verify host failure
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: solved.result.status equals `failed`


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req SCVN-C03
# @req AT-C04
step("Modify entity_uid after freezing request binding and verify host failure")
var input = setup_simple_source_fixture()
val request = freeze_simple_source_fixture(input)
val policy = setup_simple_source_policy(request)
input.edits[0].entity_uid = "candidate-invented-identity"
val solved = solve_simple_source_v1(request, policy, input)
expect(solved.result.status).to_equal("failed")
expect(solved.candidate).to_be_nil()
```

</details>

#### refuses unverified moves and stale moved-side byte evidence

- Change path without move evidence and with stale side digest
   - Text capture: after_step


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req SCVN-S02
# @req AT-S01
step("Change path without move evidence and with stale side digest")
var input = setup_simple_source_fixture()
input.raw.left.path = "src/unverified.spl"
check_simple_source_conflict(input, "SOURCE_MOVE_EVIDENCE_REQUIRED")
input.raw.moves = [SourceMoveEvidenceV1(operation_id: "move", producer_id: "accepted-editor", file_uid: input.raw.base.file_uid, base_revision: input.raw.base.revision, side_revision: input.raw.left.revision, from_path: input.raw.base.path, to_path: input.raw.left.path, expected_base_bytes_digest: sha256_u8_hex(input.raw.base.bytes), expected_side_bytes_digest: sha256_u8_hex(input.raw.base.bytes))]
check_simple_source_conflict(input, "SOURCE_MOVE_EVIDENCE_REQUIRED")
```

</details>

#### sorts admitted disjoint operations independently of producer traversal

- Reverse edit array order and verify identical reconstructed bytes
   - Text capture: after_step
   - Evidence: text output verified by 2 expected checks
   - Expected: first.candidate.unwrap().bytes equals `second.candidate.unwrap().bytes`
   - Expected: first.result.input_binding_key == second.result.input_binding_key is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req SCVN-P03
# @req AT-P05
step("Reverse edit array order and verify identical reconstructed bytes")
val input = setup_simple_source_fixture()
var reordered = input
reordered.edits = [input.edits[1], input.edits[0]]
val first = exercise_simple_source_fixture(input)
val second = exercise_simple_source_fixture(reordered)
expect(first.candidate.unwrap().bytes).to_equal(second.candidate.unwrap().bytes)
expect(first.result.input_binding_key == second.result.input_binding_key).to_equal(false)
```

</details>

#### enforces a bounded operation count before operation payload hashing

- Push >128 edit operations and verify pre-hash resource_limited refusal
   - Text capture: after_step
   - Evidence: text output verified by 2 expected checks
   - Expected: solved.result.status equals `resource_limited`
   - Expected: solved.result.input_binding_key equals ``


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req SCVN-P02
# @req AT-P03
step("Push >128 edit operations and verify pre-hash resource_limited refusal")
var input = setup_simple_source_fixture()
val request = freeze_simple_source_fixture(input)
val policy = setup_simple_source_policy(request)
while input.edits.len() <= 128: input.edits.push(input.edits[0])
val solved = solve_simple_source_v1(request, policy, input)
expect(solved.result.status).to_equal("resource_limited")
expect(solved.result.input_binding_key).to_equal("")
```

</details>

#### rejects a mismatched domain profile without changing saved bytes

- Route an .sdn path to source.simple and verify SIMPLE_PROFILE_MISMATCH
   - Text capture: after_step


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req SCVN-C02
# @req AT-C03
step("Route an .sdn path to source.simple and verify SIMPLE_PROFILE_MISMATCH")
var input = setup_simple_source_fixture()
input.raw.base.path = "src/simple.sdn"
input.raw.left.path = input.raw.base.path
input.raw.right.path = input.raw.base.path
check_simple_source_conflict(input, "SIMPLE_PROFILE_MISMATCH")
```

</details>

#### retains invalid source and literal conflict markers without self validation

- Submit invalid syntax containing literal conflict marker and NUL byte
   - Text capture: after_step
   - Evidence: text output verified by 3 expected checks
   - Expected: solved.candidate.unwrap().bytes contains `0u8`
   - Expected: solved.inputs.raw.left.bytes equals `input.raw.left.bytes`
   - Expected: solved.result.validation_status equals `external-validation-required`


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req SCVN-O01
# @req AT-S07
step("Submit invalid syntax containing literal conflict marker and NUL byte")
var input = setup_simple_source_fixture()
input.edits[0].replacement = text_to_bytes("bad syntax <<<<<<< literal") + [0u8]
input.raw.left.bytes = input.raw.base.bytes[0:input.edits[0].start_byte] + input.edits[0].replacement + input.raw.base.bytes[input.edits[0].end_byte:]
val solved = exercise_simple_source_fixture(input)
expect(solved.candidate.unwrap().bytes.contains(0u8)).to_equal(true)
expect(solved.inputs.raw.left.bytes).to_equal(input.raw.left.bytes)
expect(solved.result.validation_status).to_equal("external-validation-required")
```

</details>

#### preserves cancellation and pre-serialization budget refusal

- Verify cancelled and insufficient logical_work_budget outcomes
   - Text capture: after_step
   - Evidence: text output verified by 2 expected checks
   - Expected: solve_simple_source_v1(request, policy, input).result.status equals `cancelled`
   - Expected: solve_simple_source_v1(request, policy, input).result.status equals `resource_limited`


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req SCVN-P02
# @req AT-P03
step("Verify cancelled and insufficient logical_work_budget outcomes")
val input = setup_simple_source_fixture()
var request = freeze_simple_source_fixture(input)
val policy = setup_simple_source_policy(request)
request.cancelled = true
expect(solve_simple_source_v1(request, policy, input).result.status).to_equal("cancelled")
request.cancelled = false
request.logical_work_budget = 1
expect(solve_simple_source_v1(request, policy, input).result.status).to_equal("resource_limited")
```

</details>

#### validates reconstructed Simple source through solve_registered_simple_source_v1 and solve_registered_validated_v1

- Provision a pinned source.simple provider lockfile and run registered solve + validation
   - Artifact capture: after_step
   - Evidence: artifact verified by 4 expected checks
   - Expected: reg_solved.candidate.is_some() is true
   - Expected: validated.status equals `proposed`
   - Expected: validated.complete_proposal is true
   - Expected: validated.deterministic_result_key.len() equals `64`
- Verify unbalanced delimiters fail source.simple language-parse validation
   - Artifact capture: after_step
   - Evidence: artifact verified by 3 expected checks
   - Expected: bad_val.status equals `conflicted`
   - Expected: bad_val.conflicts[0].code equals `VALIDATOR_FAILED:source.simple:language-parse`
   - Expected: dir_remove_all(root) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 27 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req SCVN-P04
# @req AT-P06
step("Provision a pinned source.simple provider lockfile and run registered solve + validation")
val (root, lock_sha, p_sha, m_sha, s_sha) = setup_registered_simple_lock_v1("policy-simp-1")
val input = setup_simple_source_fixture()
var req = freeze_simple_source_fixture(input)
req.binding.policy_revision = "policy-simp-1"
req.binding.parser_lock_digest = p_sha
req.binding.solver_lock_digest = s_sha
req.binding.configuration_digest = lock_sha
var pol = setup_simple_source_policy(req)
pol.model.lock_digest = m_sha
val limits = sdn_strict_limits_v1()

val reg_solved = solve_registered_simple_source_v1(root, lock_sha, req, pol, input, limits)
expect(reg_solved.candidate.is_some()).to_equal(true)
val cand_text = "fn alpha() -> i64:\n    10\n\nfn beta() -> i64:\n    20\n"
val validated = solve_registered_validated_v1(root, lock_sha, req, pol, "", cand_text, [], limits)
expect(validated.status).to_equal("proposed")
expect(validated.complete_proposal).to_equal(true)
expect(validated.deterministic_result_key.len()).to_equal(64)

step("Verify unbalanced delimiters fail source.simple language-parse validation")
val bad_val = solve_registered_validated_v1(root, lock_sha, req, pol, "", "fn broken( -> i64:\n    1\n", [], limits)
expect(bad_val.status).to_equal("conflicted")
expect(bad_val.conflicts[0].code).to_equal("VALIDATOR_FAILED:source.simple:language-parse")
expect(dir_remove_all(root)).to_equal(true)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 18 |
| Active scenarios | 18 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


## Related Documentation

- **Requirements:** `doc/02_requirements/feature/scv_full_phase2_2026-10-27.md`
- **Plan:** `doc/03_plan/app/tools/scv_sdn_solver_gateway_master_plan_2026-10-26.md`
- **Design:** `doc/05_design/scv_simple_entity_solver_v1.md`
- **Research:** `doc/01_research/local/scv_full_phase2_2026-10-27.md`


</details>
