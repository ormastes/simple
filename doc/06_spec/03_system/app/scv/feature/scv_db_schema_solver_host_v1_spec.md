# SCV DB Schema Solver Host v1 Specification

> The DB schema solver (`solve_db_schema_v1`, `solve_registered_db_schema_v1`) combines compatible independent column additions by stable `ColumnUid`, preserves historical v1 edit adapters across column renames, refuses same-name independent column collisions (`SCVDB_SCHEMA_NAME_COLLISION`), rejects cross-domain raw source providers, and bounds schema metadata/nesting before encoding.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 6 | 6 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# SCV DB Schema Solver Host v1 Specification

The DB schema solver (`solve_db_schema_v1`, `solve_registered_db_schema_v1`) combines compatible independent column additions by stable `ColumnUid`, preserves historical v1 edit adapters across column renames, refuses same-name independent column collisions (`SCVDB_SCHEMA_NAME_COLLISION`), rejects cross-domain raw source providers, and bounds schema metadata/nesting before encoding.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Requirements | doc/02_requirements/feature/scv_full_phase2_2026-10-27.md |
| Plan | doc/03_plan/app/tools/scv_sdn_solver_gateway_master_plan_2026-10-26.md |
| Design | doc/05_design/scv_solver_host_v1_2026-10-27.md |
| Research | doc/01_research/local/scv_full_phase2_2026-10-27.md |
| Source | `test/03_system/app/scv/feature/scv_db_schema_solver_host_v1_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

The DB schema solver (`solve_db_schema_v1`, `solve_registered_db_schema_v1`)
combines compatible independent column additions by stable `ColumnUid`,
preserves historical v1 edit adapters across column renames, refuses
same-name independent column collisions (`SCVDB_SCHEMA_NAME_COLLISION`),
rejects cross-domain raw source providers, and bounds schema metadata/nesting
before encoding.

## Examples

```simple
val solved = exercise_scv_operation(request, policy, base, left, right)
val candidate = solved.proposal.unwrap().candidate.unwrap()
expect(candidate.columns.len()).to_equal(3)
```

- Independent column additions merge into a single schema candidate while preserving original `ColumnUid` identities.
- Independent same-name column additions emit `SCVDB_SCHEMA_NAME_COLLISION` under `db.schema`.
- Registered schema validation (`solve_registered_validated_v1`) checks `schema-identity-uniqueness` and `causal-dependency-closure`.

## Recovery and troubleshooting

- If `SCVDB_SCHEMA_NAME_COLLISION` occurs, either coalesce the two `ColumnUid`s through an explicit migration rule or rename one column before retrying.
- If `unsupported` occurs, verify `policy.solver.provider_id` is the `db.schema` solver rather than `scv.solver.source-bytes.v1`.
- If `resource_limited` occurs, check table metadata length and `DbDefaultRuleV2` nesting depth.

## Scenarios

### Real schema solver through the shared host

#### combines independent columns then preserves the original UID for an old-schema update after rename

- Setup base schema, legacy v1 patch, and two independent column additions
   - Text capture: after_step
- Exercise solve_db_schema_v1, apply a rename, and adapt an offline v1 edit
   - Text capture: after_step
- Collect evidence and verify column count, UID preservation, and closed protocol oracle
   - Text capture: after_step
   - Evidence: text output verified by 11 expected checks
   - Expected: evidence.status equals `needs_inputs`
   - Expected: evidence.execution_status equals `unqualified-builtin-execution`
   - Expected: evidence.deterministic_result_key equals ``
   - Expected: candidate.columns.len() equals `3`
   - Expected: db_schema_uid_equal_v2(edit.address.column_uid, title_uid) is true
   - Expected: renamed.columns[db_schema_column_index_v2(renamed, edit.address.column_uid)].name equals `summary`
   - Expected: db_cell_state_bytes_v2(edit.after).unwrap() equals `db_cell_state_bytes_v2(DbCellStateV2.Value(DbValue.Text("edited offline"))).u... (full value in folded executable source)`
   - Expected: db_patch_bytes(legacy).unwrap() equals `original_patch`
   - Expected: db_patch_digest(legacy).unwrap() equals `original_digest`
   - Expected: legacy.signature equals `[7u8, 8u8]`
   - Expected: compare_evidence(ev, spec).status equals `EvidenceStatus.passed`


<details>
<summary>Executable SSpec</summary>

Runnable source: 59 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req SCVN-D02
# @req AT-D01
# @req AT-D04
# @req AT-D05
step("Setup base schema, legacy v1 patch, and two independent column additions")
val base = setup_scv_fixture()
val legacy = setup_scv_legacy_patch("old-v1-schema")
val original_patch = db_patch_bytes(legacy).unwrap()
val original_digest = db_patch_digest(legacy).unwrap()
val historical_binding = DbV1SchemaBindingV2(v1_schema_revision: legacy.schema_revision, original_schema_revision: base.revision, binding_digest: db_schema_v1_binding_digest_v2(legacy.schema_revision, base).unwrap())
val left = exercise_scv_schema_add(base, 2u64, "labels", false, DbDefaultRuleV2.NoDefault)
val right = exercise_scv_schema_add(base, 2u64, "priority", true, DbDefaultRuleV2.Constant(DbValue.Text("normal")))
val request = freeze_scv_candidate(base, left, right)
val policy = setup_scv_policy(request.binding)

step("Exercise solve_db_schema_v1, apply a rename, and adapt an offline v1 edit")
val solved = exercise_scv_operation(request, policy, base, left, right)
val candidate = solved.proposal.unwrap().candidate.unwrap()
val title_uid = base.columns[0].column_uid
val rename = exercise_scv_schema_change(candidate, title_uid, 20u64, DbSchemaChangeV2.RenameColumn(title_uid, "summary"))
val renamed = db_schema_apply_v2(candidate, rename).unwrap()
val row = entity_ref_provisional(setup_scv_schema_uid("task", 1u64, false))
val edit = db_schema_adapt_v1_edit_v2(historical_binding, base, renamed, legacy, row, FieldEdit(field: "title", before: DbValue.Text("draft"), after: DbValue.Text("edited offline"))).unwrap()

step("Collect evidence and verify column count, UID preservation, and closed protocol oracle")
val evidence = collect_scv_evidence(solved)
expect(evidence.status).to_equal("needs_inputs")
expect(evidence.execution_status).to_equal("unqualified-builtin-execution")
expect(evidence.deterministic_result_key).to_equal("")
expect(candidate.columns.len()).to_equal(3)
expect(db_schema_uid_equal_v2(edit.address.column_uid, title_uid)).to_equal(true)
expect(renamed.columns[db_schema_column_index_v2(renamed, edit.address.column_uid)].name).to_equal("summary")
expect(db_cell_state_bytes_v2(edit.after).unwrap()).to_equal(db_cell_state_bytes_v2(DbCellStateV2.Value(DbValue.Text("edited offline"))).unwrap())
expect(db_patch_bytes(legacy).unwrap()).to_equal(original_patch)
expect(db_patch_digest(legacy).unwrap()).to_equal(original_digest)
expect(legacy.signature).to_equal([7u8, 8u8])
check_exact_subject(evidence, candidate)
check_byte_preservation(solved, base, left, right)
check_expected_conflicts(evidence, [])
check_cold_warm_equivalence(request, policy, base, left, right)

val trace = protocol_trace(
    "scv-db-schema",
    "schema-merge-1",
    [protocol_frame(0, ProtocolDirection.server_to_client, "schema-merge-1", "db-1",
        "DB-SCHEMA/1.0 {evidence.status}\r\nColumns: {candidate.columns.len()}\r\nRenamed-Col: {renamed.columns[db_schema_column_index_v2(renamed, edit.address.column_uid)].name}\r\n\r\n{evidence.execution_status}\r\n",
        "scv.db.schema/1")]
)
val ev = trace_to_evidence(trace, "scv.db.schema/1")
val spec = oracle_spec(
    "scv.db.schema/1",
    [
        check_exact("response.start_line", "DB-SCHEMA/1.0 needs_inputs"),
        check_exact("response.headers.columns", "3"),
        check_exact("response.headers.renamed-col", "summary"),
        check_exact("response.body.lines", "unqualified-builtin-execution")
    ]
)
expect(compare_evidence(ev, spec).status).to_equal(EvidenceStatus.passed)
```

</details>

#### retains independently created same-name columns as schema conflicts

- Add a column named status independently on both branches
   - Text capture: after_step
- Verify SCVDB_SCHEMA_NAME_COLLISION and input preservation
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: solved.result.conflicts[0].domain equals `db.schema`


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req SCVN-D02
# @req AT-D02
step("Add a column named status independently on both branches")
val base = setup_scv_fixture()
val left = exercise_scv_schema_add(base, 2u64, "status", false, DbDefaultRuleV2.NoDefault)
val right = exercise_scv_schema_add(base, 2u64, "status", true, DbDefaultRuleV2.NoDefault)
val request = freeze_scv_candidate(base, left, right)

step("Verify SCVDB_SCHEMA_NAME_COLLISION and input preservation")
val solved = exercise_scv_operation(request, setup_scv_policy(request.binding), base, left, right)
check_expected_conflicts(solved.result, ["SCVDB_SCHEMA_NAME_COLLISION"])
check_byte_preservation(solved, base, left, right)
expect(solved.proposal.unwrap().candidate).to_be_nil()
expect(solved.result.conflicts[0].domain).to_equal("db.schema")
```

</details>

#### refuses a raw source provider on a schema-bound object

- Bind scv.solver.source-bytes.v1 to a db.schema request and verify unsupported refusal
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: solved.result.status equals `unsupported`


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req SCVN-P01
# @req AT-P01
step("Bind scv.solver.source-bytes.v1 to a db.schema request and verify unsupported refusal")
val base = setup_scv_fixture()
val request = freeze_scv_candidate(base, base, base)
var policy = setup_scv_policy(request.binding)
policy.solver.provider_id = "scv.solver.source-bytes.v1"
val solved = exercise_scv_operation(request, policy, base, base, base)
expect(solved.result.status).to_equal("unsupported")
expect(solved.proposal).to_be_nil()
check_byte_preservation(solved, base, base, base)
```

</details>

#### rejects a valid different schema whose bytes disagree with the frozen model ID

- Pass an un-frozen schema variant and verify failed status
   - Text capture: after_step
   - Evidence: text output verified by 2 expected checks
   - Expected: solved.result.status equals `failed`
   - Expected: solved.result.deterministic_result_key equals ``


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req SCVN-P03
# @req AT-P05
step("Pass an un-frozen schema variant and verify failed status")
val base = setup_scv_fixture()
val request = freeze_scv_candidate(base, base, base)
val extra = exercise_scv_schema_add(base, 2u64, "surprise", true, DbDefaultRuleV2.NoDefault)
val solved = exercise_scv_operation(request, setup_scv_policy(request.binding), base, base, extra)
expect(solved.result.status).to_equal("failed")
expect(solved.result.deterministic_result_key).to_equal("")
expect(solved.proposal).to_be_nil()
```

</details>

#### bounds schema metadata and deep default values before encoding them

- Test oversized table name and deeply nested default value against memory_budget
   - Text capture: after_step
   - Evidence: text output verified by 3 expected checks
   - Expected: metadata.result.status equals `resource_limited`
   - Expected: metadata.result.deterministic_result_key equals ``
   - Expected: nesting.result.status equals `resource_limited`


<details>
<summary>Executable SSpec</summary>

Runnable source: 19 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req SCVN-P02
# @req AT-P03
step("Test oversized table name and deeply nested default value against memory_budget")
val base = setup_scv_fixture()
var request = freeze_scv_candidate(base, base, base)
request.memory_budget = 1000000
val policy = setup_scv_policy(request.binding)
var huge = base
huge.table_name = "t".repeat(20000)
val metadata = exercise_scv_operation(request, policy, base, huge, base)
var nested = DbValue.Text("value")
for index in 0..40: nested = DbValue.List([nested])
var deep = base
deep.columns[0].default_rule = DbDefaultRuleV2.Constant(nested)
val nesting = exercise_scv_operation(request, policy, base, deep, base)
expect(metadata.result.status).to_equal("resource_limited")
expect(metadata.result.deterministic_result_key).to_equal("")
expect(nesting.result.status).to_equal("resource_limited")
expect(nesting.proposal).to_be_nil()
```

</details>

#### validates db.schema candidates and rejects duplicate column_uid via solve_registered_validated_v1

- Provision a pinned db.schema lockfile and run registered validation on valid and duplicate-UID schemas
   - Text capture: after_step
   - Evidence: text output verified by 6 expected checks
   - Expected: ok_val.status equals `proposed`
   - Expected: ok_val.complete_proposal is true
   - Expected: ok_val.deterministic_result_key.len() equals `64`
   - Expected: bad_val.status equals `conflicted`
   - Expected: bad_val.conflicts[0].code equals `VALIDATOR_FAILED:db.schema:schema-identity-uniqueness`
   - Expected: dir_remove_all(root) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 25 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req SCVN-P04
# @req AT-P06
step("Provision a pinned db.schema lockfile and run registered validation on valid and duplicate-UID schemas")
val (root, lock_sha, p_sha, m_sha, s_sha) = setup_registered_db_schema_lock_v1("policy-db-1")
val base = setup_scv_fixture()
var req = freeze_scv_candidate(base, base, base)
req.binding.policy_revision = "policy-db-1"
req.binding.parser_lock_digest = p_sha
req.binding.solver_lock_digest = s_sha
req.binding.configuration_digest = lock_sha
var pol = setup_scv_policy(req.binding)
pol.model.lock_digest = m_sha
val limits = sdn_strict_limits_v1()

val valid_schema = "schema_version: 1\ncolumns |column_uid, name|\n    \"col-1\", \"title\"\n    \"col-2\", \"priority\"\n"
val ok_val = solve_registered_validated_v1(root, lock_sha, req, pol, "schema_version: 1\n", valid_schema, [], limits)
expect(ok_val.status).to_equal("proposed")
expect(ok_val.complete_proposal).to_equal(true)
expect(ok_val.deterministic_result_key.len()).to_equal(64)

val dup_schema = "schema_version: 1\ncolumns |column_uid, name|\n    \"col-1\", \"a\"\n    \"col-1\", \"b\"\n"
val bad_val = solve_registered_validated_v1(root, lock_sha, req, pol, "schema_version: 1\n", dup_schema, [], limits)
expect(bad_val.status).to_equal("conflicted")
expect(bad_val.conflicts[0].code).to_equal("VALIDATOR_FAILED:db.schema:schema-identity-uniqueness")
expect(dir_remove_all(root)).to_equal(true)
```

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
- **Plan:** `doc/03_plan/app/tools/scv_sdn_solver_gateway_master_plan_2026-10-26.md`
- **Design:** `doc/05_design/scv_solver_host_v1_2026-10-27.md`
- **Research:** `doc/01_research/local/scv_full_phase2_2026-10-27.md`


</details>
