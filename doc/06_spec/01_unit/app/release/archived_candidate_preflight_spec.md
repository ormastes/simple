# Archived Windows candidate preflight

> Read-only admission, exact archive and provider metadata checks. Provider responses in these scenarios are synthetic. They do not establish a live authenticated acquisition or provider attempt provenance.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 5 | 5 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Archived Windows candidate preflight

Read-only admission, exact archive and provider metadata checks. Provider responses in these scenarios are synthetic. They do not establish a live authenticated acquisition or provider attempt provenance.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Requirements | doc/05_design/infra/archived_candidate_preflight.md |
| Plan | doc/03_plan/agent_tasks/simple_registry_package_distribution.md |
| Design | doc/05_design/infra/archived_candidate_preflight.md |
| Research | N/A |
| Source | `test/01_unit/app/release/archived_candidate_preflight_spec.spl` |
| Updated | 2026-12-02 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

Read-only admission, exact archive and provider metadata checks. Provider
responses in these scenarios are synthetic. They do not establish a live
authenticated acquisition or provider attempt provenance.

## Examples

Run this focused spec with the qualified release CLI using
`simple test test/01_unit/app/release/archived_candidate_preflight_spec.spl --mode=interpreter --assert-ran`.
Expect the candidate identity, qualification receipt and provider metadata checks
to accept the matching fixtures and refuse the mismatches listed below.

**Requirements:** doc/05_design/infra/archived_candidate_preflight.md
**Plan:** doc/03_plan/agent_tasks/simple_registry_package_distribution.md
**Design:** doc/05_design/infra/archived_candidate_preflight.md
**Research:** N/A

## Scenarios

### Archived Windows candidate preflight

#### binds the immutable provider artifact to the independently approved pins

- Confirm matching independently approved pins and reject divergent acquisition evidence
   - Expected: check_archived_candidate_identity(candidate, _pins("7"), _acquisition("7", WINDOWS, ARCHIVE, EVIDENCE)).is_ok() is true
   - Expected: check_archived_candidate_identity(candidate, _pins("7"), _acquisition("8", WINDOWS, ARCHIVE, EVIDENCE)).is_ok() is false
   - Expected: check_archived_candidate_identity(candidate, _pins("7"), _acquisition("7", WINDOWS, EVIDENCE, EVIDENCE)).is_ok() is false
   - Expected: check_archived_candidate_identity(candidate, _pins("7"), _acquisition("7", LINUX, ARCHIVE, EVIDENCE)).is_ok() is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Confirm matching independently approved pins and reject divergent acquisition evidence")
val candidate = _candidate()
expect(check_archived_candidate_identity(candidate, _pins("7"), _acquisition("7", WINDOWS, ARCHIVE, EVIDENCE)).is_ok()).to_equal(true)
expect(check_archived_candidate_identity(candidate, _pins("7"), _acquisition("8", WINDOWS, ARCHIVE, EVIDENCE)).is_ok()).to_equal(false)
expect(check_archived_candidate_identity(candidate, _pins("7"), _acquisition("7", WINDOWS, EVIDENCE, EVIDENCE)).is_ok()).to_equal(false)
expect(check_archived_candidate_identity(candidate, _pins("7"), _acquisition("7", LINUX, ARCHIVE, EVIDENCE)).is_ok()).to_equal(false)
```

</details>

#### checks the exact qualification bytes and required Windows support row

- Verify the qualification receipt against admission and required Windows support
   - Expected: _check_receipt(candidate, receipt) is true
   - Expected: _check_receipt(candidate, _receipt(candidate, rows.replace(WINDOWS, LINUX), "true")) is false
   - Expected: _check_receipt(candidate, _receipt(candidate, rows, "\"true\"")) is false
- Refuse different retained qualification bytes


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Verify the qualification receipt against admission and required Windows support")
val candidate = _candidate()
val rows = required_support_json(parse_support_policy(SUPPORT), "rc")
val receipt = _receipt(candidate, rows, "true")
expect(_check_receipt(candidate, receipt)).to_equal(true)
expect(_check_receipt(candidate, _receipt(candidate, rows.replace(WINDOWS, LINUX), "true"))).to_equal(false)
expect(_check_receipt(candidate, _receipt(candidate, rows, "\"true\""))).to_equal(false)
step("Refuse different retained qualification bytes")
val digest = _sha(receipt)
val altered = text_to_bytes_linear(receipt + "\n")
expect(check_archived_candidate_qualification(candidate, _admission(candidate, digest),
    _acquisition("7", WINDOWS, ARCHIVE, digest), text_to_bytes_linear(SUPPORT), altered).is_ok()).to_equal(false)
```

</details>

#### checks provider metadata against the exact candidate and archive pins

- Confirm the completed attempt and its immutable artifact coordinates against the approved pins
   - Expected: _check_provider(run_record, artifact_record) is true
- Refuse incorrect run, repository, workflow, ref or artifact coordinates
   - Expected: _check_provider(run_record.replace("\"run_attempt\":2", "\"run_attempt\":3"), artifact_record) is false
   - Expected: _check_provider(run_record.replace("ormastes/simple", "another/simple"), artifact_record) is false
   - Expected: _check_provider(run_record.replace("windows-candidate.yml", "other.yml"), artifact_record) is false
   - Expected: _check_provider(run_record.replace("a002", "a003"), artifact_record) is false
   - Expected: _check_provider(run_record.replace("\"conclusion\":\"success\"", "\"conclusion\":\"failure\""), artifact_record) is false
   - Expected: _check_provider(run_record.replace("\"event\":\"push\"", "\"event\":\"pull_request\""), artifact_record) is false
   - Expected: _check_provider(run_record, artifact_record.replace("\"head_repository_id\":10", "\"head_repository_id\":11")) is false
   - Expected: _check_provider(run_record, artifact_record.replace("\"workflow_run\":{\"id\":42", "\"workflow_run\":{\"id\":43")) is false
   - Expected: _check_provider(run_record, artifact_record.replace("\"size_in_bytes\":120", "\"size_in_bytes\":121")) is false
   - Expected: _check_provider(run_record, artifact_record.replace(ARCHIVE, EVIDENCE)) is false
   - Expected: _check_provider(run_record, artifact_record.replace("\"expired\":false", "\"expired\":true")) is false
- Refuse missing, duplicate or wrongly typed authority fields
   - Expected: _check_provider(run_record.replace("\"run_attempt\":2,", ""), artifact_record) is false
   - Expected: _check_provider(run_record.replace("\"run_attempt\":2", "\"run_attempt\":2,\"run_attempt\":2"), artifact_record) is false
   - Expected: _check_provider(run_record, artifact_record.replace("\"id\":7", "\"id\":\"7\"")) is false
   - Expected: _check_provider(run_record, artifact_record.replace("\"size_in_bytes\":120", "\"size_in_bytes\":120.0")) is false
   - Expected: _check_provider(run_record, artifact_record.replace("\"expired\":false", "\"expired\":\"false\"")) is false
   - Expected: _check_provider(run_record, artifact_record.replace("\"expired\":false,", "")) is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 25 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Confirm the completed attempt and its immutable artifact coordinates against the approved pins")
val run_record = _provider_run()
val artifact_record = _provider_artifact()
expect(_check_provider(run_record, artifact_record)).to_equal(true)

step("Refuse incorrect run, repository, workflow, ref or artifact coordinates")
expect(_check_provider(run_record.replace("\"run_attempt\":2", "\"run_attempt\":3"), artifact_record)).to_equal(false)
expect(_check_provider(run_record.replace("ormastes/simple", "another/simple"), artifact_record)).to_equal(false)
expect(_check_provider(run_record.replace("windows-candidate.yml", "other.yml"), artifact_record)).to_equal(false)
expect(_check_provider(run_record.replace("a002", "a003"), artifact_record)).to_equal(false)
expect(_check_provider(run_record.replace("\"conclusion\":\"success\"", "\"conclusion\":\"failure\""), artifact_record)).to_equal(false)
expect(_check_provider(run_record.replace("\"event\":\"push\"", "\"event\":\"pull_request\""), artifact_record)).to_equal(false)
expect(_check_provider(run_record, artifact_record.replace("\"head_repository_id\":10", "\"head_repository_id\":11"))).to_equal(false)
expect(_check_provider(run_record, artifact_record.replace("\"workflow_run\":{\"id\":42", "\"workflow_run\":{\"id\":43"))).to_equal(false)
expect(_check_provider(run_record, artifact_record.replace("\"size_in_bytes\":120", "\"size_in_bytes\":121"))).to_equal(false)
expect(_check_provider(run_record, artifact_record.replace(ARCHIVE, EVIDENCE))).to_equal(false)
expect(_check_provider(run_record, artifact_record.replace("\"expired\":false", "\"expired\":true"))).to_equal(false)

step("Refuse missing, duplicate or wrongly typed authority fields")
expect(_check_provider(run_record.replace("\"run_attempt\":2,", ""), artifact_record)).to_equal(false)
expect(_check_provider(run_record.replace("\"run_attempt\":2", "\"run_attempt\":2,\"run_attempt\":2"), artifact_record)).to_equal(false)
expect(_check_provider(run_record, artifact_record.replace("\"id\":7", "\"id\":\"7\""))).to_equal(false)
expect(_check_provider(run_record, artifact_record.replace("\"size_in_bytes\":120", "\"size_in_bytes\":120.0"))).to_equal(false)
expect(_check_provider(run_record, artifact_record.replace("\"expired\":false", "\"expired\":\"false\""))).to_equal(false)
expect(_check_provider(run_record, artifact_record.replace("\"expired\":false,", ""))).to_equal(false)
```

</details>

#### plans exact repository scoped reads only from approved candidate coordinates

- Derive the attempt, artifact and archive resource from the validated pins
   - Expected: plan.api_host equals `api.github.com`
   - Expected: plan.attempt_resource equals `repos/ormastes/simple/actions/runs/42/attempts/2`
   - Expected: plan.artifact_resource equals `repos/ormastes/simple/actions/artifacts/7`
   - Expected: plan.archive_resource equals `repos/ormastes/simple/actions/artifacts/7/zip`
   - Expected: plan.archive_bytes equals `120u64`
   - Expected: plan.archive_sha256 equals `ARCHIVE`
- Refuse unapproved or noncanonical artifact identifiers before any provider read
   - Expected: plan_archived_candidate_provider_reads(_candidate(), _pins("07")).is_err() is true
   - Expected: plan_archived_candidate_provider_reads(_candidate(), _pins("7/zip")).is_err() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Derive the attempt, artifact and archive resource from the validated pins")
val plan = plan_archived_candidate_provider_reads(_candidate(), _pins("7")).unwrap()
expect(plan.api_host).to_equal("api.github.com")
expect(plan.attempt_resource).to_equal("repos/ormastes/simple/actions/runs/42/attempts/2")
expect(plan.artifact_resource).to_equal("repos/ormastes/simple/actions/artifacts/7")
expect(plan.archive_resource).to_equal("repos/ormastes/simple/actions/artifacts/7/zip")
expect(plan.archive_bytes).to_equal(120u64)
expect(plan.archive_sha256).to_equal(ARCHIVE)
step("Refuse unapproved or noncanonical artifact identifiers before any provider read")
expect(plan_archived_candidate_provider_reads(_candidate(), _pins("07")).is_err()).to_equal(true)
expect(plan_archived_candidate_provider_reads(_candidate(), _pins("7/zip")).is_err()).to_equal(true)
```

</details>

#### binds a retained real ZIP to its matching provider metadata and approved digest

- Prepare the independently generated ZIP and its exact synthetic provider records
   - Expected: bytes.len() equals `120`
   - Expected: package_bytes_sha256(bytes).unwrap() equals `FIXTURE_ARCHIVE_SHA`
   - Expected: output.close() is true
- Verify exact bytes while retaining the caller's descriptor and sequential cursor
   - Expected: file.read_exact(4).unwrap() equals `[80u8, 75u8, 3u8, 4u8]`
   - Expected: check_archived_candidate_provider_archive(_candidate(), pins, run, artifact, file).is_ok() is true
   - Expected: file.position equals `4u64`
   - Expected: file.close() is true
   - Expected: file_remove(path) is true
- Reject a same-length changed ZIP even with matching provider metadata
   - Expected: changed_output.close() is true
   - Expected: check_archived_candidate_provider_archive(_candidate(), pins, run, artifact, changed_file).is_err() is true
   - Expected: changed_file.close() is true
   - Expected: file_remove(path) is true
   - Expected: dir_remove(root, false) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 33 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Prepare the independently generated ZIP and its exact synthetic provider records")
val bytes = _fixture_zip()
expect(bytes.len()).to_equal(120)
expect(package_bytes_sha256(bytes).unwrap()).to_equal(FIXTURE_ARCHIVE_SHA)
var pins = _pins("7")
pins.archive_sha256 = FIXTURE_ARCHIVE_SHA
val run = _provider_run()
val artifact = _provider_artifact().replace(ARCHIVE, FIXTURE_ARCHIVE_SHA)
val root = secure_temp_dir(".", "archived-provider-").unwrap()
val path = root + "/candidate.zip"
var output = retained_file_open(path, 120u64, true).unwrap()
output.write(bytes).unwrap()
expect(output.close()).to_equal(true)
var file = retained_file_open(path, 120u64).unwrap()
step("Verify exact bytes while retaining the caller's descriptor and sequential cursor")
expect(file.read_exact(4).unwrap()).to_equal([80u8, 75u8, 3u8, 4u8])
expect(check_archived_candidate_provider_archive(_candidate(), pins, run, artifact, file).is_ok()).to_equal(true)
expect(file.position).to_equal(4u64)
expect(check_archived_candidate_provider_archive(_candidate(), pins, run,
    artifact.replace("\"id\":7", "\"id\":8"), file).is_err()).to_equal(true)
expect(file.close()).to_equal(true)
expect(file_remove(path)).to_equal(true)
step("Reject a same-length changed ZIP even with matching provider metadata")
var changed = bytes
changed[35] = 103u8
var changed_output = retained_file_open(path, 120u64, true).unwrap()
changed_output.write(changed).unwrap()
expect(changed_output.close()).to_equal(true)
var changed_file = retained_file_open(path, 120u64).unwrap()
expect(check_archived_candidate_provider_archive(_candidate(), pins, run, artifact, changed_file).is_err()).to_equal(true)
expect(changed_file.close()).to_equal(true)
expect(file_remove(path)).to_equal(true)
expect(dir_remove(root, false)).to_equal(true)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 5 |
| Active scenarios | 5 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


## Related Documentation

- **Requirements:** `doc/05_design/infra/archived_candidate_preflight.md`
- **Plan:** `doc/03_plan/agent_tasks/simple_registry_package_distribution.md`
- **Design:** `doc/05_design/infra/archived_candidate_preflight.md`


</details>
