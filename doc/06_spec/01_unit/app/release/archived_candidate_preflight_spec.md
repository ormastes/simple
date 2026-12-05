# Archived Windows candidate preflight

> Read-only admission, exact archive and provider metadata checks. Provider responses in these scenarios are synthetic. The independently pinned summary checks model a reviewed producer step without establishing live authentication.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 10 | 10 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Archived Windows candidate preflight

Read-only admission, exact archive and provider metadata checks. Provider responses in these scenarios are synthetic. The independently pinned summary checks model a reviewed producer step without establishing live authentication.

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
| Updated | 2026-12-03 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

Read-only admission, exact archive and provider metadata checks. Provider
responses in these scenarios are synthetic. The independently pinned summary
checks model a reviewed producer step without establishing live authentication.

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

#### requires independently pinned producer evidence for the exact rerun attempt

- Verify the exact producer summary and its independently computed digest
   - Expected: package_bytes_sha256(bytes).unwrap() equals `FIXTURE_SUMMARY_SHA`
   - Expected: check_archived_candidate_attempt_summary(candidate, pins, FIXTURE_SUMMARY_SHA, bytes).is_ok() is true
- Reject evidence whose bytes differ from its independent pin
   - Expected: check_archived_candidate_attempt_summary(candidate, pins, EVIDENCE, bytes).is_err() is true
   - Expected: check_archived_candidate_attempt_summary(candidate, pins, FIXTURE_SUMMARY_SHA, []).is_err() is true
   - Expected: check_archived_candidate_attempt_summary(candidate, pins, "", bytes).is_err() is true
- Reject wrong attempt or artifact even when the summary digest matches those bytes
   - Expected: check_archived_candidate_attempt_summary(candidate, pins, package_bytes_sha256(wrong_bytes).unwrap(), wrong_bytes).is_err() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 17 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Verify the exact producer summary and its independently computed digest")
val candidate = _candidate()
val pins = _pins("7")
val summary = _attempt_summary()
val bytes = text_to_bytes_linear(summary)
expect(package_bytes_sha256(bytes).unwrap()).to_equal(FIXTURE_SUMMARY_SHA)
expect(check_archived_candidate_attempt_summary(candidate, pins, FIXTURE_SUMMARY_SHA, bytes).is_ok()).to_equal(true)
step("Reject evidence whose bytes differ from its independent pin")
expect(check_archived_candidate_attempt_summary(candidate, pins, EVIDENCE, bytes).is_err()).to_equal(true)
expect(check_archived_candidate_attempt_summary(candidate, pins, FIXTURE_SUMMARY_SHA, []).is_err()).to_equal(true)
expect(check_archived_candidate_attempt_summary(candidate, pins, "", bytes).is_err()).to_equal(true)
step("Reject wrong attempt or artifact even when the summary digest matches those bytes")
for wrong in [summary.replace("attempt: 2", "attempt: 1"), summary.replace("artifact-id: 7", "artifact-id: 8"),
              summary.replace(ARCHIVE, EVIDENCE), summary.replace("run-id: 42", "run-id: 43"),
              summary + "- workflow-run-attempt: 3\n", summary.replace("\n", "\r\n")]:
    val wrong_bytes = text_to_bytes_linear(wrong)
    expect(check_archived_candidate_attempt_summary(candidate, pins, package_bytes_sha256(wrong_bytes).unwrap(), wrong_bytes).is_err()).to_equal(true)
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

#### materializes approved HTTPS metadata targets without archive or credential authority

- Review the exact attempt and artifact HTTPS targets before credential selection
   - Expected: targets.attempt.tls is true
   - Expected: targets.attempt.host equals `api.github.com`
   - Expected: targets.attempt.port equals `443`
   - Expected: targets.attempt.address equals `192.0.2.10`
   - Expected: targets.attempt.path equals `/repos/ormastes/simple/actions/runs/42/attempts/2`
   - Expected: targets.artifact.path equals `/repos/ormastes/simple/actions/artifacts/7`
- Refuse loopback, unspecified, malformed addresses and redirected resource pins
   - Expected: plan_archived_candidate_metadata_targets(_candidate(), _pins("7"), "127.0.0.2").is_err() is true
   - Expected: plan_archived_candidate_metadata_targets(_candidate(), _pins("7"), "0.0.0.0").is_err() is true
   - Expected: plan_archived_candidate_metadata_targets(_candidate(), _pins("7"), "api.github.com").is_err() is true
   - Expected: plan_archived_candidate_metadata_targets(_candidate(), _pins("7/zip"), "192.0.2.10").is_err() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Review the exact attempt and artifact HTTPS targets before credential selection")
val targets = plan_archived_candidate_metadata_targets(_candidate(), _pins("7"), "192.0.2.10").unwrap()
expect(targets.attempt.tls).to_equal(true)
expect(targets.attempt.host).to_equal("api.github.com")
expect(targets.attempt.port).to_equal(443)
expect(targets.attempt.address).to_equal("192.0.2.10")
expect(targets.attempt.path).to_equal("/repos/ormastes/simple/actions/runs/42/attempts/2")
expect(targets.artifact.path).to_equal("/repos/ormastes/simple/actions/artifacts/7")
step("Refuse loopback, unspecified, malformed addresses and redirected resource pins")
expect(plan_archived_candidate_metadata_targets(_candidate(), _pins("7"), "127.0.0.2").is_err()).to_equal(true)
expect(plan_archived_candidate_metadata_targets(_candidate(), _pins("7"), "0.0.0.0").is_err()).to_equal(true)
expect(plan_archived_candidate_metadata_targets(_candidate(), _pins("7"), "api.github.com").is_err()).to_equal(true)
expect(plan_archived_candidate_metadata_targets(_candidate(), _pins("7/zip"), "192.0.2.10").is_err()).to_equal(true)
```

</details>

#### binds a nonsecret configured credential slot to exactly the approved metadata routes

- Select matching independent candidate and credential authority without reading a credential
   - Expected: check_archived_candidate_scoped_metadata_target(candidate, pins, authority, "fixture-reader", targets.attempt).is_ok() is true
   - Expected: check_archived_candidate_scoped_metadata_target(candidate, pins, authority, "fixture-reader", targets.artifact).is_ok() is true
- Refuse other credential slots, repositories, attempts and nonpublic metadata dial addresses
   - Expected: plan_archived_candidate_scoped_metadata(candidate, pins, authority, "other-reader").is_err() is true
   - Expected: plan_archived_candidate_scoped_metadata(candidate, pins, wrong, "fixture-reader").is_err() is true
   - Expected: plan_archived_candidate_scoped_metadata(candidate, pins, wrong, "fixture-reader").is_err() is true
   - Expected: plan_archived_candidate_scoped_metadata(candidate, pins, wrong, "fixture-reader").is_err() is true
- Refuse non-metadata routes, alternate hosts, ports and transport addresses
   - Expected: check_archived_candidate_scoped_metadata_target(candidate, pins, authority, "fixture-reader", changed).is_err() is true
   - Expected: check_archived_candidate_scoped_metadata_target(candidate, pins, authority, "fixture-reader", changed).is_err() is true
   - Expected: check_archived_candidate_scoped_metadata_target(candidate, pins, authority, "fixture-reader", changed).is_err() is true
   - Expected: check_archived_candidate_scoped_metadata_target(candidate, pins, authority, "fixture-reader", changed).is_err() is true
   - Expected: check_archived_candidate_scoped_metadata_target(candidate, pins, authority, "fixture-reader", changed).is_err() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 35 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Select matching independent candidate and credential authority without reading a credential")
val candidate = _candidate()
val pins = _pins("7")
val authority = _metadata_authority()
val targets = plan_archived_candidate_scoped_metadata(candidate, pins, authority, "fixture-reader").unwrap()
expect(check_archived_candidate_scoped_metadata_target(candidate, pins, authority, "fixture-reader", targets.attempt).is_ok()).to_equal(true)
expect(check_archived_candidate_scoped_metadata_target(candidate, pins, authority, "fixture-reader", targets.artifact).is_ok()).to_equal(true)
step("Refuse other credential slots, repositories, attempts and nonpublic metadata dial addresses")
expect(plan_archived_candidate_scoped_metadata(candidate, pins, authority, "other-reader").is_err()).to_equal(true)
var wrong = authority
wrong.repository = "other/simple"
expect(plan_archived_candidate_scoped_metadata(candidate, pins, wrong, "fixture-reader").is_err()).to_equal(true)
wrong = authority
wrong.run_attempt = "3"
expect(plan_archived_candidate_scoped_metadata(candidate, pins, wrong, "fixture-reader").is_err()).to_equal(true)
for address in ["127.0.0.1", "10.1.2.3", "169.254.1.1", "192.168.1.1", "192.0.2.1", "0.0.0.0"]:
    wrong = authority
    wrong.api_address = address
    expect(plan_archived_candidate_scoped_metadata(candidate, pins, wrong, "fixture-reader").is_err()).to_equal(true)
step("Refuse non-metadata routes, alternate hosts, ports and transport addresses")
var changed = targets.artifact
changed.path = changed.path + "/zip"
expect(check_archived_candidate_scoped_metadata_target(candidate, pins, authority, "fixture-reader", changed).is_err()).to_equal(true)
changed = targets.artifact
changed.host = "example.invalid"
expect(check_archived_candidate_scoped_metadata_target(candidate, pins, authority, "fixture-reader", changed).is_err()).to_equal(true)
changed = targets.artifact
changed.port = 444
expect(check_archived_candidate_scoped_metadata_target(candidate, pins, authority, "fixture-reader", changed).is_err()).to_equal(true)
changed = targets.artifact
changed.address = "1.1.1.1"
expect(check_archived_candidate_scoped_metadata_target(candidate, pins, authority, "fixture-reader", changed).is_err()).to_equal(true)
changed = targets.artifact
changed.tls = false
expect(check_archived_candidate_scoped_metadata_target(candidate, pins, authority, "fixture-reader", changed).is_err()).to_equal(true)
```

</details>

#### validates the scoped framed response pair before interpreting provider metadata

- Associate bounded synthetic responses with their exact attempt and artifact requests
   - Expected: check_archived_candidate_scoped_metadata_pair(candidate, pins, authority, attempt, artifact).is_ok() is true
- Refuse swapped response association, mixed credential scope, and mismatched exact artifact identity
   - Expected: check_archived_candidate_scoped_metadata_pair(candidate, pins, authority, artifact, attempt).is_err() is true
   - Expected: check_archived_candidate_scoped_metadata_pair(candidate, pins, authority, attempt, changed).is_err() is true
   - Expected: check_archived_candidate_scoped_metadata_pair(candidate, pins, authority, attempt, changed).is_err() is true
- Refuse trailing or truncated frame data even when the original response was valid
   - Expected: check_archived_candidate_scoped_metadata_pair(candidate, pins, authority, attempt, changed).is_err() is true
   - Expected: check_archived_candidate_scoped_metadata_pair(candidate, pins, authority, attempt, changed).is_err() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 24 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Associate bounded synthetic responses with their exact attempt and artifact requests")
val candidate = _candidate()
val pins = _pins("7")
val authority = _metadata_authority()
val targets = plan_archived_candidate_scoped_metadata(candidate, pins, authority, "fixture-reader").unwrap()
val attempt = _metadata_response(targets.attempt, _provider_run())
val artifact = _metadata_response(targets.artifact, _provider_artifact())
expect(check_archived_candidate_scoped_metadata_pair(candidate, pins, authority, attempt, artifact).is_ok()).to_equal(true)
step("Refuse swapped response association, mixed credential scope, and mismatched exact artifact identity")
expect(check_archived_candidate_scoped_metadata_pair(candidate, pins, authority, artifact, attempt).is_err()).to_equal(true)
var changed = artifact
changed.credential_slot = "other-reader"
expect(check_archived_candidate_scoped_metadata_pair(candidate, pins, authority, attempt, changed).is_err()).to_equal(true)
changed = _metadata_response(targets.artifact, _provider_artifact().replace("\"id\":7", "\"id\":8"))
expect(check_archived_candidate_scoped_metadata_pair(candidate, pins, authority, attempt, changed).is_err()).to_equal(true)
step("Refuse trailing or truncated frame data even when the original response was valid")
changed = artifact
var extra = changed.wire
extra.push(32u8)
changed.wire = extra
expect(check_archived_candidate_scoped_metadata_pair(candidate, pins, authority, attempt, changed).is_err()).to_equal(true)
changed = artifact
changed.wire = text_to_bytes_linear("HTTP/1.1 200 OK\r\nContent-Type: application/vnd.github+json\r\nContent-Length: 2\r\nConnection: close\r\n\r\n{")
expect(check_archived_candidate_scoped_metadata_pair(candidate, pins, authority, attempt, changed).is_err()).to_equal(true)
```

</details>

#### admits only bounded explicit GitHub JSON response framing

- Accept a small JSON response with an explicit UTF-8 media type
   - Expected: reader.feed(text_to_bytes_linear(wire)).is_ok() is true
   - Expected: reader.finish_bytes().unwrap() equals `text_to_bytes_linear("{}")`
- Reject redirect, unexpected representation, encoding and oversized body
   - Expected: refused.feed(text_to_bytes_linear(rejected)).is_err() is true
- Keep the existing SDN and binary distribution profiles strict
   - Expected: sdn.feed(text_to_bytes_linear(wire)).is_err() is true
   - Expected: binary.feed(text_to_bytes_linear(wire)).is_err() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 18 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Accept a small JSON response with an explicit UTF-8 media type")
val wire = "HTTP/1.1 200 OK\r\nContent-Type: application/json; charset=utf-8\r\nContent-Length: 2\r\nConnection: close\r\n\r\n{}"
var reader = BoundedHttpReadV1.create_for_media(2, "application/vnd.github+json")
expect(reader.feed(text_to_bytes_linear(wire)).is_ok()).to_equal(true)
expect(reader.finish_bytes().unwrap()).to_equal(text_to_bytes_linear("{}"))
step("Reject redirect, unexpected representation, encoding and oversized body")
for rejected in [wire.replace("200 OK", "302 Found"), wire.replace("application/json; charset=utf-8", "text/html"),
                 wire.replace("charset=utf-8", "charset=iso-8859-1"),
                 wire.replace("Connection: close", "Connection: close\r\nLocation: https://example.invalid"),
                 wire.replace("Connection: close", "Connection: close\r\nContent-Encoding: gzip"),
                 wire.replace("Content-Length: 2", "Content-Length: 3"), wire + " "]:
    var refused = BoundedHttpReadV1.create_for_media(2, "application/vnd.github+json")
    expect(refused.feed(text_to_bytes_linear(rejected)).is_err()).to_equal(true)
step("Keep the existing SDN and binary distribution profiles strict")
var sdn = BoundedHttpReadV1.create_for_media(2, "application/sdn")
var binary = BoundedHttpReadV1.create_for_media(2, "application/octet-stream")
expect(sdn.feed(text_to_bytes_linear(wire)).is_err()).to_equal(true)
expect(binary.feed(text_to_bytes_linear(wire)).is_err()).to_equal(true)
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
- Bind the same retained bytes to the independent producer attempt evidence
   - Expected: check_archived_candidate_attempt_archive(_candidate(), pins, run, artifact, FIXTURE_ZIP_SUMMARY_SHA, summary_bytes, file).is_ok() is true
   - Expected: file.position equals `4u64`
   - Expected: check_archived_candidate_attempt_archive(_candidate(), pins, run, artifact, EVIDENCE, summary_bytes, file).is_err() is true
   - Expected: file.close() is true
   - Expected: file_remove(path) is true
- Reject a same-length changed ZIP even with matching provider metadata
   - Expected: changed_output.close() is true
   - Expected: check_archived_candidate_provider_archive(_candidate(), pins, run, artifact, changed_file).is_err() is true
   - Expected: check_archived_candidate_attempt_archive(_candidate(), pins, run, artifact, FIXTURE_ZIP_SUMMARY_SHA, summary_bytes, changed_file).is_err() is true
   - Expected: changed_file.close() is true
   - Expected: file_remove(path) is true
   - Expected: dir_remove(root, false) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 40 lines folded for reproduction.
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
step("Bind the same retained bytes to the independent producer attempt evidence")
val summary = _attempt_summary().replace(ARCHIVE, FIXTURE_ARCHIVE_SHA)
val summary_bytes = text_to_bytes_linear(summary)
expect(check_archived_candidate_attempt_archive(_candidate(), pins, run, artifact, FIXTURE_ZIP_SUMMARY_SHA, summary_bytes, file).is_ok()).to_equal(true)
expect(file.position).to_equal(4u64)
expect(check_archived_candidate_attempt_archive(_candidate(), pins, run, artifact, EVIDENCE, summary_bytes, file).is_err()).to_equal(true)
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
expect(check_archived_candidate_attempt_archive(_candidate(), pins, run, artifact, FIXTURE_ZIP_SUMMARY_SHA, summary_bytes, changed_file).is_err()).to_equal(true)
expect(changed_file.close()).to_equal(true)
expect(file_remove(path)).to_equal(true)
expect(dir_remove(root, false)).to_equal(true)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 10 |
| Active scenarios | 10 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


## Related Documentation

- **Requirements:** `doc/05_design/infra/archived_candidate_preflight.md`
- **Plan:** `doc/03_plan/agent_tasks/simple_registry_package_distribution.md`
- **Design:** `doc/05_design/infra/archived_candidate_preflight.md`


</details>
