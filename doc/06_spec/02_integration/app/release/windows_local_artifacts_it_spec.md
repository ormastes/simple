# windows_local_artifacts_it_spec

> The synthetic compiler bytes and release receipts are fixtures. Admission, archive validation and independently staged promotion observations are checked without uploading, signing or changing a release.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 6 | 6 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# windows_local_artifacts_it_spec

The synthetic compiler bytes and release receipts are fixtures. Admission, archive validation and independently staged promotion observations are checked without uploading, signing or changing a release.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Requirements | doc/02_requirements/feature/release_process_hardening.md |
| Plan | doc/03_plan/sys_test/release_process_hardening.md |
| Design | doc/05_design/infra/archived_candidate_preflight.md |
| Research | doc/01_research/local/release_process_hardening.md |
| Source | `test/02_integration/app/release/windows_local_artifacts_it_spec.spl` |
| Updated | 2026-12-03 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

The synthetic compiler bytes and release receipts are fixtures. Admission,
archive validation and independently staged promotion observations are checked
without uploading, signing or changing a release.

## Examples

On the admitted source-matched FullCLI, execute this focused SSpec with
`--mode=interpreter --assert-ran`. Scenario results must be recorded
separately from the generated manual.

**Requirements:** doc/02_requirements/feature/release_process_hardening.md
**Plan:** doc/03_plan/sys_test/release_process_hardening.md
**Design:** doc/05_design/infra/archived_candidate_preflight.md
**Research:** doc/01_research/local/release_process_hardening.md

## Scenarios

### Windows RC1 archived candidate preflight

#### requires exact retained ZIP bytes, durable admission, and the selected package files

- Accept the selected ZIP and package inventory through the persisted candidate admission
- Reject same-length ZIP changes while the pinned evidence is unchanged
   - Expected: changed.len() equals `zip.len()`
   - Expected: file_write_bytes(zip_path, changed) is true
   - Expected: file_write_bytes(zip_path, zip) is true
- Reject changed extracted files while the approved transport stays unchanged
   - Expected: file_atomic_write(artifacts + "/simple.exe", "changed executable evidence\n") is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 40 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val (root, artifacts, session, candidate) = fixture()
fixture_packaged_artifacts(candidate, artifacts)
val archive_root = root + "/build/archive-fixture"
expect(dir_create_all(archive_root)).to_equal(true)
val zip_path = archive_root + "/candidate.zip"
val zip = fixture_candidate_zip(artifacts, None)
expect(file_write_bytes(zip_path, zip)).to_equal(true)
val zip_digest = package_bytes_sha256(zip).unwrap()
val approved = ArchivedCandidateIdentity(repository: "ormastes/simple",
    workflow: ".github/workflows/windows-candidate.yml", run_id: "42", run_attempt: "2", artifact_id: "7",
    artifact_name: "candidate-1.0.0-rc.1-a001-" + candidate.commit_sha, candidate_ref: candidate.candidate_ref,
    commit_sha: candidate.commit_sha, archive_sha256: zip_digest, archive_bytes: zip.len() as u64)
val admission = fixture_admission(candidate, artifacts)
val acquisition = ArchivedCandidateAcquisition(observation: approved, conclusion: "success",
    target: "x86_64-pc-windows-msvc", extracted_archive_sha256: zip_digest,
    artifact_manifest_sha256: admission.artifact_manifest_sha256, qualification_sha256: admission.qualification_receipt_sha256)
expect(register_release_session(root, session).valid).to_equal(true)
val created = create_candidate_plan(root, session, candidate)
expect(created.valid).to_equal(true)
val before = load_candidate_status(root, candidate.version, candidate.attempt)
expect(preflight_error(preflight_archived_windows_candidate(root, candidate.version, candidate.attempt, before.state_digest,
    archive_root, artifacts, approved, acquisition))).to_contain("no persisted release admission")
val recorded = record_candidate_admission(root, session, created.state_sha256, admission)
expect(recorded.valid).to_equal(true)
expect(preflight_error(preflight_archived_windows_candidate(root, candidate.version, candidate.attempt, before.state_digest,
    archive_root, artifacts, approved, acquisition))).to_contain("stale")
step("Accept the selected ZIP and package inventory through the persisted candidate admission")
expect(preflight_error(preflight_archived_windows_candidate(root, candidate.version, candidate.attempt, recorded.state_digest,
    archive_root, artifacts, approved, acquisition))).to_equal("")
step("Reject same-length ZIP changes while the pinned evidence is unchanged")
val changed = fixture_candidate_zip(artifacts, Some(text_to_bytes_linear("Isolated fixture simple.exe\n")))
expect(changed.len()).to_equal(zip.len())
expect(file_write_bytes(zip_path, changed)).to_equal(true)
expect(preflight_error(preflight_archived_windows_candidate(root, candidate.version, candidate.attempt, recorded.state_digest,
    archive_root, artifacts, approved, acquisition))).to_contain("differs from the approved archive digest")
expect(file_write_bytes(zip_path, zip)).to_equal(true)
step("Reject changed extracted files while the approved transport stays unchanged")
expect(file_atomic_write(artifacts + "/simple.exe", "changed executable evidence\n")).to_equal(true)
expect(preflight_error(preflight_archived_windows_candidate(root, candidate.version, candidate.attempt, recorded.state_digest,
    archive_root, artifacts, approved, acquisition))).to_contain("checksum records are stale")
```

</details>

### Windows RC1 physical artifacts and persisted authority

#### selects an exact admitted package inventory and verifies separately staged promotion bytes

- Require persisted admission before observing a promotion inventory
   - Expected: recorded.valid is true
- Bind all eight ordered artifacts and the two separately admitted receipt digests
   - Expected: plan.state_digest equals `recorded.state_digest`
   - Expected: plan.candidate_identity equals `candidate_identity(candidate)`
   - Expected: plan.commit_sha equals `candidate.commit_sha`
   - Expected: plan.artifact_manifest_sha256 equals `admission.artifact_manifest_sha256`
   - Expected: plan.qualification_sha256 equals `admission.qualification_receipt_sha256`
   - Expected: plan.artifact_names equals `windows_rc1_package_artifact_names()`
   - Expected: plan.artifact_sha256.len() equals `8`
   - Expected: plan.artifact_sha256[index] equals `file_hash_sha256(artifacts + "/" + plan.artifact_names[index]).unwrap()`
   - Expected: plan.package_length equals `file_read_under_root_bytes(artifacts, WINDOWS_RC1_PACKAGE_NAME, 65536).unwrap... (full value in folded executable source)`
   - Expected: dir_create_all(staging_dir) is true
   - Expected: file_write_bytes(staging_dir + "/" + name, file_read_under_root_bytes(artifacts, name, 65536).unwrap()) is true
- Recheck the independently staged bytes against the exact same persisted authority
- Open only selected retained bytes including the two independently admitted receipts
   - Expected: windows_rc1_staged_promotion_names() equals `plan.artifact_names + ["artifacts.sha256", "qualification.json"]`
   - Expected: file_write_bytes(staging_dir + "/unselected.txt", text_to_bytes_linear("unselected")) is true
   - Expected: owner.size equals `original.len() as u64`
   - Expected: retained_file_read_exact_at(owner, 0u64, original.len()).unwrap() equals `original`
   - Expected: retained_file_identity_unchanged(owner).unwrap() is true
   - Expected: owner.close() is true
- Run the read-only protected release command with distinct session and artifact targets
   - Expected: run_release(command) equals `1`
   - Expected: run_release(command + [artifact_target, "--target=x86_64-pc-windows-msvc"]) equals `1`
   - Expected: run_release(command + [artifact_target, artifact_target]) equals `1`
   - Expected: run_release(command + [artifact_target]) equals `0`
- Retain the complete ordered inventory simultaneously and verify the exact bytes before handoff
   - Expected: batch.names equals `windows_rc1_staged_promotion_names()`
   - Expected: batch.owners.len() equals `10`
   - Expected: retained_file_read_exact_at(batch.owners[index], 0u64, bytes.len()).unwrap() equals `bytes`
   - Expected: verify_windows_rc1_retained_batch(root, candidate.version, candidate.attempt, recorded.state_digest, plan, batch).is_ok() is true
   - Expected: verify_windows_rc1_retained_batch(root, candidate.version, candidate.attempt, pending.state_digest, plan, batch).is_err() is true
   - Expected: batch.close() is true
   - Expected: batch.close() is false
   - Expected: verify_windows_rc1_retained_batch(root, candidate.version, candidate.attempt, recorded.state_digest, plan, batch).is_err() is true
- Reject a same-size staged artifact substitution without changing the selected source
   - Expected: substituted.len() equals `selected.len()`
   - Expected: file_write_bytes(staging_dir + "/simple.exe", substituted) is true
   - Expected: run_release(command + [artifact_target]) equals `1`
   - Expected: file_read_under_root_bytes(artifacts, "simple.exe", 65536).unwrap() equals `selected`


<details>
<summary>Executable SSpec</summary>

Runnable source: 94 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val (root, artifacts, session, candidate) = fixture()
fixture_packaged_artifacts(candidate, artifacts)
expect(register_release_session(root, session).valid).to_equal(true)
val created = create_candidate_plan(root, session, candidate)
expect(created.valid).to_equal(true)
val pending = load_candidate_status(root, candidate.version, candidate.attempt)
step("Require persisted admission before observing a promotion inventory")
expect(plan_windows_rc1_packaged_artifact_promotion(root, candidate.version, candidate.attempt, pending.state_digest,
    "x86_64-pc-windows-msvc", artifacts).is_err()).to_equal(true)
val admission = fixture_admission(candidate, artifacts)
val recorded = record_candidate_admission(root, session, created.state_sha256, admission)
expect(recorded.valid).to_equal(true)
val plan = plan_windows_rc1_packaged_artifact_promotion(root, candidate.version, candidate.attempt, recorded.state_digest,
    "x86_64-pc-windows-msvc", artifacts).unwrap()
step("Bind all eight ordered artifacts and the two separately admitted receipt digests")
expect(plan.state_digest).to_equal(recorded.state_digest)
expect(plan.candidate_identity).to_equal(candidate_identity(candidate))
expect(plan.commit_sha).to_equal(candidate.commit_sha)
expect(plan.artifact_manifest_sha256).to_equal(admission.artifact_manifest_sha256)
expect(plan.qualification_sha256).to_equal(admission.qualification_receipt_sha256)
expect(plan.artifact_names).to_equal(windows_rc1_package_artifact_names())
expect(plan.artifact_sha256.len()).to_equal(8)
for index in 0..plan.artifact_names.len():
    expect(plan.artifact_sha256[index]).to_equal(file_hash_sha256(artifacts + "/" + plan.artifact_names[index]).unwrap())
expect(plan.package_length).to_equal(file_read_under_root_bytes(artifacts, WINDOWS_RC1_PACKAGE_NAME, 65536).unwrap().len())
val staging_dir = root + "/build/independent-promotion-fixture"
expect(dir_create_all(staging_dir)).to_equal(true)
for name in plan.artifact_names + ["artifacts.sha256", "qualification.json"]:
    expect(file_write_bytes(staging_dir + "/" + name, file_read_under_root_bytes(artifacts, name, 65536).unwrap())).to_equal(true)
step("Recheck the independently staged bytes against the exact same persisted authority")
expect(preflight_error(verify_windows_rc1_staged_promotion(root, candidate.version, candidate.attempt, recorded.state_digest,
    "x86_64-pc-windows-msvc", staging_dir, plan))).to_equal("")
expect(preflight_error(verify_windows_rc1_staged_promotion(root, candidate.version, candidate.attempt, pending.state_digest,
    "x86_64-pc-windows-msvc", staging_dir, plan))).to_contain("stale")
val incomplete = WindowsRc1PromotionEvidence(candidate_identity: plan.candidate_identity, state_digest: plan.state_digest,
    commit_sha: plan.commit_sha, artifact_manifest_sha256: plan.artifact_manifest_sha256, qualification_sha256: plan.qualification_sha256,
    artifact_names: plan.artifact_names, artifact_sha256: [], package_length: plan.package_length)
expect(preflight_error(verify_windows_rc1_staged_promotion(root, candidate.version, candidate.attempt, recorded.state_digest,
    "x86_64-pc-windows-msvc", staging_dir, incomplete))).to_contain("inventory is incomplete")
step("Open only selected retained bytes including the two independently admitted receipts")
expect(windows_rc1_staged_promotion_names()).to_equal(plan.artifact_names + ["artifacts.sha256", "qualification.json"])
expect(file_write_bytes(staging_dir + "/unselected.txt", text_to_bytes_linear("unselected"))).to_equal(true)
expect(open_verified_windows_rc1_staged_artifact(root, candidate.version, candidate.attempt, recorded.state_digest,
    "x86_64-pc-windows-msvc", staging_dir, plan, "unselected.txt").is_err()).to_equal(true)
expect(open_verified_windows_rc1_staged_artifact(root, candidate.version, candidate.attempt, pending.state_digest,
    "x86_64-pc-windows-msvc", staging_dir, plan, "simple.exe").is_err()).to_equal(true)
for name in [WINDOWS_RC1_PACKAGE_NAME, "artifacts.sha256", "qualification.json"]:
    var owner = open_verified_windows_rc1_staged_artifact(root, candidate.version, candidate.attempt, recorded.state_digest,
        "x86_64-pc-windows-msvc", staging_dir, plan, name).unwrap()
    val original = file_read_under_root_bytes(artifacts, name, 65536).unwrap()
    expect(owner.size).to_equal(original.len() as u64)
    expect(retained_file_read_exact_at(owner, 0u64, original.len()).unwrap()).to_equal(original)
    expect(retained_file_identity_unchanged(owner).unwrap()).to_equal(true)
    expect(owner.close()).to_equal(true)
step("Run the read-only protected release command with distinct session and artifact targets")
val command = ["windows-local-check", "--root=" + root, "--session=" + session.session_id,
    "--workspace=" + session.workspace_path, "--main-workspace=" + session.main_workspace_path,
    "--branch=" + session.work_branch, "--target=" + session.target_ref, "--base-sha=" + session.base_sha,
    "--target-sha=" + session.expected_target_sha, "--policy-sha256=" + session.policy_sha256,
    "--version=" + candidate.version, "--attempt=" + candidate.attempt.to_text(),
    "--state-digest=" + recorded.state_digest, "--artifact-dir=" + staging_dir, "--artifact-profile=canonical-spk-v1"]
val artifact_target = "--artifact-target=x86_64-pc-windows-msvc"
expect(run_release(command)).to_equal(1)
expect(run_release(command + [artifact_target, "--target=x86_64-pc-windows-msvc"])).to_equal(1)
expect(run_release(command + [artifact_target, artifact_target])).to_equal(1)
expect(run_release(command + [artifact_target])).to_equal(0)
expect(check_windows_rc1_packaged_local_artifacts(root, candidate.version, candidate.attempt, recorded.state_digest,
    "x86_64-pc-windows-msvc", staging_dir).valid).to_equal(true)
step("Retain the complete ordered inventory simultaneously and verify the exact bytes before handoff")
var batch = open_verified_windows_rc1_staged_batch(root, candidate.version, candidate.attempt, recorded.state_digest,
    "x86_64-pc-windows-msvc", staging_dir, plan).unwrap()
expect(batch.names).to_equal(windows_rc1_staged_promotion_names())
expect(batch.owners.len()).to_equal(10)
for index in 0..batch.names.len():
    val bytes = file_read_under_root_bytes(artifacts, batch.names[index], 65536).unwrap()
    expect(retained_file_read_exact_at(batch.owners[index], 0u64, bytes.len()).unwrap()).to_equal(bytes)
expect(verify_windows_rc1_retained_batch(root, candidate.version, candidate.attempt, recorded.state_digest, plan, batch).is_ok()).to_equal(true)
expect(verify_windows_rc1_retained_batch(root, candidate.version, candidate.attempt, pending.state_digest, plan, batch).is_err()).to_equal(true)
expect(batch.close()).to_equal(true)
expect(batch.close()).to_equal(false)
expect(verify_windows_rc1_retained_batch(root, candidate.version, candidate.attempt, recorded.state_digest, plan, batch).is_err()).to_equal(true)
step("Reject a same-size staged artifact substitution without changing the selected source")
val selected = file_read_under_root_bytes(artifacts, "simple.exe", 65536).unwrap()
val substituted = text_to_bytes_linear("Isolated fixture simple.exe\n")
expect(substituted.len()).to_equal(selected.len())
expect(file_write_bytes(staging_dir + "/simple.exe", substituted)).to_equal(true)
expect(preflight_error(verify_windows_rc1_staged_promotion(root, candidate.version, candidate.attempt, recorded.state_digest,
    "x86_64-pc-windows-msvc", staging_dir, plan))).to_contain("checksum records are stale")
expect(open_verified_windows_rc1_staged_artifact(root, candidate.version, candidate.attempt, recorded.state_digest,
    "x86_64-pc-windows-msvc", staging_dir, plan, "simple.exe").is_err()).to_equal(true)
expect(open_verified_windows_rc1_staged_batch(root, candidate.version, candidate.attempt, recorded.state_digest,
    "x86_64-pc-windows-msvc", staging_dir, plan).is_err()).to_equal(true)
expect(run_release(command + [artifact_target])).to_equal(1)
expect(file_read_under_root_bytes(artifacts, "simple.exe", 65536).unwrap()).to_equal(selected)
```

</details>

#### rejects unadmitted and stale state, then validates exact physical files and rejects a missing file

- A stale pre-admission state digest cannot select the admitted files
- The real persisted state and physical checksums select the exact fixture
   - Expected: check_windows_rc1_local_artifacts(root, candidate.version, candidate.attempt, admitted.state_digest, "x86_64-pc-windows-msvc", artifacts).valid is true
   - Expected: file_remove(artifacts + "/simple.exe") is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val (root, artifacts, session, candidate) = fixture()
expect(register_release_session(root, session).valid).to_equal(true)
val created = create_candidate_plan(root, session, candidate)
expect(created.valid).to_equal(true)
val pending = load_candidate_status(root, candidate.version, candidate.attempt)
expect(check_windows_rc1_local_artifacts(root, candidate.version, candidate.attempt, pending.state_digest, "x86_64-pc-windows-msvc", artifacts).reason).to_contain("no persisted release admission")
expect(record_candidate_admission(root, session, created.state_sha256, fixture_admission(candidate, artifacts)).valid).to_equal(true)
val admitted = load_candidate_status(root, candidate.version, candidate.attempt)
step("A stale pre-admission state digest cannot select the admitted files")
expect(check_windows_rc1_local_artifacts(root, candidate.version, candidate.attempt, pending.state_digest, "x86_64-pc-windows-msvc", artifacts).reason).to_contain("stale")
step("The real persisted state and physical checksums select the exact fixture")
expect(check_windows_rc1_local_artifacts(root, candidate.version, candidate.attempt, admitted.state_digest, "x86_64-pc-windows-msvc", artifacts).valid).to_equal(true)
expect(file_remove(artifacts + "/simple.exe")).to_equal(true)
expect(check_windows_rc1_local_artifacts(root, candidate.version, candidate.attempt, admitted.state_digest, "x86_64-pc-windows-msvc", artifacts).reason).to_contain("required artifact is absent")
```

</details>

#### rejects changed physical bytes even while admission and manifest are unchanged

<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val (root, artifacts, session, candidate) = fixture()
expect(register_release_session(root, session).valid).to_equal(true)
val created = create_candidate_plan(root, session, candidate)
expect(created.valid).to_equal(true)
expect(record_candidate_admission(root, session, created.state_sha256, fixture_admission(candidate, artifacts)).valid).to_equal(true)
val admitted = load_candidate_status(root, candidate.version, candidate.attempt)
expect(file_atomic_write(artifacts + "/simple.exe", "mutated fixture bytes\n")).to_equal(true)
expect(check_windows_rc1_local_artifacts(root, candidate.version, candidate.attempt, admitted.state_digest, "x86_64-pc-windows-msvc", artifacts).reason).to_contain("checksum records are stale")
```

</details>

#### cannot replace canonical support policy with a private profile

<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val (root, artifacts, session, candidate) = fixture()
expect(register_release_session(root, session).valid).to_equal(true)
val created = create_candidate_plan(root, session, candidate)
expect(created.valid).to_equal(true)
expect(record_candidate_admission(root, session, created.state_sha256, fixture_admission(candidate, artifacts)).valid).to_equal(true)
val admitted = load_candidate_status(root, candidate.version, candidate.attempt)
expect(dir_create_all(root + "/release/profiles")).to_equal(true)
expect(file_atomic_write(root + "/release/profiles/windows-rc1.sdn", support_fixture())).to_equal(true)
expect(file_atomic_write(root + "/release/support.sdn", support_fixture() + "# changed canonical policy\n")).to_equal(true)
expect(check_windows_rc1_local_artifacts(root, candidate.version, candidate.attempt, admitted.state_digest, "x86_64-pc-windows-msvc", artifacts).reason).to_contain("support policy differs")
```

</details>

#### rejects a changed separately bound qualification receipt

<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val (root, artifacts, session, candidate) = fixture()
expect(register_release_session(root, session).valid).to_equal(true)
val created = create_candidate_plan(root, session, candidate)
expect(created.valid).to_equal(true)
expect(record_candidate_admission(root, session, created.state_sha256, fixture_admission(candidate, artifacts)).valid).to_equal(true)
val admitted = load_candidate_status(root, candidate.version, candidate.attempt)
expect(file_atomic_write(artifacts + "/qualification.json", "changed qualification fixture\n")).to_equal(true)
expect(check_windows_rc1_local_artifacts(root, candidate.version, candidate.attempt, admitted.state_digest, "x86_64-pc-windows-msvc", artifacts).reason).to_contain("qualification receipt differs")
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

- **Requirements:** `doc/02_requirements/feature/release_process_hardening.md`
- **Plan:** `doc/03_plan/sys_test/release_process_hardening.md`
- **Design:** `doc/05_design/infra/archived_candidate_preflight.md`
- **Research:** `doc/01_research/local/release_process_hardening.md`


</details>
