# windows_local_artifacts_it_spec

> Physical artifact validation through isolated persisted candidate authority.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 5 | 5 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# windows_local_artifacts_it_spec

Physical artifact validation through isolated persisted candidate authority.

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
| Updated | 2026-12-01 |
| Generator | `simple spipe-docgen` (Simple) |

Physical artifact validation through isolated persisted candidate authority.

The synthetic compiler bytes and release receipts are fixtures.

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
| Total scenarios | 5 |
| Active scenarios | 5 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


## Related Documentation

- **Requirements:** `doc/02_requirements/feature/release_process_hardening.md`
- **Plan:** `doc/03_plan/sys_test/release_process_hardening.md`
- **Design:** `doc/05_design/infra/archived_candidate_preflight.md`
- **Research:** `doc/01_research/local/release_process_hardening.md`


</details>
