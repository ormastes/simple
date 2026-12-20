# windows_package_artifacts_spec

> Check exact manifest ordering, sidecar identities and compatibility against

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 7 | 7 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# windows_package_artifacts_spec

Check exact manifest ordering, sidecar identities and compatibility against

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Requirements | doc/02_requirements/feature/release_process_hardening.md |
| Plan | doc/03_plan/sys_test/release_process_hardening.md |
| Design | doc/05_design/infra/windows_rc1_package_preflight_v1.md |
| Source | `test/01_unit/app/release/windows_package_artifacts_spec.spl` |
| Updated | 2026-12-03 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose

Check exact manifest ordering, sidecar identities and compatibility against
synthetic bytes. These unit fixtures do not grant release admission or native
runtime qualification; the physical integration SSpec covers persisted state.

**Requirements:** doc/02_requirements/feature/release_process_hardening.md
**Plan:** doc/03_plan/sys_test/release_process_hardening.md
**Design:** doc/05_design/infra/windows_rc1_package_preflight_v1.md

## Scenarios

### Windows RC1 additive package evidence profile

#### preserves six legacy roles and requires exactly eight package roles without a circular qualification hash

- Preserve legacy checksum roles and explicitly append the two separately admitted receipt names
   - Expected: windows_rc1_artifact_names().len() equals `6`
   - Expected: windows_rc1_package_artifact_names().len() equals `8`
   - Expected: windows_rc1_package_artifact_names() does not contain `qualification.json`
   - Expected: windows_rc1_staged_promotion_names() equals `windows_rc1_package_artifact_names() + ["artifacts.sha256", "qualification.js... (full value in folded executable source)`
   - Expected: windows_rc1_staged_promotion_names().len() equals `10`
- Validate the eight-record manifest without adding either receipt to its digest cycle
   - Expected: check_windows_rc1_package_checksum_records(package_test_checksums(), package_test_digests()).valid is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Preserve legacy checksum roles and explicitly append the two separately admitted receipt names")
expect(windows_rc1_artifact_names().len()).to_equal(6)
expect(windows_rc1_package_artifact_names().len()).to_equal(8)
expect(windows_rc1_package_artifact_names().contains("qualification.json")).to_equal(false)
expect(windows_rc1_staged_promotion_names()).to_equal(windows_rc1_package_artifact_names() + ["artifacts.sha256", "qualification.json"])
expect(windows_rc1_staged_promotion_names().len()).to_equal(10)
step("Validate the eight-record manifest without adding either receipt to its digest cycle")
expect(check_windows_rc1_package_checksum_records(package_test_checksums(), package_test_digests()).valid).to_equal(true)
```

</details>

#### rejects incomplete, appended, CRLF-normalized or stale package checksum evidence

- Refuse each altered ordered checksum record against the same expected bytes
   - Expected: check_windows_rc1_package_checksum_records(package_test_checksums(), []).valid is false
   - Expected: check_windows_rc1_package_checksum_records(package_test_checksums() + "extra\n", package_test_digests()).valid is false
   - Expected: check_windows_rc1_package_checksum_records(package_test_checksums().replace("\n", "\r\n"), package_test_digests()).valid is false
   - Expected: check_windows_rc1_package_checksum_records(package_test_checksums(), changed).valid is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Refuse each altered ordered checksum record against the same expected bytes")
expect(check_windows_rc1_package_checksum_records(package_test_checksums(), []).valid).to_equal(false)
expect(check_windows_rc1_package_checksum_records(package_test_checksums() + "extra\n", package_test_digests()).valid).to_equal(false)
expect(check_windows_rc1_package_checksum_records(package_test_checksums().replace("\n", "\r\n"), package_test_digests()).valid).to_equal(false)
var changed = package_test_digests()
changed[6] = "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb"
expect(check_windows_rc1_package_checksum_records(package_test_checksums(), changed).valid).to_equal(false)
```

</details>

#### binds the exact Windows Phase4 compiler ABI and archive bytes

- Hash the canonical fixture sidecar and check all selected compatibility dimensions
   - Expected: package_test_binding(data, digest) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Hash the canonical fixture sidecar and check all selected compatibility dimensions")
val data = package_test_sidecar("x86_64-pc-windows-msvc", 4, 7, 3, PACKAGE_TEST_DIGEST, 256)
val digest = match package_bytes_sha256(data):
    case Ok(value): value
    case Err(reason): reason
expect(package_test_binding(data, digest)).to_equal(true)
```

</details>

#### rejects wrong host, phase, compiler ABI, package epoch, digest and length

- Enumerate independently changed sidecar dimensions and refuse each mismatch
   - Expected: package_test_binding(data, digest) is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Enumerate independently changed sidecar dimensions and refuse each mismatch")
for data in [package_test_sidecar("x86_64-unknown-linux-gnu", 4, 7, 3, PACKAGE_TEST_DIGEST, 256),
        package_test_sidecar("x86_64-pc-windows-msvc", 3, 7, 3, PACKAGE_TEST_DIGEST, 256),
        package_test_sidecar("x86_64-pc-windows-msvc", 4, 8, 3, PACKAGE_TEST_DIGEST, 256),
        package_test_sidecar("x86_64-pc-windows-msvc", 4, 7, 4, PACKAGE_TEST_DIGEST, 256),
        package_test_sidecar("x86_64-pc-windows-msvc", 4, 7, 3, "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb", 256),
        package_test_sidecar("x86_64-pc-windows-msvc", 4, 7, 3, PACKAGE_TEST_DIGEST, 257)]:
    val digest = match package_bytes_sha256(data):
        case Ok(value): value
        case Err(reason): reason
    expect(package_test_binding(data, digest)).to_equal(false)
```

</details>

#### hashes the actual persisted sidecar bytes including its chosen trailing newline

- Compare old and current digest after appending one byte
   - Expected: package_test_binding(data, original) is false
   - Expected: package_test_binding(data, persisted) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Compare old and current digest after appending one byte")
var data = package_test_sidecar("x86_64-pc-windows-msvc", 4, 7, 3, PACKAGE_TEST_DIGEST, 256)
val original = match package_bytes_sha256(data):
    case Ok(value): value
    case Err(reason): reason
data.push(10u8)
expect(package_test_binding(data, original)).to_equal(false)
val persisted = match package_bytes_sha256(data):
    case Ok(value): value
    case Err(reason): reason
expect(package_test_binding(data, persisted)).to_equal(true)
```

</details>

#### rejects another package identity even when its supplied sidecar digest is internally consistent

- Rehash the alternate identity and refuse its binding to the official compiler
   - Expected: package_test_binding(changed, digest) is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Rehash the alternate identity and refuse its binding to the official compiler")
val original = package_test_sidecar("x86_64-pc-windows-msvc", 4, 7, 3, PACKAGE_TEST_DIGEST, 256)
val source = match validated_utf8_bytes_to_text_linear(original):
    case Ok(value): value
    case Err(reason): reason
val changed = text_to_bytes_linear(source.replace("@simple/compiler", "@other/compiler"))
val digest = match package_bytes_sha256(changed):
    case Ok(value): value
    case Err(reason): reason
expect(package_test_binding(changed, digest)).to_equal(false)
```

</details>

#### rejects other release versions and hosts before consulting persisted authority

- Reject wrong release or target before retaining any physical files
   - Expected: check_windows_rc1_packaged_local_artifacts("missing", "1.0.0-rc.2", 1, "", "x86_64-pc-windows-msvc", "missing").valid is false
   - Expected: check_windows_rc1_packaged_local_artifacts("missing", "1.0.0-rc.1", 1, "", "x86_64-unknown-linux-gnu", "missing").valid is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Reject wrong release or target before retaining any physical files")
expect(check_windows_rc1_packaged_local_artifacts("missing", "1.0.0-rc.2", 1, "", "x86_64-pc-windows-msvc", "missing").valid).to_equal(false)
expect(check_windows_rc1_packaged_local_artifacts("missing", "1.0.0-rc.1", 1, "", "x86_64-unknown-linux-gnu", "missing").valid).to_equal(false)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 7 |
| Active scenarios | 7 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


## Related Documentation

- **Requirements:** `doc/02_requirements/feature/release_process_hardening.md`
- **Plan:** `doc/03_plan/sys_test/release_process_hardening.md`
- **Design:** `doc/05_design/infra/windows_rc1_package_preflight_v1.md`


</details>
