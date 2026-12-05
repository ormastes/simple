# native_build_warm_collection_profile_spec

> Executable spec of the collection-profile identity that the native-build warm

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 1 | 1 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# native_build_warm_collection_profile_spec

Executable spec of the collection-profile identity that the native-build warm

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Source | `test/01_unit/app/cli/native_build_warm_collection_profile_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Executable spec of the collection-profile identity that the native-build warm
receipt carries. Owners are the maintainers of
`src/app/cli/native_build_collection_profile_digest.spl`; readers are build and
cache authors who need to know that a warm receipt cannot be reused after the
`.sprof` feedback file changes, even when its path stays the same.
## Operator workflow
Run: bin/simple test test/01_unit/app/cli/native_build_warm_collection_profile_spec.spl
The scenario writes a temporary `.sprof` file under the platform temp directory,
digests it through `--collection-profile <path>` and the equals spelling,
rewrites the bytes, digests again, and deletes the file.
## Compatibility and limitations
The spec is tagged in-development: it tracks the merge fallout recorded in the
linked bug report and is skipped in whole-suite runs. It pins only the digest
function, not the warm-receipt store that consumes it. The digest is a
SHA-256 hex string, so its text length is fixed.
## Verification guidance and troubleshooting
A failure means a missing profile is treated as present, an option without a
path is accepted, two different byte contents map to one identity, or a deleted
profile still yields a digest. Check the digest helper before the receipt code.

## Scenarios

### native-build warm receipt collection profile identity

#### rejects a missing profile and changes identity when bytes change at one path

- Digest a build with no profile option and then with a profile option that has no path
   - Expected: absent[1] equals ``
- Write a first profile file and digest it through the separated option form
   - Expected: first[1].len() equals `64)  # oracle: SHA-256 hex digest is 64 characters`
- Overwrite the same path with different bytes and digest through the equals option form
   - Expected: second[1].len() equals `64)  # oracle: SHA-256 hex digest is 64 characters`
- Check the identity changed, then delete the file and require the digest to fail


<details>
<summary>Executable SSpec</summary>

Runnable source: 24 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-004
step("Digest a build with no profile option and then with a profile option that has no path")
val absent = native_build_warm_collection_profile_digest(["--entry=probe.spl"])
expect(absent[0]).to_be(true)
expect(absent[1]).to_equal("")
expect(native_build_warm_collection_profile_digest(["--collection-profile"])[0]).to_be(false)
step("Write a first profile file and digest it through the separated option form")
val path = get_temp_dir() + "/simple_warm_collection_{rt_getpid()}_{time_now_unix_micros()}.sprof"
expect(file_write(path, "first profile bytes")).to_be(true)
val first = native_build_warm_collection_profile_digest([
    "--collection-profile", path])
expect(first[0]).to_be(true)
expect(first[1].len()).to_equal(64)  # oracle: SHA-256 hex digest is 64 characters
step("Overwrite the same path with different bytes and digest through the equals option form")
expect(file_write(path, "different profile bytes")).to_be(true)
val second = native_build_warm_collection_profile_digest([
    "--collection-profile=" + path])
expect(second[0]).to_be(true)
expect(second[1].len()).to_equal(64)  # oracle: SHA-256 hex digest is 64 characters
step("Check the identity changed, then delete the file and require the digest to fail")
expect(second[1] == first[1]).to_be(false)
expect(file_delete(path)).to_be(true)
expect(native_build_warm_collection_profile_digest([
    "--collection-profile=" + path])[0]).to_be(false)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 1 |
| Active scenarios | 1 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-PSC-004`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `ef465f5f146e464b33a633f86a94c49511968c8848de0ecc791acf684f200f0d`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `ef465f5f146e464b33a633f86a94c49511968c8848de0ecc791acf684f200f0d`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `ef465f5f146e464b33a633f86a94c49511968c8848de0ecc791acf684f200f0d`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **96/100**; effective score: **96/100**; blockers: **0**.

SSpec documentization score: 96/100
source: 01_unit/app/cli/native_build_warm_collection_profile_spec.spl
mirror: doc/06_spec/01_unit/app/cli/native_build_warm_collection_profile_spec.md (current)
findings: 2 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=90 coverage=100 maintainability=80
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
01_unit/app/cli/native_build_warm_collection_profile_spec.spl:40:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'rejects a missing profile and changes identity when bytes change at one path' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
doc/06_spec/01_unit/app/cli/native_build_warm_collection_profile_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions, evidence
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
