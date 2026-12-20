# native_collection_profile_snapshot_spec

> Executable spec of snapshot admission for native collection profiles. Owners

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 1 | 1 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# native_collection_profile_snapshot_spec

Executable spec of snapshot admission for native collection profiles. Owners

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Source | `test/01_unit/app/io/_CliCompile/native_collection_profile_snapshot_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Executable spec of snapshot admission for native collection profiles. Owners
are the maintainers of `src/app/io/_CliCompile/native_collection_profile.spl`;
readers are native-build authors who must be sure that the profile body used to
select container representations is the exact body whose digest keys the native
cache.
## Operator workflow
Run: bin/simple test test/01_unit/app/io/_CliCompile/native_collection_profile_snapshot_spec.spl
The helper `snapshot_profile_body` serializes one `.sprof` collection sample for
the site `ast://module/hot#stable` on `x86_64-v3`; the scenario hashes it with
`sha256_text` and passes body, digest, module, workload and target to
`native_collection_profile_select_from_body`.
## Compatibility and limitations
The spec is tagged in-development: it tracks the merge fallout in the linked bug
report and is skipped in whole-suite runs. It covers the in-memory selection
function only; reading the file from disk is covered elsewhere.
## Verification guidance and troubleshooting
A failure means a profile body was admitted under a digest that does not
describe it, so the native cache could serve objects built from different
feedback, or a sample for another target was selected. Compare the digest
mismatch message first.

## Scenarios

### native collection profile snapshot admission

#### binds selected feedback to the digest used by the native cache

- Serialize two profile bodies that differ only in the measured size and hash the first one
- Select the sample from the first body under its own digest
   - Expected: selected.len() equals `1)  # oracle: the body holds exactly one collection sample for the requested ... (full value in folded executable source)`
   - Expected: selected[0].size_p95 equals `8)  # oracle: snapshot_profile_body(8) serialized size_p95 = 8`
- Offer the changed body under the first digest and require a cache-identity mismatch
- Offer the first body for a different target and require an error


<details>
<summary>Executable SSpec</summary>

Runnable source: 26 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-004
step("Serialize two profile bodies that differ only in the measured size and hash the first one")
val first = snapshot_profile_body(8)
val changed = snapshot_profile_body(64)
val first_digest = sha256_text(first)
step("Select the sample from the first body under its own digest")
val selected = native_collection_profile_select_from_body(
    first, first_digest, "module-hash", "lookup-workload", "x86_64-v3"
).unwrap()
expect(selected.len()).to_equal(1)  # oracle: the body holds exactly one collection sample for the requested site
expect(selected[0].size_p95).to_equal(8)  # oracle: snapshot_profile_body(8) serialized size_p95 = 8

step("Offer the changed body under the first digest and require a cache-identity mismatch")
val stale = native_collection_profile_select_from_body(
    changed, first_digest, "module-hash", "lookup-workload", "x86_64-v3"
)
expect(stale.is_err()).to_be(true)
match stale:
    case Err(reason): expect(reason).to_contain("does not match the native cache identity")
    case Ok(_): panic("changed profile body was admitted under an earlier digest")

step("Offer the first body for a different target and require an error")
val wrong_target = native_collection_profile_select_from_body(
    first, first_digest, "module-hash", "lookup-workload", "aarch64-neon"
)
expect(wrong_target.is_err()).to_be(true)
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

- Canonical SPipe generation for source `f781dc3840d080b21609a9799da3020dff3ac0f44b1c0680c8e9e1cf82e17f43`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `f781dc3840d080b21609a9799da3020dff3ac0f44b1c0680c8e9e1cf82e17f43`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `f781dc3840d080b21609a9799da3020dff3ac0f44b1c0680c8e9e1cf82e17f43`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **96/100**; effective score: **96/100**; blockers: **0**.

SSpec documentization score: 96/100
source: 01_unit/app/io/_CliCompile/native_collection_profile_snapshot_spec.spl
mirror: doc/06_spec/01_unit/app/io/_CliCompile/native_collection_profile_snapshot_spec.md (current)
findings: 2 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=90 coverage=100 maintainability=80
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
01_unit/app/io/_CliCompile/native_collection_profile_snapshot_spec.spl:49:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'binds selected feedback to the digest used by the native cache' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
doc/06_spec/01_unit/app/io/_CliCompile/native_collection_profile_snapshot_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions, evidence
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
