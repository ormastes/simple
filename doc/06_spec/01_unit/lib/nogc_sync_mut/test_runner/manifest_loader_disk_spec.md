# Manifest loader disk compatibility

> Runner maintainers verify REQ-MANIFEST-LOAD-001: local accumulation preserves

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 4 | 4 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Manifest loader disk compatibility

Runner maintainers verify REQ-MANIFEST-LOAD-001: local accumulation preserves

## At a Glance

| Field | Value |
|-------|-------|
| Category | Standard Library |
| Status | Active |
| Source | `test/01_unit/lib/nogc_sync_mut/test_runner/manifest_loader_disk_spec.spl` |
| Updated | 2026-11-30 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience

Runner maintainers verify REQ-MANIFEST-LOAD-001: local accumulation preserves
the actual disk loader's metadata, ordering, duplicate and fallback contracts.

## Preconditions and operator workflow

Run from the repair checkout with .simple/test writable and the admitted
SIMPLE_BINARY/SIMPLE_LIB. Execute this focused spec once, then generate its
manual. Each scenario owns an isolated directory and real index files.

## Verification and evidence

Actual manifest_load calls cover missing/empty files; CRLF, comments,
repeated roots and duplicate ordered records; legacy14/new15 fields; every
flag, tag and duration; invalid numeric defaults and short-record rejection;
source-documentation metadata; missing-root fail-closed coverage; and an
actual manifest_save/load roundtrip. No split-string stand-ins are used.

## Limitations and troubleshooting

These are parser-compatibility checks. Separate bounded diagnostics measure
500/1000/2000 and a copied large index under the unchanged resource guard.
No assertion claims the frozen cold campaign's RSS cause was repaired.
Do not modify frozen source/cache/journals, renew timestamps, relax TTL,
raise memory limits, or replay whole tests. Inspect actual loaded fields
when a scenario fails; do not weaken metadata or root coverage assertions.

## Traceability and history

Authored2026-11-30 for manifest_loader_struct_array_copy_growth_2026_11_30.
The loader adopts the scanner's established local-array ownership pattern.
Native runtime and MC/DC qualification remain outside this spec.

## Scenarios

### manifest loader disk compatibility

#### loads missing and empty indexes as uncovered empty manifests

- Load nonexistent and genuinely empty disk paths
   - Expected: missing.entries.len() equals `0`
   - Expected: missing.sdoctest_entries.len() equals `0`
   - Expected: missing.roots.len() equals `0`
   - Expected: manifest_covers(missing, "test/01_unit") is false
   - Expected: file_write(root + "/empty.idx", "") is true
   - Expected: empty.scan_timestamp equals `0`
   - Expected: empty.entries.len() equals `0`
   - Expected: empty.roots.len() equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-MANIFEST-LOAD-001
step("Load nonexistent and genuinely empty disk paths")
val root = secure_temp_dir(".simple/test", "manifest-empty-").unwrap()
val missing = manifest_load(root + "/missing.idx")
expect(missing.entries.len()).to_equal(0)
expect(missing.sdoctest_entries.len()).to_equal(0)
expect(missing.roots.len()).to_equal(0)
expect(manifest_covers(missing, "test/01_unit")).to_equal(false)
expect(file_write(root + "/empty.idx", "")).to_equal(true)
val empty = manifest_load(root + "/empty.idx")
expect(empty.scan_timestamp).to_equal(0)
expect(empty.entries.len()).to_equal(0)
expect(empty.roots.len()).to_equal(0)
```

</details>

#### preserves real mixed-format flags roots order duplicates and source-doc rows

- Load a CRLF index with authoritative varied metadata and malformed rows
   - Expected: file_write(root + "/mixed.idx", manifest_disk_fixture()) is true
   - Expected: loaded.scan_timestamp equals `123456`
   - Expected: loaded.roots equals `["test/01_unit", "test/03_system", "test/01_unit", "extras"]`
   - Expected: loaded.entries.len() equals `3`
   - Expected: first.path equals `test/01_unit/a_spec.spl`
   - Expected: first.file_size equals `123`
   - Expected: first.file_mtime equals `456`
   - Expected: first.test_level equals `1`
   - Expected: first.slow_tag is true
   - Expected: first.skip_tag is false
   - Expected: first.pending_tag is true
   - Expected: first.tags equals `alpha,beta`
   - Expected: first.platform_tags equals `windows`
   - Expected: first.is_fuzz is true
   - Expected: first.is_chaos is false
   - Expected: first.is_deploy is true
   - Expected: first.is_security is false
   - Expected: first.is_baremetal is true
   - Expected: first.last_duration_ms equals `0`
   - Expected: second.path equals `first.path`
   - Expected: second.file_size equals `456`
   - Expected: second.file_mtime equals `789`
   - Expected: second.test_level equals `2`
   - Expected: second.slow_tag is false
   - Expected: second.skip_tag is true
   - Expected: second.pending_tag is false
   - Expected: second.tags equals `gamma`
   - Expected: second.platform_tags equals `linux`
   - Expected: second.is_fuzz is false
   - Expected: second.is_chaos is true
   - Expected: second.is_deploy is false
   - Expected: second.is_security is true
   - Expected: second.is_baremetal is false
   - Expected: second.last_duration_ms equals `999`
   - Expected: invalid.path equals `test/01_unit/bad_spec.spl`
   - Expected: invalid.file_size equals `0`
   - Expected: invalid.file_mtime equals `0`
   - Expected: invalid.test_level equals `0`
   - Expected: invalid.last_duration_ms equals `0`
   - Expected: loaded.sdoctest_entries.len() equals `2`
   - Expected: loaded.sdoctest_entries[0].path equals `doc/example.md`
   - Expected: loaded.sdoctest_entries[0].file_size equals `88`
   - Expected: loaded.sdoctest_entries[0].file_mtime equals `99`
   - Expected: loaded.sdoctest_entries[0].block_count equals `3`
   - Expected: loaded.sdoctest_entries[1].path equals `doc/example.md`
   - Expected: loaded.sdoctest_entries[1].file_size equals `89`
   - Expected: loaded.sdoctest_entries[1].file_mtime equals `100`
   - Expected: loaded.sdoctest_entries[1].block_count equals `4`


<details>
<summary>Executable SSpec</summary>

Runnable source: 55 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-MANIFEST-LOAD-001
step("Load a CRLF index with authoritative varied metadata and malformed rows")
val root = secure_temp_dir(".simple/test", "manifest-mixed-").unwrap()
expect(file_write(root + "/mixed.idx", manifest_disk_fixture())).to_equal(true)
val loaded = manifest_load(root + "/mixed.idx")
expect(loaded.scan_timestamp).to_equal(123456)
expect(loaded.roots).to_equal(["test/01_unit", "test/03_system", "test/01_unit", "extras"])
expect(loaded.entries.len()).to_equal(3)
val first = loaded.entries[0]
expect(first.path).to_equal("test/01_unit/a_spec.spl")
expect(first.file_size).to_equal(123)
expect(first.file_mtime).to_equal(456)
expect(first.test_level).to_equal(1)
expect(first.slow_tag).to_equal(true)
expect(first.skip_tag).to_equal(false)
expect(first.pending_tag).to_equal(true)
expect(first.tags).to_equal("alpha,beta")
expect(first.platform_tags).to_equal("windows")
expect(first.is_fuzz).to_equal(true)
expect(first.is_chaos).to_equal(false)
expect(first.is_deploy).to_equal(true)
expect(first.is_security).to_equal(false)
expect(first.is_baremetal).to_equal(true)
expect(first.last_duration_ms).to_equal(0)
val second = loaded.entries[1]
expect(second.path).to_equal(first.path)
expect(second.file_size).to_equal(456)
expect(second.file_mtime).to_equal(789)
expect(second.test_level).to_equal(2)
expect(second.slow_tag).to_equal(false)
expect(second.skip_tag).to_equal(true)
expect(second.pending_tag).to_equal(false)
expect(second.tags).to_equal("gamma")
expect(second.platform_tags).to_equal("linux")
expect(second.is_fuzz).to_equal(false)
expect(second.is_chaos).to_equal(true)
expect(second.is_deploy).to_equal(false)
expect(second.is_security).to_equal(true)
expect(second.is_baremetal).to_equal(false)
expect(second.last_duration_ms).to_equal(999)
val invalid = loaded.entries[2]
expect(invalid.path).to_equal("test/01_unit/bad_spec.spl")
expect(invalid.file_size).to_equal(0)
expect(invalid.file_mtime).to_equal(0)
expect(invalid.test_level).to_equal(0)
expect(invalid.last_duration_ms).to_equal(0)
expect(loaded.sdoctest_entries.len()).to_equal(2)
expect(loaded.sdoctest_entries[0].path).to_equal("doc/example.md")
expect(loaded.sdoctest_entries[0].file_size).to_equal(88)
expect(loaded.sdoctest_entries[0].file_mtime).to_equal(99)
expect(loaded.sdoctest_entries[0].block_count).to_equal(3)
expect(loaded.sdoctest_entries[1].path).to_equal("doc/example.md")
expect(loaded.sdoctest_entries[1].file_size).to_equal(89)
expect(loaded.sdoctest_entries[1].file_mtime).to_equal(100)
expect(loaded.sdoctest_entries[1].block_count).to_equal(4)
```

</details>

#### keeps old indexes without roots uncovered despite valid entries

- Load legacy metadata without inventing complete-root provenance
   - Expected: file_write(root + "/legacy.idx", body) is true
   - Expected: loaded.entries.len() equals `1`
   - Expected: loaded.roots.len() equals `0`
   - Expected: manifest_covers(loaded, "test/01_unit") is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-MANIFEST-LOAD-001
step("Load legacy metadata without inventing complete-root provenance")
val root = secure_temp_dir(".simple/test", "manifest-roots-").unwrap()
val body = "scan_timestamp=123456\n# entries\ntest/01_unit/a_spec.spl|1|2|1|0|0|0|||0|0|0|0|0\n"
expect(file_write(root + "/legacy.idx", body)).to_equal(true)
val loaded = manifest_load(root + "/legacy.idx")
expect(loaded.entries.len()).to_equal(1)
expect(loaded.roots.len()).to_equal(0)
expect(manifest_covers(loaded, "test/01_unit")).to_equal(false)
```

</details>

#### roundtrips loaded metadata through the real manifest writer and loader

- Save and reload actual mixed disk metadata without dropping fields
   - Expected: file_write(root + "/input.idx", manifest_disk_fixture()) is true
   - Expected: manifest_save(original, root + "/roundtrip.idx") is true
   - Expected: actual.scan_timestamp equals `original.scan_timestamp`
   - Expected: actual.roots equals `original.roots`
   - Expected: actual.entries equals `original.entries`
   - Expected: actual.sdoctest_entries equals `original.sdoctest_entries`


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-MANIFEST-LOAD-001
step("Save and reload actual mixed disk metadata without dropping fields")
val root = secure_temp_dir(".simple/test", "manifest-roundtrip-").unwrap()
expect(file_write(root + "/input.idx", manifest_disk_fixture())).to_equal(true)
val original = manifest_load(root + "/input.idx")
expect(manifest_save(original, root + "/roundtrip.idx")).to_equal(true)
val actual = manifest_load(root + "/roundtrip.idx")
expect(actual.scan_timestamp).to_equal(original.scan_timestamp)
expect(actual.roots).to_equal(original.roots)
expect(actual.entries).to_equal(original.entries)
expect(actual.sdoctest_entries).to_equal(original.sdoctest_entries)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 4 |
| Active scenarios | 4 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-MANIFEST-LOAD-001:`
- `REQ-MANIFEST-LOAD-001`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `cadff74e4a1186757f3abd8ae001d7ae60729744a4a7b3d434c182261ea5996d`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `cadff74e4a1186757f3abd8ae001d7ae60729744a4a7b3d434c182261ea5996d`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `cadff74e4a1186757f3abd8ae001d7ae60729744a4a7b3d434c182261ea5996d`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **85/100**; effective score: **85/100**; blockers: **0**.

SSpec documentization score: 85/100
source: 01_unit/lib/nogc_sync_mut/test_runner/manifest_loader_disk_spec.spl
mirror: doc/06_spec/01_unit/lib/nogc_sync_mut/test_runner/manifest_loader_disk_spec.md (current)
findings: 7 blockers: 0
  narrative=100 structure=100 oracle=70
  traceability=100 evidence=70 coverage=100 maintainability=55
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
01_unit/lib/nogc_sync_mut/test_runner/manifest_loader_disk_spec.spl:1:1: advice SSDOC-MNT-001 [maintainability] (-15): multiple scenarios form a flat, unfolded presentation
  why: Long flat dumps obscure the primary workflow.
  improve: Group secondary detail and keep the primary workflow visible.
01_unit/lib/nogc_sync_mut/test_runner/manifest_loader_disk_spec.spl:1:1: advice SSDOC-MNT-007 [maintainability] (-10): research, plan, architecture, or design metadata links are incomplete
  why: Reviewers need selected lifecycle evidence, not inferred project state.
  improve: Link the selected lifecycle artifacts or configure a reasoned scope suppression.
01_unit/lib/nogc_sync_mut/test_runner/manifest_loader_disk_spec.spl:1:1: advice SSDOC-ORA-003 [oracle] (-30): 29 unexplained numeric expected value(s)
  why: Reviewers need to know why a magic expected value is authoritative.
  improve: Name the authoritative expected value or add a '# oracle:' explanation.
01_unit/lib/nogc_sync_mut/test_runner/manifest_loader_disk_spec.spl:52:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'loads missing and empty indexes as uncovered empty manifests' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/lib/nogc_sync_mut/test_runner/manifest_loader_disk_spec.spl:67:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'preserves real mixed-format flags roots order duplicates and source-doc rows' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/lib/nogc_sync_mut/test_runner/manifest_loader_disk_spec.spl:124:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'keeps old indexes without roots uncovered despite valid entries' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
doc/06_spec/01_unit/lib/nogc_sync_mut/test_runner/manifest_loader_disk_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
