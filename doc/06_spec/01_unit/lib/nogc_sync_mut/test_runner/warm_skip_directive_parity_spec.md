# Warm default discovery directive parity

> Runner maintainers verify REQ-WARM-SELECTION-001: default warm discovery

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 3 | 3 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Warm default discovery directive parity

Runner maintainers verify REQ-WARM-SELECTION-001: default warm discovery

## At a Glance

| Field | Value |
|-------|-------|
| Category | Standard Library |
| Status | Active |
| Source | `test/01_unit/lib/nogc_sync_mut/test_runner/warm_skip_directive_parity_spec.spl` |
| Updated | 2026-11-30 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience

Runner maintainers verify REQ-WARM-SELECTION-001: default warm discovery
uses the same anchored skip/pending predicate as cold discovery whenever
raw manifest flags suggest exclusion. Literal and prose markers remain
runnable; real directive lines remain excluded.

## Preconditions and operator workflow

Run from the owned source checkout with .simple/test writable. Fixtures
are real source files indexed by the canonical scanner and selected through
the explicit-manifest discovery API. No fixture spec bodies are executed.
Use the admitted SIMPLE_BINARY/SIMPLE_LIB and run this focused spec once.

## Verification and evidence

Default selection distinguishes inline strings/prose from anchored directives.
Only-skipped retains existing raw skip metadata behavior, including literal
false positives and excluding pending-only records. A missing flagged file
remains selected with an explicit unreadable diagnostic, never silently
skipped or counted as an executed pass. Source metadata and TTL are real.

## Limitations and troubleshooting

Separate exact-path diagnostics compare the fixed warm inventory with all
22889 captured cold paths using a canonically refreshed index and real TTL.
No schema, version, public helper, full-scan, TTL, worker, checkpoint or
frozen source/cache change belongs to this repair. Inspect selection paths
and raw metadata if a case fails; do not neutralize tags or shrink coverage.

## Traceability and history

Authored2026-11-30 for warm_discovery_raw_markers_drop_valid_specs_2026_11_30.
REQ-WARM-SELECTION-001 preserves current only-skipped semantics intentionally.
Native provider, cold-RSS fix and MC/DC qualification are not implied.

## Scenarios

### warm default discovery directive parity

#### keeps literal and prose markers runnable while excluding actual anchored directives

- Index real files then select through the default warm branch
   - Expected: manifest.entries.len() equals `7`
   - Expected: manifest_save(manifest, root + "/index.idx") is true
   - Expected: selected.len() equals `4`
   - Expected: selected contains `root + "/literal_skip_spec.spl"`
   - Expected: selected contains `root + "/literal_pending_spec.spl"`
   - Expected: selected contains `root + "/prose_spec.spl"`
   - Expected: selected contains `root + "/normal_spec.spl"`
   - Expected: selected does not contain `root + "/skip_spec.spl"`
   - Expected: selected does not contain `root + "/skip_args_spec.spl"`
   - Expected: selected does not contain `root + "/pending_spec.spl"`


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-WARM-SELECTION-001
step("Index real files then select through the default warm branch")
val root = warm_parity_fixture()
val manifest = manifest_full_scan([root])
expect(manifest.entries.len()).to_equal(7)
expect(manifest_save(manifest, root + "/index.idx")).to_equal(true)
val selected = discover_test_files_fast_with_manifest_path(root, parse_test_args([root, "--all"]), true, root + "/index.idx")
expect(selected.len()).to_equal(4)
expect(selected.contains(root + "/literal_skip_spec.spl")).to_equal(true)
expect(selected.contains(root + "/literal_pending_spec.spl")).to_equal(true)
expect(selected.contains(root + "/prose_spec.spl")).to_equal(true)
expect(selected.contains(root + "/normal_spec.spl")).to_equal(true)
expect(selected.contains(root + "/skip_spec.spl")).to_equal(false)
expect(selected.contains(root + "/skip_args_spec.spl")).to_equal(false)
expect(selected.contains(root + "/pending_spec.spl")).to_equal(false)
```

</details>

#### preserves existing only-skipped raw metadata selection

- Select raw skip flags without broadening pending-only semantics
   - Expected: manifest_save(manifest, root + "/index.idx") is true
   - Expected: selected.len() equals `4`
   - Expected: selected contains `root + "/literal_skip_spec.spl"`
   - Expected: selected contains `root + "/prose_spec.spl"`
   - Expected: selected contains `root + "/skip_spec.spl"`
   - Expected: selected contains `root + "/skip_args_spec.spl"`
   - Expected: selected does not contain `root + "/literal_pending_spec.spl"`
   - Expected: selected does not contain `root + "/pending_spec.spl"`


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-WARM-SELECTION-001
step("Select raw skip flags without broadening pending-only semantics")
val root = warm_parity_fixture()
val manifest = manifest_full_scan([root])
expect(manifest_save(manifest, root + "/index.idx")).to_equal(true)
val selected = discover_test_files_fast_with_manifest_path(root, parse_test_args([root, "--only-skipped", "--all"]), true, root + "/index.idx")
expect(selected.len()).to_equal(4)
expect(selected.contains(root + "/literal_skip_spec.spl")).to_equal(true)
expect(selected.contains(root + "/prose_spec.spl")).to_equal(true)
expect(selected.contains(root + "/skip_spec.spl")).to_equal(true)
expect(selected.contains(root + "/skip_args_spec.spl")).to_equal(true)
expect(selected.contains(root + "/literal_pending_spec.spl")).to_equal(false)
expect(selected.contains(root + "/pending_spec.spl")).to_equal(false)
```

</details>

#### retains an unreadable flagged path for a real runnable failure

- Remove a flagged real file after indexing and require explicit retention
   - Expected: manifest_save(manifest, root + "/index.idx") is true
   - Expected: file_delete(path) is true
   - Expected: file_exists(path) is false
   - Expected: selected contains `path`
   - Expected: selected.len() equals `4`


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-WARM-SELECTION-001
step("Remove a flagged real file after indexing and require explicit retention")
val root = warm_parity_fixture()
val manifest = manifest_full_scan([root])
expect(manifest_save(manifest, root + "/index.idx")).to_equal(true)
val path = root + "/literal_skip_spec.spl"
expect(file_delete(path)).to_equal(true)
expect(file_exists(path)).to_equal(false)
val selected = discover_test_files_fast_with_manifest_path(root, parse_test_args([root, "--all"]), true, root + "/index.idx")
expect(selected.contains(path)).to_equal(true)
expect(selected.len()).to_equal(4)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 3 |
| Active scenarios | 3 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-WARM-SELECTION-001:`
- `REQ-WARM-SELECTION-001`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `4387f0fcfb80b80958dea7823d2fdf0c2108f8e9eff0730ffe058fbaf4ecfc6d`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `4387f0fcfb80b80958dea7823d2fdf0c2108f8e9eff0730ffe058fbaf4ecfc6d`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `4387f0fcfb80b80958dea7823d2fdf0c2108f8e9eff0730ffe058fbaf4ecfc6d`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **85/100**; effective score: **85/100**; blockers: **0**.

SSpec documentization score: 85/100
source: 01_unit/lib/nogc_sync_mut/test_runner/warm_skip_directive_parity_spec.spl
mirror: doc/06_spec/01_unit/lib/nogc_sync_mut/test_runner/warm_skip_directive_parity_spec.md (current)
findings: 7 blockers: 0
  narrative=100 structure=100 oracle=70
  traceability=100 evidence=70 coverage=100 maintainability=55
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
01_unit/lib/nogc_sync_mut/test_runner/warm_skip_directive_parity_spec.spl:1:1: advice SSDOC-MNT-001 [maintainability] (-15): multiple scenarios form a flat, unfolded presentation
  why: Long flat dumps obscure the primary workflow.
  improve: Group secondary detail and keep the primary workflow visible.
01_unit/lib/nogc_sync_mut/test_runner/warm_skip_directive_parity_spec.spl:1:1: advice SSDOC-MNT-007 [maintainability] (-10): research, plan, architecture, or design metadata links are incomplete
  why: Reviewers need selected lifecycle evidence, not inferred project state.
  improve: Link the selected lifecycle artifacts or configure a reasoned scope suppression.
01_unit/lib/nogc_sync_mut/test_runner/warm_skip_directive_parity_spec.spl:1:1: advice SSDOC-ORA-003 [oracle] (-30): 4 unexplained numeric expected value(s)
  why: Reviewers need to know why a magic expected value is authoritative.
  improve: Name the authoritative expected value or add a '# oracle:' explanation.
01_unit/lib/nogc_sync_mut/test_runner/warm_skip_directive_parity_spec.spl:60:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'keeps literal and prose markers runnable while excluding actual anchored directives' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/lib/nogc_sync_mut/test_runner/warm_skip_directive_parity_spec.spl:77:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'preserves existing only-skipped raw metadata selection' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/lib/nogc_sync_mut/test_runner/warm_skip_directive_parity_spec.spl:92:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'retains an unreadable flagged path for a real runnable failure' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
doc/06_spec/01_unit/lib/nogc_sync_mut/test_runner/warm_skip_directive_parity_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
