# collection_feedback_state_take_install_spec

> Executable spec of the parser collection-feedback snapshot for the frontend

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 1 | 1 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# collection_feedback_state_take_install_spec

Executable spec of the parser collection-feedback snapshot for the frontend

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/frontend/collection_feedback_state_take_install_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Executable spec of the parser collection-feedback snapshot for the frontend
maintainers who own `src/compiler/10.frontend/core/collection_feedback.spl`.
`collection_feedback_state_take()` detaches the parser's per-file collection
site bookkeeping (the site-owner table behind `@collection_algorithm`) and
leaves a fresh empty state behind; `collection_feedback_state_install()` puts a
previously taken snapshot back. Parser-context switching depends on that pair
being lossless, so one file's site identities never leak into the next.

## Operator workflow
Run: `simple test test/01_unit/compiler/frontend/collection_feedback_state_take_install_spec.spl`
from the repository root. The scenario needs no fixtures: it takes and
installs the live parser state directly.

## Compatibility and limitations
The spec only observes the length of the site-owner table. It proves the
take/install round trip keeps the entry count, not that every individual
owner row is byte-identical. Site hashing itself is pinned by
`collection_site_attribute_spec.spl`.

## Verification guidance and troubleshooting
A failure on the first expectation means `take` did not leave a fresh empty
state, so the next file would inherit stale site owners. A failure on the
second means `install` did not restore the snapshot that `take` returned.

## Scenarios

### CollectionFeedbackState ParseContext snapshot

#### take installs fresh state and install restores the snapshot

- Take the live parser state and take again to observe the fresh state left behind
   - Expected: fresh._parser_collection_site_owner.len() equals `0)  # oracle: take leaves an empty site-owner table, so a fresh state has zer... (full value in folded executable source)`
- Install the first snapshot and take it again to compare its size
   - Expected: again._parser_collection_site_owner.len() equals `a._parser_collection_site_owner.len()`


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-003
step("Take the live parser state and take again to observe the fresh state left behind")
val a = collection_feedback_state_take()
val fresh = collection_feedback_state_take()
expect(fresh._parser_collection_site_owner.len()).to_equal(0)  # oracle: take leaves an empty site-owner table, so a fresh state has zero owners
step("Install the first snapshot and take it again to compare its size")
collection_feedback_state_install(a)
val again = collection_feedback_state_take()
expect(again._parser_collection_site_owner.len()).to_equal(a._parser_collection_site_owner.len())
collection_feedback_state_install(again)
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

- `REQ-PSC-003`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `0ab2d4e2f9c8d1f99cd1a1f0ee3257b77cc61aee4532205d6aff5b1a8a47e1b0`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `0ab2d4e2f9c8d1f99cd1a1f0ee3257b77cc61aee4532205d6aff5b1a8a47e1b0`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `0ab2d4e2f9c8d1f99cd1a1f0ee3257b77cc61aee4532205d6aff5b1a8a47e1b0`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **96/100**; effective score: **96/100**; blockers: **0**.

SSpec documentization score: 96/100
source: 01_unit/compiler/frontend/collection_feedback_state_take_install_spec.spl
mirror: doc/06_spec/01_unit/compiler/frontend/collection_feedback_state_take_install_spec.md (current)
findings: 2 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=90 coverage=100 maintainability=80
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
01_unit/compiler/frontend/collection_feedback_state_take_install_spec.spl:37:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'take installs fresh state and install restores the snapshot' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
doc/06_spec/01_unit/compiler/frontend/collection_feedback_state_take_install_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions, evidence
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
