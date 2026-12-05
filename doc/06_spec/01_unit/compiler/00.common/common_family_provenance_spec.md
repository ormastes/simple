# common_family_provenance_spec

> Common modules inherit pointer defaults without selecting an allocating GC runtime family. The symmetric boundary warning example matches enforcement.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 3 | 3 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# common_family_provenance_spec

Common modules inherit pointer defaults without selecting an allocating GC runtime family. The symmetric boundary warning example matches enforcement.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/00.common/common_family_provenance_spec.spl` |
| Updated | 2026-11-30 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

Common modules inherit pointer defaults without selecting an allocating GC
runtime family. The symmetric boundary warning example matches enforcement.

## Purpose and audience

Compiler maintainers checking family classification and source examples.
Requirements: REQ-COMMON-GC-DIAG-001, reused from the existing GC diagnostics
specification. Design: preserve Gc pointer mode and correct inherited provenance.

## Preconditions

Use the selected pure-Simple runtime and this source tree in interpreter mode.
No external service or GC backend is required; all calls use real compiler APIs.

## Operator workflow

Run this spec with --mode=interpreter --no-db. Require three executed examples
with no failures, skips, blocked cases, or dropped cases. Inspect the inherited
config, then direct and prefixed family predicates, then the actual warning.

## Expected results and troubleshooting

Common retains Gc mode but has source default and explicit false. It belongs
to neither GC nor NoGC runtime families and is not an allocating family.
GC-to-NoGC import reports one symmetric boundary warning. A failure of that
warning does not authorize relaxing the boundary policy or tagging the case.

## Evidence limits

The P1 diagnostic reports MC/DC absent; focused results do not qualify native
production or the whole suite. The accepted runtime-family tier-defaults ADR
defines common as tier-neutral with no allocation policy.

## Scenarios

### Neutral common family provenance

<details>
<summary>Advanced: inherits the GC pointer default without explicit module provenance</summary>

#### inherits the GC pointer default without explicit module provenance

- Read actual common family configuration
   - Expected: config.is_gc() is true
   - Expected: config.explicit is false
   - Expected: config.source equals `default`


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-COMMON-GC-DIAG-001
step("Read actual common family configuration")
val config = gc_mode_from_family_prefix("common.text")
expect(config.is_gc()).to_equal(true)
expect(config.explicit).to_equal(false)
expect(config.source).to_equal("default")
```

</details>


</details>

<details>
<summary>Advanced: keeps direct and prefixed common modules outside allocating families</summary>

#### keeps direct and prefixed common modules outside allocating families

- Classify the direct, std, and lib common module paths
   - Expected: is_gc_family(path) is false
   - Expected: is_nogc_family(path) is false
   - Expected: is_allocating_family(path) is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-COMMON-GC-DIAG-001
step("Classify the direct, std, and lib common module paths")
for path in ["common.text", "std.common.text", "lib.common.text"]:
    expect(is_gc_family(path)).to_equal(false)
    expect(is_nogc_family(path)).to_equal(false)
    expect(is_allocating_family(path)).to_equal(false)
```

</details>


</details>

<details>
<summary>Advanced: retains the symmetric GC to NoGC boundary warning from the source example</summary>

#### retains the symmetric GC to NoGC boundary warning from the source example

- Run the actual semantic checker on the previously stale example
   - Expected: warnings.len() equals `1`


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-COMMON-GC-DIAG-001
step("Run the actual semantic checker on the previously stale example")
val warnings = check_gc_boundary_imports("gc_async_mut.task", ["nogc_sync_mut.fs"])
expect(warnings.len()).to_equal(1)
expect(warnings[0].message).to_contain("imports no-gc family")
```

</details>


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

- `REQ-COMMON-GC-DIAG-001`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `023aa11958256ad2095adbccd09ba0a427a2f59173a21c9e451fdcc1b98969c2`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `023aa11958256ad2095adbccd09ba0a427a2f59173a21c9e451fdcc1b98969c2`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `023aa11958256ad2095adbccd09ba0a427a2f59173a21c9e451fdcc1b98969c2`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **89/100**; effective score: **89/100**; blockers: **0**.

SSpec documentization score: 89/100
source: 01_unit/compiler/00.common/common_family_provenance_spec.spl
mirror: doc/06_spec/01_unit/compiler/00.common/common_family_provenance_spec.md (current)
findings: 7 blockers: 0
  narrative=100 structure=100 oracle=90
  traceability=100 evidence=70 coverage=100 maintainability=60
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
01_unit/compiler/00.common/common_family_provenance_spec.spl:1:1: advice SSDOC-MNT-007 [maintainability] (-10): research, plan, architecture, or design metadata links are incomplete
  why: Reviewers need selected lifecycle evidence, not inferred project state.
  improve: Link the selected lifecycle artifacts or configure a reasoned scope suppression.
01_unit/compiler/00.common/common_family_provenance_spec.spl:1:1: advice SSDOC-ORA-003 [oracle] (-10): 1 unexplained numeric expected value(s)
  why: Reviewers need to know why a magic expected value is authoritative.
  improve: Name the authoritative expected value or add a '# oracle:' explanation.
01_unit/compiler/00.common/common_family_provenance_spec.spl:44:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'inherits the GC pointer default without explicit module provenance' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/compiler/00.common/common_family_provenance_spec.spl:51:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'keeps direct and prefixed common modules outside allocating families' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/compiler/00.common/common_family_provenance_spec.spl:58:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'retains the symmetric GC to NoGC boundary warning from the source example' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
doc/06_spec/01_unit/compiler/00.common/common_family_provenance_spec.md:1:1: advice SSDOC-MNT-005 [maintainability] (-10): generated manual lacks verification or troubleshooting guidance
  why: Operators need recovery and evidence interpretation guidance.
  improve: Author verification and recovery facts in SSpec and regenerate.
doc/06_spec/01_unit/compiler/00.common/common_family_provenance_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, unsupported/limitations
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
