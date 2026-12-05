# block_owner_examples_spec

> Optional block hooks use one consistent Option contract from internal builder defaults and setters to built-definition consumers.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 2 | 2 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# block_owner_examples_spec

Optional block hooks use one consistent Option contract from internal builder defaults and setters to built-definition consumers.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/blocks/block_owner_examples_spec.spl` |
| Updated | 2026-11-30 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

Optional block hooks use one consistent Option contract from internal builder
defaults and setters to built-definition consumers.

## Purpose and audience

For compiler maintainers repairing source examples without claiming the fluent
Tier2 workflow is complete. Requirements reuse REQ-SSPEC-UNIT. The fixture builds
metadata directly; it does not introduce a build operation or new public API.

## Preconditions

Use the selected pure-Simple interpreter and current compiler source. No external
service is required. Real parser and callback functions operate on BlockValue.

## Operator workflow

Run this spec with --mode=interpreter --no-db. Require two executed examples
and no failures, skips, blocked cases, or dropped cases. Check absent-hook
defaults first, then all five installed callbacks and their returned values.

## Expected results and troubleshooting

None hooks return empty/default Option results. Setter-installed hooks are Some
and dispatch the validator, const evaluator, highlighter, completer and hover
callbacks. A Some pattern type error indicates an inconsistent field contract.
The separate in-development placeholder files must report zero passing cases
even under --all; they do not qualify fluent construction.

## Evidence limits

The P1 diagnostic reports MC/DC absent and does not qualify native production.
Source examples are checked independently using the canonical same-owner
doctest assembly and child execution, excluding the unchanged green indent case.

## Scenarios

### Block optional-hook owner contracts

<details>
<summary>Advanced: preserves absent-hook defaults through builder metadata and consumers</summary>

#### preserves absent-hook defaults through builder metadata and consumers

- Construct internal metadata with all five hooks absent
   - Expected: built.validate(BlockValue.Raw("payload"), ctx).len() equals `0`
   - Expected: built.eval_const(BlockValue.Raw("payload")).? is false
   - Expected: built.highlight("payload").len() equals `0`
   - Expected: built.completions("payload", 0).len() equals `0`
   - Expected: built.hover("payload", 0).? is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-UNIT
step("Construct internal metadata with all five hooks absent")
val builder = blockbuilder_new("owner-none")
val built = owner_block_fixture(builder)
val span = Span.empty()
val ctx = BlockContext(source: "payload", block_kind: "owner-none", span: span, payload_span: span)
expect(built.validate(BlockValue.Raw("payload"), ctx).len()).to_equal(0)
expect(built.eval_const(BlockValue.Raw("payload")).?).to_equal(false)
expect(built.highlight("payload").len()).to_equal(0)
expect(built.completions("payload", 0).len()).to_equal(0)
expect(built.hover("payload", 0).?).to_equal(false)
```

</details>


</details>

<details>
<summary>Advanced: keeps setter-installed optional callbacks typed and callable</summary>

#### keeps setter-installed optional callbacks typed and callable

- Install five actual callbacks and consume built metadata
   - Expected: built.validate(BlockValue.Raw("payload"), ctx)[0].message equals `validator invoked`
   - Expected: built.eval_const(BlockValue.Raw("payload")).? is true
   - Expected: built.highlight("payload")[0].end equals `1`
   - Expected: built.completions("payload", 0)[0].label equals `completion invoked`
   - Expected: built.hover("payload", 0).unwrap().contents equals `hover invoked`


<details>
<summary>Executable SSpec</summary>

Runnable source: 16 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-UNIT
step("Install five actual callbacks and consume built metadata")
var builder = blockbuilder_new("owner-some")
builder = blockbuilder_validator(builder, owner_validator)
builder = blockbuilder_const_eval(builder, owner_const)
builder = blockbuilder_highlighter(builder, owner_highlighter)
builder = blockbuilder_completer(builder, owner_completer)
builder = blockbuilder_hover_provider(builder, owner_hover)
val built = owner_block_fixture(builder)
val span = Span.empty()
val ctx = BlockContext(source: "payload", block_kind: "owner-some", span: span, payload_span: span)
expect(built.validate(BlockValue.Raw("payload"), ctx)[0].message).to_equal("validator invoked")
expect(built.eval_const(BlockValue.Raw("payload")).?).to_equal(true)
expect(built.highlight("payload")[0].end).to_equal(1)
expect(built.completions("payload", 0)[0].label).to_equal("completion invoked")
expect(built.hover("payload", 0).unwrap().contents).to_equal("hover invoked")
```

</details>


</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 2 |
| Active scenarios | 2 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-SSPEC-UNIT.`
- `REQ-SSPEC-UNIT`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `019922660e485cccbf079f75d2a91aa37a1b20ddc1422bcfc38180f9dcc87c59`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `019922660e485cccbf079f75d2a91aa37a1b20ddc1422bcfc38180f9dcc87c59`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `019922660e485cccbf079f75d2a91aa37a1b20ddc1422bcfc38180f9dcc87c59`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **87/100**; effective score: **87/100**; blockers: **0**.

SSpec documentization score: 87/100
source: 01_unit/compiler/blocks/block_owner_examples_spec.spl
mirror: doc/06_spec/01_unit/compiler/blocks/block_owner_examples_spec.md (current)
findings: 6 blockers: 0
  narrative=100 structure=100 oracle=70
  traceability=100 evidence=80 coverage=100 maintainability=60
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
01_unit/compiler/blocks/block_owner_examples_spec.spl:1:1: advice SSDOC-MNT-007 [maintainability] (-10): research, plan, architecture, or design metadata links are incomplete
  why: Reviewers need selected lifecycle evidence, not inferred project state.
  improve: Link the selected lifecycle artifacts or configure a reasoned scope suppression.
01_unit/compiler/blocks/block_owner_examples_spec.spl:1:1: advice SSDOC-ORA-003 [oracle] (-30): 4 unexplained numeric expected value(s)
  why: Reviewers need to know why a magic expected value is authoritative.
  improve: Name the authoritative expected value or add a '# oracle:' explanation.
01_unit/compiler/blocks/block_owner_examples_spec.spl:64:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'preserves absent-hook defaults through builder metadata and consumers' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/compiler/blocks/block_owner_examples_spec.spl:76:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'keeps setter-installed optional callbacks typed and callable' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
doc/06_spec/01_unit/compiler/blocks/block_owner_examples_spec.md:1:1: advice SSDOC-MNT-005 [maintainability] (-10): generated manual lacks verification or troubleshooting guidance
  why: Operators need recovery and evidence interpretation guidance.
  improve: Author verification and recovery facts in SSpec and regenerate.
doc/06_spec/01_unit/compiler/blocks/block_owner_examples_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, unsupported/limitations
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
