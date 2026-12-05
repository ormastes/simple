# Bare-metal Spy ring before initialization

> The bare-metal emitter owns no allocator: `bm_spy_init` sizes the ring once, and

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 2 | 2 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Bare-metal Spy ring before initialization

The bare-metal emitter owns no allocator: `bm_spy_init` sizes the ring once, and

## At a Glance

| Field | Value |
|-------|-------|
| Category | Standard Library |
| Status | Active |
| Source | `test/01_unit/lib/spy/bm_spy_emitter_pre_init_spec.spl` |
| Updated | 2026-11-28 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience

The bare-metal emitter owns no allocator: `bm_spy_init` sizes the ring once, and
an event emitted before that has nowhere to go. The documented rule is that the
edge is dropped and counted, never silently lost and never an implicit
allocation. This spec runs in its own process so that no earlier test has
initialized the ring, and it checks the one consequence the post-init specs
cannot reach: a drain of an uninitialized ring still reports "empty" rather than
inventing a Loss record, because there is no storage to carry one.

Audience: board bring-up engineers reading a drain that came back empty.

## Scenarios

### emitting and draining before bm_spy_init

#### drops and counts the edge, buffers nothing, and drains as empty

- the pending loss cannot be reported in-stream: there is no ring to write a Loss record into
   - Expected: bm_spy_pop() equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-XRAY-V1-API-01
val entry = trace_event_kind_code_v1(TraceEventKindV1.Entry) as i64
expect(bm_spy_emit(entry, 1, 100)).to_equal(false)
expect(bm_spy_count()).to_equal(0)
expect(bm_spy_lost_total()).to_equal(1)
expect(bm_spy_complete()).to_equal(false)
step("the pending loss cannot be reported in-stream: there is no ring to write a Loss record into")
expect(bm_spy_pop()).to_equal(0)
```

</details>

#### starts clean after init: the pre-init drop is forgotten and the ring accepts edges

<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val entry = trace_event_kind_code_v1(TraceEventKindV1.Entry) as i64
bm_spy_init()
expect(bm_spy_lost_total()).to_equal(0)
expect(bm_spy_complete()).to_equal(true)
expect(bm_spy_emit(entry, 2, 200)).to_equal(true)
expect(bm_spy_pop()).to_equal(entry)
```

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

- `REQ-XRAY-V1-API-01`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `aa8cd4e44197fc5c07d00fecf48b7285c7a39252ebe5927f6aeb91de04fafa5e`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `aa8cd4e44197fc5c07d00fecf48b7285c7a39252ebe5927f6aeb91de04fafa5e`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `aa8cd4e44197fc5c07d00fecf48b7285c7a39252ebe5927f6aeb91de04fafa5e`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **85/100**; effective score: **85/100**; blockers: **0**.

SSpec documentization score: 85/100
source: 01_unit/lib/spy/bm_spy_emitter_pre_init_spec.spl
mirror: doc/06_spec/01_unit/lib/spy/bm_spy_emitter_pre_init_spec.md (current)
findings: 7 blockers: 0
  narrative=100 structure=90 oracle=70
  traceability=100 evidence=90 coverage=100 maintainability=45
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
01_unit/lib/spy/bm_spy_emitter_pre_init_spec.spl:1:1: advice SSDOC-MNT-001 [maintainability] (-15): multiple scenarios form a flat, unfolded presentation
  why: Long flat dumps obscure the primary workflow.
  improve: Group secondary detail and keep the primary workflow visible.
01_unit/lib/spy/bm_spy_emitter_pre_init_spec.spl:1:1: advice SSDOC-MNT-007 [maintainability] (-10): research, plan, architecture, or design metadata links are incomplete
  why: Reviewers need selected lifecycle evidence, not inferred project state.
  improve: Link the selected lifecycle artifacts or configure a reasoned scope suppression.
01_unit/lib/spy/bm_spy_emitter_pre_init_spec.spl:1:1: advice SSDOC-ORA-003 [oracle] (-30): 4 unexplained numeric expected value(s)
  why: Reviewers need to know why a magic expected value is authoritative.
  improve: Name the authoritative expected value or add a '# oracle:' explanation.
01_unit/lib/spy/bm_spy_emitter_pre_init_spec.spl:25:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'drops and counts the edge, buffers nothing, and drains as empty' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/lib/spy/bm_spy_emitter_pre_init_spec.spl:35:1: warning SSDOC-BEH-001 [structure] (-10): scenario 'starts clean after init: the pre-init drop is forgotten and the ring accepts edges' has no visible step flow
  why: Ordered visible actions make the manual operable.
  improve: Add ordered step("...") calls for meaningful actions.
doc/06_spec/01_unit/lib/spy/bm_spy_emitter_pre_init_spec.md:1:1: advice SSDOC-MNT-005 [maintainability] (-10): generated manual lacks verification or troubleshooting guidance
  why: Operators need recovery and evidence interpretation guidance.
  improve: Author verification and recovery facts in SSpec and regenerate.
doc/06_spec/01_unit/lib/spy/bm_spy_emitter_pre_init_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions, primary workflow, evidence, unsupported/limitations, recovery/troubleshooting
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
