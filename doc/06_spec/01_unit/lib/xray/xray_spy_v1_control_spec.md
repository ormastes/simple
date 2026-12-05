# XraySpyV1 control plane: refusals, resource failures and edge-source contracts

> The sibling specs prove that the shared spy logs and profiles the same edges on

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 14 | 14 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# XraySpyV1 control plane: refusals, resource failures and edge-source contracts

The sibling specs prove that the shared spy logs and profiles the same edges on

## At a Glance

| Field | Value |
|-------|-------|
| Category | Standard Library |
| Status | Active |
| Source | `test/01_unit/lib/xray/xray_spy_v1_control_spec.spl` |
| Updated | 2026-11-28 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience

The sibling specs prove that the shared spy logs and profiles the same edges on
every backend. This one pins what the spy does when it must say no: a second
enable while a session runs, a missing poll buffer, a channel that cannot be
initialized, and an intake batch that does not fit the stored event sequence.
It also fixes the contract of the two edge sources (names, drain, tick rate),
which both backends rely on to turn a raw site id into a function name.

Audience: maintainers of the XRay backends. Each refusal must leave the spy
exactly as it was, so every scenario also checks the state after the failure.

## Scenarios

### enable refuses what it cannot start safely

#### refuses a second enable while a session is running and leaves that session intact

- a second enable while Active must be Busy
   - Expected: enable_code(spy.enable(config_v1(), selection_v1())) equals `BUSY`
   - Expected: spy.adapter.state_code() equals `XRAY_LLVM_STATE_ACTIVE_V1`
- the running session still records after the refusal
   - Expected: spy.disable().is_ok() is true
   - Expected: spy.log_lines() equals `["enter main", "exit main"]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-XRAY-V1-API-01
var leaf = new_leaf()
var spy = spy_with(leaf, 64)
expect(enable_code(spy.enable(config_v1(), selection_v1()))).to_equal(0u32)
step("a second enable while Active must be Busy")
expect(enable_code(spy.enable(config_v1(), selection_v1()))).to_equal(BUSY)
expect(spy.adapter.state_code()).to_equal(XRAY_LLVM_STATE_ACTIVE_V1)
step("the running session still records after the refusal")
leaf.fire(0, 0)
leaf.fire(0, 1)
expect(spy.disable().is_ok()).to_equal(true)
expect(spy.log_lines()).to_equal(["enter main", "exit main"])
```

</details>

#### reports ResourceExhausted without touching the adapter when the poll buffer is missing

<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
var spy = spy_with(new_leaf(), 64)
spy.poll_raw = 0
expect(enable_code(spy.enable(config_v1(), selection_v1()))).to_equal(EXHAUSTED)
expect(spy.adapter.state_code()).to_equal(XRAY_LLVM_STATE_IDLE_V1)
expect(spy.arena).to_equal(0)
```

</details>

#### reports ResourceExhausted when the channel cannot be sized for the requested capacity

- a capacity that is not a usable ring size makes channel initialization fail
   - Expected: enable_code(spy.enable(config_v1(), selection_v1())) equals `EXHAUSTED`
   - Expected: spy.arena equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("a capacity that is not a usable ring size makes channel initialization fail")
var spy = spy_with(new_leaf(), 0)
expect(enable_code(spy.enable(config_v1(), selection_v1()))).to_equal(EXHAUSTED)
expect(spy.arena).to_equal(0)
```

</details>

### collect on a spy that is not live

#### returns 0 before any enable

<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
var spy = spy_with(new_leaf(), 64)
expect(spy.collect()).to_equal(0)
```

</details>

#### returns 0 when the poll buffer has been lost, keeping events already stored

<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
var leaf = new_leaf()
var spy = spy_with(leaf, 64)
expect(spy.enable(config_v1(), selection_v1()).is_ok()).to_equal(true)
leaf.fire(0, 0)
expect(spy.collect()).to_equal(1)
spy.poll_raw = 0
leaf.fire(0, 1)
expect(spy.collect()).to_equal(0)
expect(spy.events.len()).to_equal(1)
```

</details>

### the Linux edge source

#### maps 1-based site ids to names and answers empty outside the table

- 0 is below the table, 4 is one past it
   - Expected: spy.backend.edges.site_name(0) equals ``
   - Expected: spy.backend.edges.site_name(4) equals ``


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val spy = spy_with(new_leaf(), 64)
expect(spy.backend.edges.site_name(1)).to_equal("main")
expect(spy.backend.edges.site_name(3)).to_equal("idle")
step("0 is below the table, 4 is one past it")
expect(spy.backend.edges.site_name(0)).to_equal("")
expect(spy.backend.edges.site_name(4)).to_equal("")
```

</details>

#### has nothing to drain and reports ticks as already nanoseconds

<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val spy = spy_with(new_leaf(), 64)
expect(spy.backend.edges.tick_hz()).to_equal(0)
var source = XrayLinuxEdgeSourceV1(names: NAMES)
expect(source.drain()).to_equal(0)
```

</details>

### the Windows edge source

#### names nothing when the module exports no name table

<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val leaf = XrayWinFlagLeafV1.bind(EmptyWinModule(unused: 0))
val source = XrayWinEdgeSourceV1(leaf: leaf)
expect(source.site_name(1)).to_equal("")
```

</details>

#### reports the tick rate the leaf was calibrated with

<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
var leaf = XrayWinFlagLeafV1.bind(EmptyWinModule(unused: 0))
val source = XrayWinEdgeSourceV1(leaf: leaf)
expect(source.tick_hz()).to_equal(0)
leaf.set_tick_hz(2500000000)
expect(XrayWinEdgeSourceV1(leaf: leaf).tick_hz()).to_equal(2500000000)
```

</details>

#### drains nothing from a module that has no ring

<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
var leaf = XrayWinFlagLeafV1.bind(EmptyWinModule(unused: 0))
var source = XrayWinEdgeSourceV1(leaf: leaf)
expect(source.drain()).to_equal(0)
```

</details>

### ingest keeps the stored sequence honest

#### stores a tail exit and logs it as an exit

<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
var spy = spy_with(new_leaf(), 64)
val batch = [edge(TraceEventKindV1.Entry, 1u32, 1u64, 1u64), edge(TraceEventKindV1.TailExit, 1u32, 1u64, 2u64)]
expect(ingest_code(spy.ingest(batch))).to_equal(0u32)
expect(spy.log_lines()).to_equal(["enter main", "exit main"])
expect(spy.profile().functions.len()).to_equal(1)
```

</details>

#### refuses a loss event that names a site, even with a positive count

<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
var spy = spy_with(new_leaf(), 64)
expect(ingest_code(spy.ingest([loss(0u32, 5u32, 1u64, 1u64, 3u64)]))).to_equal(INVALID)
expect(spy.events.len()).to_equal(0)
```

</details>

#### checks a later batch against every context already stored

- two contexts are stored; context 2 reaches sequence 4, context 1 only 1
- context 1 may continue at 2, but context 2 may not go back to 3
   - Expected: ingest_code(spy.ingest([edge(TraceEventKindV1.Exit, 1u32, 1u64, 2u64)])) equals `0u32`
   - Expected: ingest_code(spy.ingest([edge(TraceEventKindV1.Exit, 2u32, 2u64, 3u64)])) equals `INVALID`
   - Expected: spy.events.len() equals `3`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
var spy = spy_with(new_leaf(), 64)
step("two contexts are stored; context 2 reaches sequence 4, context 1 only 1")
expect(ingest_code(spy.ingest([edge(TraceEventKindV1.Entry, 1u32, 1u64, 1u64),
    edge(TraceEventKindV1.Entry, 2u32, 2u64, 4u64)]))).to_equal(0u32)
step("context 1 may continue at 2, but context 2 may not go back to 3")
expect(ingest_code(spy.ingest([edge(TraceEventKindV1.Exit, 1u32, 1u64, 2u64)]))).to_equal(0u32)
expect(ingest_code(spy.ingest([edge(TraceEventKindV1.Exit, 2u32, 2u64, 3u64)]))).to_equal(INVALID)
expect(spy.events.len()).to_equal(3)
```

</details>

#### does not log disclosed loss as an edge, but still counts it

<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
var spy = spy_with(new_leaf(), 64)
expect(ingest_code(spy.ingest([edge(TraceEventKindV1.Entry, 1u32, 1u64, 1u64),
    loss(0u32, 0u32, 1u64, 2u64, 5u64)]))).to_equal(0u32)
expect(spy.log_lines()).to_equal(["enter main"])
expect(spy.lost()).to_equal(5u64)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 14 |
| Active scenarios | 14 |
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

- Canonical SPipe generation for source `77e9c83dc7e5a8f80c291ae2500a9c283a94b76eb2741f11f3d2dd795061dd5f`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `77e9c83dc7e5a8f80c291ae2500a9c283a94b76eb2741f11f3d2dd795061dd5f`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `77e9c83dc7e5a8f80c291ae2500a9c283a94b76eb2741f11f3d2dd795061dd5f`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **78/100**; effective score: **78/100**; blockers: **0**.

SSpec documentization score: 78/100
source: 01_unit/lib/xray/xray_spy_v1_control_spec.spl
mirror: doc/06_spec/01_unit/lib/xray/xray_spy_v1_control_spec.md (current)
findings: 12 blockers: 0
  narrative=100 structure=60 oracle=70
  traceability=100 evidence=70 coverage=100 maintainability=45
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
01_unit/lib/xray/xray_spy_v1_control_spec.spl:1:1: advice SSDOC-MNT-001 [maintainability] (-15): multiple scenarios form a flat, unfolded presentation
  why: Long flat dumps obscure the primary workflow.
  improve: Group secondary detail and keep the primary workflow visible.
01_unit/lib/xray/xray_spy_v1_control_spec.spl:1:1: advice SSDOC-MNT-007 [maintainability] (-10): research, plan, architecture, or design metadata links are incomplete
  why: Reviewers need selected lifecycle evidence, not inferred project state.
  improve: Link the selected lifecycle artifacts or configure a reasoned scope suppression.
01_unit/lib/xray/xray_spy_v1_control_spec.spl:1:1: advice SSDOC-ORA-003 [oracle] (-30): 14 unexplained numeric expected value(s)
  why: Reviewers need to know why a magic expected value is authoritative.
  improve: Name the authoritative expected value or add a '# oracle:' explanation.
01_unit/lib/xray/xray_spy_v1_control_spec.spl:124:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'refuses a second enable while a session is running and leaves that session intact' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/lib/xray/xray_spy_v1_control_spec.spl:138:1: warning SSDOC-BEH-001 [structure] (-10): scenario 'reports ResourceExhausted without touching the adapter when the poll buffer is missing' has no visible step flow
  why: Ordered visible actions make the manual operable.
  improve: Add ordered step("...") calls for meaningful actions.
01_unit/lib/xray/xray_spy_v1_control_spec.spl:145:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'reports ResourceExhausted when the channel cannot be sized for the requested capacity' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/lib/xray/xray_spy_v1_control_spec.spl:152:1: warning SSDOC-BEH-001 [structure] (-10): scenario 'returns 0 before any enable' has no visible step flow
  why: Ordered visible actions make the manual operable.
  improve: Add ordered step("...") calls for meaningful actions.
01_unit/lib/xray/xray_spy_v1_control_spec.spl:156:1: warning SSDOC-BEH-001 [structure] (-10): scenario 'returns 0 when the poll buffer has been lost, keeping events already stored' has no visible step flow
  why: Ordered visible actions make the manual operable.
  improve: Add ordered step("...") calls for meaningful actions.
01_unit/lib/xray/xray_spy_v1_control_spec.spl:168:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'maps 1-based site ids to names and answers empty outside the table' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/lib/xray/xray_spy_v1_control_spec.spl:176:1: warning SSDOC-BEH-001 [structure] (-10): scenario 'has nothing to drain and reports ticks as already nanoseconds' has no visible step flow
  why: Ordered visible actions make the manual operable.
  improve: Add ordered step("...") calls for meaningful actions.
doc/06_spec/01_unit/lib/xray/xray_spy_v1_control_spec.md:1:1: advice SSDOC-MNT-005 [maintainability] (-10): generated manual lacks verification or troubleshooting guidance
  why: Operators need recovery and evidence interpretation guidance.
  improve: Author verification and recovery facts in SSpec and regenerate.
doc/06_spec/01_unit/lib/xray/xray_spy_v1_control_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions, primary workflow, evidence, unsupported/limitations, recovery/troubleshooting
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
