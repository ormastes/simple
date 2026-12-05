# XRay aspect containers: delivery rules at the edges of a session

> The sibling spec shows the containers working on a clean program. This one pins

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 8 | 8 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# XRay aspect containers: delivery rules at the edges of a session

The sibling spec shows the containers working on a clean program. This one pins

## At a Glance

| Field | Value |
|-------|-------|
| Category | Standard Library |
| Status | Active |
| Source | `test/01_unit/lib/xray/xray_container_v1_delivery_spec.spl` |
| Updated | 2026-11-28 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience

The sibling spec shows the containers working on a clean program. This one pins
the delivery rules that only matter when something is odd: an Off container
that is still fed by a spy, an exit that does not close the innermost logged
entry, a control event that is not an edge, a function id with no name, and a
swap that must (or must not) forget the open logging stack.

Audience: maintainers of aspect containers. The rule being protected is that a
container only ever shows what it can honestly pair, and counts what it cannot.
Events reach the container through `XraySpyV1.ingest`, so no patched sled is
needed and every outcome is deterministic.

## Scenarios

### a container that is Off

#### consumes spy events without keeping any of them

- the cursor moved past both events, so turning logging on later does not replay them
   - Expected: sw.pump(spy) equals `0`
   - Expected: sw.log_lines() equals `[]`
   - Expected: sw.profile().events equals `0u64`


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-XRAY-V1-API-01
var spy = new_spy()
var sw = XrayContainerSwitchV1.create(XrayContainerModeV1.Dynamic, NAMES)
feed(spy, [edge(TraceEventKindV1.Entry, 1u32, 1u64), edge(TraceEventKindV1.Exit, 1u32, 2u64)])
expect(sw.is_on()).to_equal(false)
expect(sw.pump(spy)).to_equal(0)
step("the cursor moved past both events, so turning logging on later does not replay them")
sw.switch_to(XrayContainerKindV1.Logging)
expect(sw.pump(spy)).to_equal(0)
expect(sw.log_lines()).to_equal([])
expect(sw.profile().events).to_equal(0u64)
```

</details>

### logging pairs exits with the innermost logged entry

#### counts an exit that closes a different function as unpaired and logs nothing for it

<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
var spy = new_spy()
var sw = XrayContainerSwitchV1.create(XrayContainerModeV1.Dynamic, NAMES)
sw.switch_to(XrayContainerKindV1.Logging)
feed(spy, [edge(TraceEventKindV1.Entry, 1u32, 1u64), edge(TraceEventKindV1.Exit, 2u32, 2u64)])
expect(sw.pump(spy)).to_equal(1)
expect(sw.unpaired_exits).to_equal(1)
expect(sw.log_lines()).to_equal(["enter main"])
```

</details>

#### counts an exit with no logged entry at all as unpaired

<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
var spy = new_spy()
var sw = XrayContainerSwitchV1.create(XrayContainerModeV1.Dynamic, NAMES)
sw.switch_to(XrayContainerKindV1.Logging)
feed(spy, [edge(TraceEventKindV1.Exit, 1u32, 1u64)])
expect(sw.pump(spy)).to_equal(0)
expect(sw.unpaired_exits).to_equal(1)
```

</details>

#### logs a tail exit as the exit of the innermost entry

<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
var spy = new_spy()
var sw = XrayContainerSwitchV1.create(XrayContainerModeV1.Dynamic, NAMES)
sw.switch_to(XrayContainerKindV1.Logging)
feed(spy, [edge(TraceEventKindV1.Entry, 2u32, 1u64), edge(TraceEventKindV1.TailExit, 2u32, 2u64)])
expect(sw.pump(spy)).to_equal(2)
expect(sw.log_lines()).to_equal(["enter work", "exit work"])
expect(sw.unpaired_exits).to_equal(0)
```

</details>

#### ignores a disclosed loss: it is not an edge, so it is neither logged nor counted

<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
var spy = new_spy()
var sw = XrayContainerSwitchV1.create(XrayContainerModeV1.Dynamic, NAMES)
sw.switch_to(XrayContainerKindV1.Logging)
feed(spy, [edge(TraceEventKindV1.Entry, 1u32, 1u64), loss_event(2u64), edge(TraceEventKindV1.Exit, 1u32, 3u64)])
expect(sw.pump(spy)).to_equal(2)
expect(sw.log_lines()).to_equal(["enter main", "exit main"])
expect(sw.unpaired_exits).to_equal(0)
```

</details>

### static hooks and names

#### logs an empty name for a function id outside the name table

<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
var sw = XrayContainerSwitchV1.create(XrayContainerModeV1.Static, NAMES)
sw.switch_to(XrayContainerKindV1.Logging)
sw.hook_enter(0u32, 10u64)
sw.hook_exit(0u32, 20u64)
sw.hook_enter(9u32, 30u64)
sw.hook_exit(9u32, 40u64)
expect(sw.log_lines()).to_equal(["enter ", "exit ", "enter ", "exit "])
```

</details>

### switching containers

#### keeps the open logging stack when the same container is selected again

<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
var sw = XrayContainerSwitchV1.create(XrayContainerModeV1.Static, NAMES)
sw.switch_to(XrayContainerKindV1.Logging)
sw.hook_enter(1u32, 10u64)
sw.switch_to(XrayContainerKindV1.Logging)
sw.hook_exit(1u32, 20u64)
expect(sw.log_lines()).to_equal(["enter main", "exit main"])
expect(sw.unpaired_exits).to_equal(0)
```

</details>

#### forgets the open stack when logging is re-entered after another container

- the exit belongs to a segment the new logging run never saw
   - Expected: sw.log_lines() equals `["enter main"]`
   - Expected: sw.unpaired_exits equals `1`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
var sw = XrayContainerSwitchV1.create(XrayContainerModeV1.Static, NAMES)
sw.switch_to(XrayContainerKindV1.Logging)
sw.hook_enter(1u32, 10u64)
sw.switch_to(XrayContainerKindV1.Profile)
sw.switch_to(XrayContainerKindV1.Logging)
sw.hook_exit(1u32, 20u64)
step("the exit belongs to a segment the new logging run never saw")
expect(sw.log_lines()).to_equal(["enter main"])
expect(sw.unpaired_exits).to_equal(1)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 8 |
| Active scenarios | 8 |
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

- Canonical SPipe generation for source `2b30f1afee5785f7dc80660003df9525698eb27a8a12808d5cc23f95d303b448`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `2b30f1afee5785f7dc80660003df9525698eb27a8a12808d5cc23f95d303b448`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `2b30f1afee5785f7dc80660003df9525698eb27a8a12808d5cc23f95d303b448`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **79/100**; effective score: **79/100**; blockers: **0**.

SSpec documentization score: 79/100
source: 01_unit/lib/xray/xray_container_v1_delivery_spec.spl
mirror: doc/06_spec/01_unit/lib/xray/xray_container_v1_delivery_spec.md (current)
findings: 11 blockers: 0
  narrative=100 structure=60 oracle=70
  traceability=100 evidence=80 coverage=100 maintainability=45
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
01_unit/lib/xray/xray_container_v1_delivery_spec.spl:1:1: advice SSDOC-MNT-001 [maintainability] (-15): multiple scenarios form a flat, unfolded presentation
  why: Long flat dumps obscure the primary workflow.
  improve: Group secondary detail and keep the primary workflow visible.
01_unit/lib/xray/xray_container_v1_delivery_spec.spl:1:1: advice SSDOC-MNT-007 [maintainability] (-10): research, plan, architecture, or design metadata links are incomplete
  why: Reviewers need selected lifecycle evidence, not inferred project state.
  improve: Link the selected lifecycle artifacts or configure a reasoned scope suppression.
01_unit/lib/xray/xray_container_v1_delivery_spec.spl:1:1: advice SSDOC-ORA-003 [oracle] (-30): 12 unexplained numeric expected value(s)
  why: Reviewers need to know why a magic expected value is authoritative.
  improve: Name the authoritative expected value or add a '# oracle:' explanation.
01_unit/lib/xray/xray_container_v1_delivery_spec.spl:66:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'consumes spy events without keeping any of them' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/lib/xray/xray_container_v1_delivery_spec.spl:80:1: warning SSDOC-BEH-001 [structure] (-10): scenario 'counts an exit that closes a different function as unpaired and logs nothing for it' has no visible step flow
  why: Ordered visible actions make the manual operable.
  improve: Add ordered step("...") calls for meaningful actions.
01_unit/lib/xray/xray_container_v1_delivery_spec.spl:89:1: warning SSDOC-BEH-001 [structure] (-10): scenario 'counts an exit with no logged entry at all as unpaired' has no visible step flow
  why: Ordered visible actions make the manual operable.
  improve: Add ordered step("...") calls for meaningful actions.
01_unit/lib/xray/xray_container_v1_delivery_spec.spl:97:1: warning SSDOC-BEH-001 [structure] (-10): scenario 'logs a tail exit as the exit of the innermost entry' has no visible step flow
  why: Ordered visible actions make the manual operable.
  improve: Add ordered step("...") calls for meaningful actions.
01_unit/lib/xray/xray_container_v1_delivery_spec.spl:106:1: warning SSDOC-BEH-001 [structure] (-10): scenario 'ignores a disclosed loss: it is not an edge, so it is neither logged nor counted' has no visible step flow
  why: Ordered visible actions make the manual operable.
  improve: Add ordered step("...") calls for meaningful actions.
01_unit/lib/xray/xray_container_v1_delivery_spec.spl:135:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'forgets the open stack when logging is re-entered after another container' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
doc/06_spec/01_unit/lib/xray/xray_container_v1_delivery_spec.md:1:1: advice SSDOC-MNT-005 [maintainability] (-10): generated manual lacks verification or troubleshooting guidance
  why: Operators need recovery and evidence interpretation guidance.
  improve: Author verification and recovery facts in SSpec and regenerate.
doc/06_spec/01_unit/lib/xray/xray_container_v1_delivery_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions, primary workflow, evidence, unsupported/limitations, recovery/troubleshooting
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
