# observer_perf_metrics_v1_spec

> Performance Metric Record (D17) Specification

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 11 | 11 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# observer_perf_metrics_v1_spec

Performance Metric Record (D17) Specification

## At a Glance

| Field | Value |
|-------|-------|
| Category | Standard Library |
| Status | Active |
| Source | `test/01_unit/lib/common/trace/observer_perf_metrics_v1_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

Performance Metric Record (D17) Specification

The performance aspect reports five metrics that must never be merged into
one number: **count** (completed calls), **inclusive** time (entry to exit),
**self** time (inclusive minus callees), **wall span** (first to last edge
of the recorded window) and **on-CPU** time. The record is a pure fold over
the same raw edge stream the spy logs, so it needs no second instrumentation
path.

All time values are producer clock ticks: an edge's timestamp carries no
unit, and the tick rate belongs to the trace generation. On-CPU time cannot
be computed from edges, so it is absent (`None`) until a sampler attaches it;
it is never a copy of the wall time.

How far the numbers can be trusted is a status, not a bool:

| status | when |
|---|---|
| `empty` | no edges and no loss |
| `final` | every entry exited, no disclosed loss |
| `open` | an entry had not exited at collection time |
| `unmatched` | an exit arrived without its entry |
| `lossy` | the producer disclosed lost events (wins over the others) |

Activation of the aspect for a site is not part of this record: it rides the
sibling aspect lanes' `aspect-decl|` weave, so these scenarios fold
already-recorded streams.

Run: `bin/simple test test/01_unit/lib/common/trace/observer_perf_metrics_v1_spec.spl`.

## Scenarios

### performance metric record (D17)

#### reports count, inclusive and self as separate values per function

- fold a stream where main calls work once
   - Expected: metrics.functions.len() equals `2`
   - Expected: main.function_id equals `1u32`
   - Expected: main.count equals `1u64`
   - Expected: main.inclusive_ticks equals `100u64`
   - Expected: main.self_ticks equals `70u64`
   - Expected: main.max_depth equals `1u64`
- the callee's self time equals its inclusive time
   - Expected: work.inclusive_ticks equals `30u64`
   - Expected: work.self_ticks equals `30u64`
   - Expected: work.max_depth equals `2u64`


<details>
<summary>Executable SSpec</summary>

Runnable source: 16 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-LIB
step("fold a stream where main calls work once")
val metrics = trace_perf_fold_v1(nested_stream())
expect(metrics.functions.len()).to_equal(2)
val main = metrics.functions[0]
# oracle: main spans 100..200 and work's 30 ticks are its only callee time
expect(main.function_id).to_equal(1u32)
expect(main.count).to_equal(1u64)
expect(main.inclusive_ticks).to_equal(100u64)
expect(main.self_ticks).to_equal(70u64)
expect(main.max_depth).to_equal(1u64)
step("the callee's self time equals its inclusive time")
val work = metrics.functions[1]
expect(work.inclusive_ticks).to_equal(30u64)
expect(work.self_ticks).to_equal(30u64)
expect(work.max_depth).to_equal(2u64)
```

</details>

#### keeps the window's wall span apart from any function's time

- prefix the stream with an unrelated early edge pair
   - Expected: metrics.wall_span_ticks equals `190u64`
   - Expected: metrics.events equals `6u64`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-LIB
step("prefix the stream with an unrelated early edge pair")
var events = [edge(TraceEventKindV1.Entry, 3, 2, 1, 10), edge(TraceEventKindV1.Exit, 3, 2, 2, 20)]
for event in nested_stream():
    events.push(event)
val metrics = trace_perf_fold_v1(events)
# oracle: first edge at tick 10, last at tick 200
expect(metrics.wall_span_ticks).to_equal(190u64)
expect(metrics.events).to_equal(6u64)
```

</details>

#### leaves on-CPU absent when only edges were recorded

<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-LIB
val metrics = trace_perf_fold_v1(nested_stream())
expect(metrics.functions[0].on_cpu_ticks.is_none()).to_equal(true)
expect(metrics.functions[1].on_cpu_ticks.is_none()).to_equal(true)
```

</details>

#### attaches sampler on-CPU totals only to functions the edges saw

- two samples for main, none for work, one for an unseen function
   - Expected: metrics.functions[0].on_cpu_ticks ?? 0u64 equals `45u64`
   - Expected: metrics.functions[1].on_cpu_ticks.is_none() is true
   - Expected: metrics.functions.len() equals `2`
- wall-derived values are untouched by the on-CPU attachment
   - Expected: metrics.functions[0].inclusive_ticks equals `100u64`
- on-CPU totals near u64::MAX saturate instead of wrapping
   - Expected: clamped.functions[0].on_cpu_ticks ?? 0u64 equals `18446744073709551615u64`


<details>
<summary>Executable SSpec</summary>

Runnable source: 17 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-LIB
step("two samples for main, none for work, one for an unseen function")
val samples = [TracePerfOnCpuSampleV1(function_id: 1, on_cpu_ticks: 40),
    TracePerfOnCpuSampleV1(function_id: 1, on_cpu_ticks: 5),
    TracePerfOnCpuSampleV1(function_id: 9, on_cpu_ticks: 99)]
val metrics = trace_perf_with_on_cpu_v1(trace_perf_fold_v1(nested_stream()), samples)
# oracle: 40 + 5 for main; work had no sample; function 9 is not added
expect(metrics.functions[0].on_cpu_ticks ?? 0u64).to_equal(45u64)
expect(metrics.functions[1].on_cpu_ticks.is_none()).to_equal(true)
expect(metrics.functions.len()).to_equal(2)
step("wall-derived values are untouched by the on-CPU attachment")
expect(metrics.functions[0].inclusive_ticks).to_equal(100u64)
step("on-CPU totals near u64::MAX saturate instead of wrapping")
val huge = [TracePerfOnCpuSampleV1(function_id: 1, on_cpu_ticks: 18446744073709551615u64),
    TracePerfOnCpuSampleV1(function_id: 1, on_cpu_ticks: 1)]
val clamped = trace_perf_with_on_cpu_v1(trace_perf_fold_v1(nested_stream()), huge)
expect(clamped.functions[0].on_cpu_ticks ?? 0u64).to_equal(18446744073709551615u64)
```

</details>

#### is empty for an empty stream

<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-LIB
val metrics = trace_perf_fold_v1([])
expect(trace_perf_finalization_name_v1(metrics.status)).to_equal("empty")
expect(metrics.wall_span_ticks).to_equal(0u64)
```

</details>

#### is final when every entry exits and nothing was lost

<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-LIB
val metrics = trace_perf_fold_v1(nested_stream())
expect(trace_perf_finalization_name_v1(metrics.status)).to_equal("final")
expect(metrics.lost_events).to_equal(0u64)
```

</details>

#### is open when an entry had not exited at collection time

- drop main's exit
   - Expected: trace_perf_finalization_name_v1(metrics.status) equals `open`
   - Expected: metrics.open_entries equals `1u64`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-LIB
step("drop main's exit")
val events = [edge(TraceEventKindV1.Entry, 1, 1, 1, 100),
    edge(TraceEventKindV1.Entry, 2, 1, 2, 120),
    edge(TraceEventKindV1.Exit, 2, 1, 3, 150)]
val metrics = trace_perf_fold_v1(events)
expect(trace_perf_finalization_name_v1(metrics.status)).to_equal("open")
expect(metrics.open_entries).to_equal(1u64)
```

</details>

#### is unmatched when an exit arrives without its entry

<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-LIB
val events = [edge(TraceEventKindV1.Exit, 2, 1, 1, 150),
    edge(TraceEventKindV1.Entry, 1, 1, 2, 160),
    edge(TraceEventKindV1.Exit, 1, 1, 3, 170)]
val metrics = trace_perf_fold_v1(events)
expect(trace_perf_finalization_name_v1(metrics.status)).to_equal("unmatched")
expect(metrics.unmatched_exits).to_equal(1u64)
```

</details>

#### is lossy when the producer disclosed loss, even with open frames

- a stream with an open entry and two Loss events
   - Expected: metrics.lost_events equals `7u64`
   - Expected: trace_perf_finalization_name_v1(metrics.status) equals `lossy`
- loss alone, with no edges at all, is still lossy rather than empty
   - Expected: trace_perf_finalization_name_v1(only_loss.status) equals `lossy`
   - Expected: only_loss.wall_span_ticks equals `0u64`
- a crafted Loss payload near u64::MAX saturates instead of wrapping
   - Expected: crafted.lost_events equals `18446744073709551615u64`
   - Expected: trace_perf_finalization_name_v1(crafted.status) equals `lossy`


<details>
<summary>Executable SSpec</summary>

Runnable source: 16 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-LIB
step("a stream with an open entry and two Loss events")
val events = [edge(TraceEventKindV1.Entry, 1, 1, 1, 100), loss(2, 3), loss(3, 4)]
val metrics = trace_perf_fold_v1(events)
# oracle: Loss payload0 values 3 + 4
expect(metrics.lost_events).to_equal(7u64)
expect(trace_perf_finalization_name_v1(metrics.status)).to_equal("lossy")
step("loss alone, with no edges at all, is still lossy rather than empty")
val only_loss = trace_perf_fold_v1([loss(1, 1)])
expect(trace_perf_finalization_name_v1(only_loss.status)).to_equal("lossy")
expect(only_loss.wall_span_ticks).to_equal(0u64)
step("a crafted Loss payload near u64::MAX saturates instead of wrapping")
val crafted = trace_perf_fold_v1([loss(1, 18446744073709551614u64), loss(2, 5)])
# oracle: (2^64 - 2) + 5 exceeds u64::MAX, so the sum clamps to u64::MAX
expect(crafted.lost_events).to_equal(18446744073709551615u64)
expect(trace_perf_finalization_name_v1(crafted.status)).to_equal("lossy")
```

</details>

#### accepts a fold and the window facts it does not carry

- fold separately, then supply the window by hand
   - Expected: metrics.wall_span_ticks equals `100u64`
   - Expected: trace_perf_finalization_name_v1(metrics.status) equals `final`
- a reversed window clamps the span to zero instead of wrapping
   - Expected: trace_perf_from_profile_v1(profile, reversed).wall_span_ticks equals `0u64`


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-LIB
step("fold separately, then supply the window by hand")
val profile = trace_profile_fold_v1(nested_stream())
val window = TracePerfWindowV1(lost_events: 0, first_edge_tick: 100, last_edge_tick: 200)
val metrics = trace_perf_from_profile_v1(profile, window)
expect(metrics.wall_span_ticks).to_equal(100u64)
expect(trace_perf_finalization_name_v1(metrics.status)).to_equal("final")
step("a reversed window clamps the span to zero instead of wrapping")
val reversed = TracePerfWindowV1(lost_events: 0, first_edge_tick: 200, last_edge_tick: 100)
expect(trace_perf_from_profile_v1(profile, reversed).wall_span_ticks).to_equal(0u64)
```

</details>

#### reads the window facts straight from a stream, ignoring non-edge events

- a Transition at tick 500 is neither loss nor an edge
   - Expected: window.lost_events equals `2u64`
   - Expected: window.first_edge_tick equals `30u64`
   - Expected: window.last_edge_tick equals `80u64`


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-LIB
step("a Transition at tick 500 is neither loss nor an edge")
val window = trace_perf_window_v1([loss(1, 2), edge(TraceEventKindV1.Entry, 1, 1, 2, 30),
    edge(TraceEventKindV1.TailExit, 1, 1, 3, 80), edge(TraceEventKindV1.Transition, 1, 1, 4, 500)])
expect(window.lost_events).to_equal(2u64)
expect(window.first_edge_tick).to_equal(30u64)
expect(window.last_edge_tick).to_equal(80u64)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 11 |
| Active scenarios | 11 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-SSPEC-LIB`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `af511028e994c1c2ce9c877d9e458034b5e292cec0d081241ae21efe8f1d67b4`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `af511028e994c1c2ce9c877d9e458034b5e292cec0d081241ae21efe8f1d67b4`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `af511028e994c1c2ce9c877d9e458034b5e292cec0d081241ae21efe8f1d67b4`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **82/100**; effective score: **82/100**; blockers: **0**.

SSpec documentization score: 82/100
source: 01_unit/lib/common/trace/observer_perf_metrics_v1_spec.spl
mirror: doc/06_spec/01_unit/lib/common/trace/observer_perf_metrics_v1_spec.md (current)
findings: 10 blockers: 0
  narrative=100 structure=60 oracle=80
  traceability=100 evidence=70 coverage=100 maintainability=70
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
01_unit/lib/common/trace/observer_perf_metrics_v1_spec.spl:1:1: advice SSDOC-ORA-003 [oracle] (-20): 2 unexplained numeric expected value(s)
  why: Reviewers need to know why a magic expected value is authoritative.
  improve: Name the authoritative expected value or add a '# oracle:' explanation.
01_unit/lib/common/trace/observer_perf_metrics_v1_spec.spl:68:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'reports count, inclusive and self as separate values per function' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/lib/common/trace/observer_perf_metrics_v1_spec.spl:86:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'keeps the window's wall span apart from any function's time' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/lib/common/trace/observer_perf_metrics_v1_spec.spl:97:1: warning SSDOC-BEH-001 [structure] (-10): scenario 'leaves on-CPU absent when only edges were recorded' has no visible step flow
  why: Ordered visible actions make the manual operable.
  improve: Add ordered step("...") calls for meaningful actions.
01_unit/lib/common/trace/observer_perf_metrics_v1_spec.spl:103:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'attaches sampler on-CPU totals only to functions the edges saw' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/lib/common/trace/observer_perf_metrics_v1_spec.spl:126:1: warning SSDOC-BEH-001 [structure] (-10): scenario 'is empty for an empty stream' has no visible step flow
  why: Ordered visible actions make the manual operable.
  improve: Add ordered step("...") calls for meaningful actions.
01_unit/lib/common/trace/observer_perf_metrics_v1_spec.spl:132:1: warning SSDOC-BEH-001 [structure] (-10): scenario 'is final when every entry exits and nothing was lost' has no visible step flow
  why: Ordered visible actions make the manual operable.
  improve: Add ordered step("...") calls for meaningful actions.
01_unit/lib/common/trace/observer_perf_metrics_v1_spec.spl:148:1: warning SSDOC-BEH-001 [structure] (-10): scenario 'is unmatched when an exit arrives without its entry' has no visible step flow
  why: Ordered visible actions make the manual operable.
  improve: Add ordered step("...") calls for meaningful actions.
doc/06_spec/01_unit/lib/common/trace/observer_perf_metrics_v1_spec.md:1:1: advice SSDOC-MNT-005 [maintainability] (-10): generated manual lacks verification or troubleshooting guidance
  why: Operators need recovery and evidence interpretation guidance.
  improve: Author verification and recovery facts in SSpec and regenerate.
doc/06_spec/01_unit/lib/common/trace/observer_perf_metrics_v1_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: purpose, audience, scope, assumptions/preconditions, primary workflow, evidence, unsupported/limitations, recovery/troubleshooting
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
