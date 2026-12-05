# TUI text and tracing Usage contracts

> Library maintainers verify that two advertised Usage examples call their

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 2 | 2 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# TUI text and tracing Usage contracts

Library maintainers verify that two advertised Usage examples call their

## At a Glance

| Field | Value |
|-------|-------|
| Category | Standard Library |
| Status | Active |
| Source | `test/01_unit/lib/nogc_sync_mut/tui_tracing_usage_contracts_spec.spl` |
| Updated | 2026-11-30 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience

Library maintainers verify that two advertised Usage examples call their
implemented APIs with valid argument and optional-value contracts.

## Assumptions and preconditions

Run from the repository root with SIMPLE_BINARY selecting the compiler and
SIMPLE_LIB its source tree. The host temporary directory must be writable.
Text rendering is checked as returned styled rows; no terminal device or
network collector is required.

## Traceability and operator workflow

REQ-SSPEC-UNIT covers the actual source-extracted text-widget and tracing
Usage examples. Run `simple test test/01_unit/lib/nogc_sync_mut/tui_tracing_usage_contracts_spec.spl --no-db --no-session-daemon --mode=interpreter`.

## Verification and evidence

Execute each Usage after its complete owner source, matching the canonical
same-file doctest composition. Verify five text rows with the expected
padded content and green style. Verify the complete parsed trace ID,
parent/child link and exported span data; the original invalid ellipsis
header must remain rejected. Child sentinels follow all value oracles.

## Unsupported behavior and limitations

No renderer or tracing implementation changes are required. These examples
do not qualify a live terminal, network export, native runtime, full tracing
protocol compliance, or MC/DC probe coverage.

## Troubleshooting and generation history

An arity error means the widget state was not constructed before rendering.
A None receiver means the header or optional-result handling regressed.
Inspect retained child diagnostics rather than relaxing the working APIs.
Authored on 2026-11-30 for tui_text_usage_widget_arity_2026_11_30 and
tracing_usage_invalid_traceparent_2026_11_30.

## Scenarios

### TUI text and tracing Usage contracts

#### renders the real text-widget example through its widget-state API

- Execute the actual text Usage and inspect styled rendered rows


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-UNIT
step("Execute the actual text Usage and inspect styled rendered rows")
val oracles = "expect(lines.len()).to_equal(5)\n" +
    "expect(lines[0].segments.len()).to_equal(1)\n" +
    "expect(lines[0].segments[0].content.trim()).to_equal(\"Hello, world!\")\n" +
    "expect(lines[0].segments[0].content.len()).to_equal(40)\n" +
    "expect(lines[0].segments[0].style.fg).to_equal(COLOR_GREEN)\n" +
    "expect(lines[4].segments[0].content.trim()).to_equal(\"\")\n"
verify_tui_tracing_usage("src/lib/nogc_sync_mut/tui/widgets/text.spl", "text", oracles)
```

</details>

#### executes the real tracing example with a valid unwrapped context

- Execute the actual tracing Usage and verify propagation and exports


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-UNIT
step("Execute the actual tracing Usage and verify propagation and exports")
val oracles = "expect(trace_id_to_hex(ctx.trace_id)).to_equal(\"0123456789abcdef0123456789abcdef\")\n" +
    "expect(trace_id_to_hex(child.trace_id)).to_equal(trace_id_to_hex(ctx.trace_id))\n" +
    "expect(child.parent_span_id.unwrap().value).to_equal(ctx.span_id.value)\n" +
    "expect(span.status).to_equal(\"ok\")\n" +
    "expect(exporter.spans.len()).to_equal(1)\n" +
    "expect(json).to_start_with(\"[\")\nexpect(json).to_contain(\"handle_request\")\n" +
    "expect(otlp_json).to_contain(\"resourceSpans\")\nexpect(otlp_json).to_contain(\"scopeSpans\")\n" +
    "expect(otlp_json).to_contain(\"my-service\")\nexpect(otlp_json).to_contain(\"http.method\")\n" +
    "expect(TraceContext.from_traceparent(\"00-abc...def-1234...5678-01\").is_none()).to_equal(true)\n"
verify_tui_tracing_usage("src/lib/nogc_sync_mut/web_framework/tracing.spl", "tracing", oracles)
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

- `REQ-SSPEC-UNIT`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `f9d51927fdd97a77cf3992bfc9036f7323e79990d27c2c79d68f598df12540b4`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `f9d51927fdd97a77cf3992bfc9036f7323e79990d27c2c79d68f598df12540b4`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `f9d51927fdd97a77cf3992bfc9036f7323e79990d27c2c79d68f598df12540b4`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **92/100**; effective score: **92/100**; blockers: **0**.

SSpec documentization score: 92/100
source: 01_unit/lib/nogc_sync_mut/tui_tracing_usage_contracts_spec.spl
mirror: doc/06_spec/01_unit/lib/nogc_sync_mut/tui_tracing_usage_contracts_spec.md (current)
findings: 5 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=80 coverage=80 maintainability=75
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
01_unit/lib/nogc_sync_mut/tui_tracing_usage_contracts_spec.spl:1:1: advice SSDOC-COV-001 [coverage] (-20): the authored requirement defines adverse behavior but no adverse scenario is named
  why: Specifications should explain behavior outside the happy path.
  improve: Add adverse-path scenarios required by the source, or record a reasoned suppression.
01_unit/lib/nogc_sync_mut/tui_tracing_usage_contracts_spec.spl:1:1: advice SSDOC-MNT-001 [maintainability] (-15): multiple scenarios form a flat, unfolded presentation
  why: Long flat dumps obscure the primary workflow.
  improve: Group secondary detail and keep the primary workflow visible.
01_unit/lib/nogc_sync_mut/tui_tracing_usage_contracts_spec.spl:1:1: advice SSDOC-MNT-007 [maintainability] (-10): research, plan, architecture, or design metadata links are incomplete
  why: Reviewers need selected lifecycle evidence, not inferred project state.
  improve: Link the selected lifecycle artifacts or configure a reasoned scope suppression.
01_unit/lib/nogc_sync_mut/tui_tracing_usage_contracts_spec.spl:71:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'renders the real text-widget example through its widget-state API' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/lib/nogc_sync_mut/tui_tracing_usage_contracts_spec.spl:82:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'executes the real tracing example with a valid unwrapped context' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
<!-- sspec-maintain:scorecard:end -->
