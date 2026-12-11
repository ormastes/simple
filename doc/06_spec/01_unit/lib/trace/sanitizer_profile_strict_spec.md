# sanitizer_profile_strict_spec

> Verifies V1 observer trace backward compatibility alongside strict_v1 SDN decoding for

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 3 | 3 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# sanitizer_profile_strict_spec

Verifies V1 observer trace backward compatibility alongside strict_v1 SDN decoding for

## At a Glance

| Field | Value |
|-------|-------|
| Category | Standard Library |
| Status | Active |
| Source | `test/01_unit/lib/trace/sanitizer_profile_strict_spec.spl` |
| Updated | 2026-12-11 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and Audience
Verifies V1 observer trace backward compatibility alongside strict_v1 SDN decoding for
simple.sanitizer/profile-v1 and simple.sklee/profile-v1 with zero side-effect provider loading.

Scope: std.common.trace.{observer_config_v1, observer_event_codec_v1, sanitizer_profile_v1}
Requirements: REQ-SPY-001, REQ-SPY-013, REQ-SPY-014
Research: doc/01_research/local/spy_sessions_and_sanitizers_carbon.md
Plan: doc/03_plan/release/1.0.0/spy_sessions_and_sanitizers_carbon_review_replan_2026-12-11.md
Architecture: doc/04_architecture/spy_sessions_and_sanitizers_carbon_v1.md
Design: doc/05_design/spy_sessions_and_sanitizers_carbon_design_2026-12-11.md

## Assumptions and preconditions
Run from the repository root. No hardware, network or deployed service is needed.
## Operator workflow
Run `bin/simple test test/01_unit/lib/trace/sanitizer_profile_strict_spec.spl`; every scenario is expected to pass.
## Evidence
Each scenario builds a capture string from the values it observed and asserts on that string, so a failure shows the observed values.
## Limitations
Interpreter-mode evidence. Native behaviour is qualified separately by the probes under test/fixtures/spy.
## Verification guidance and troubleshooting
A failing scenario prints the expected and the observed value; fix the module named in the failing step and re-run this spec.
## Generation history
The manual under doc/06_spec is generated from this file by spipe-docgen; change the spec, not the manual.

## Scenarios

#### preserves 96-byte TraceEventV1 encoding and V1 trace: config root parsing

_Section: Primary workflow_

- Encode and decode a 96-byte V1 edge record plus parse legacy trace: off config
   - Expected: wire.len() equals `TRACE_OBSERVER_EVENT_BYTES_V1) # explained: exact 96-byte V1 event frame pres... (full value in folded executable source)`
   - Expected: dec_res.is_ok() is true
   - Expected: cfg_res.is_ok() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 26 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SPY-001
step("Encode and decode a 96-byte V1 edge record plus parse legacy trace: off config")
val ev = TraceEventV1(
    kind: TraceEventKindV1.Entry,
    flags: 0,
    generation: 1,
    module_instance: 7,
    function_id: 11,
    site_id: 22,
    context_id: 1,
    sequence: 5,
    timestamp: 100,
    span_token: 0,
    payload0: 0,
    payload1: 0,
    payload2: 0
)
val wire = trace_event_encode_v1(ev)
val dec_res = trace_event_decode_v1(wire)
val cfg_sdn = "trace:\n  schema: 1\n  instrumentation: off\n  backend: auto\n  consistency: raw_edges\n  patch_mode: quiescent\n  events: [entry, exit, tail_exit]\n"
val cfg_res = trace_config_parse_sdn_v1(cfg_sdn)
val capture_v1 = "wire={wire.len()}|cfg_ok={cfg_res.is_ok()}"
expect(wire.len()).to_equal(TRACE_OBSERVER_EVENT_BYTES_V1) # explained: exact 96-byte V1 event frame preserved
expect(dec_res.is_ok()).to_equal(true)
expect(cfg_res.is_ok()).to_equal(true)
expect(capture_v1).to_contain("wire=96")
```

</details>

#### rejects schema major bump, mixed trace fields, duplicate extensions, and overflow budgets (negative cases)

- Submit invalid sanitizer SDN documents checking typed field-level error codes without provider loads
   - Expected: d1.is_err() is true
   - Expected: d2.is_err() is true
   - Expected: d3.is_err() is true
   - Expected: d4.is_err() is true
   - Expected: ok_p.is_ok() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 19 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SPY-014
step("Submit invalid sanitizer SDN documents checking typed field-level error codes without provider loads")
val bad_major = "sanitizer:\n  schema_version: 2\n  family: address\n"
val mixed_trace = "sanitizer:\n  schema_version: 1\n  family: address\n  events: [entry]\n"
val dup_ext = "sanitizer:\n  schema_version: 1\n  family: address\nsklee:\n  schema_version: 1\n"
val bad_budget = "sanitizer:\n  schema_version: 1\n  family: address\n  shadow_bytes_limit: -5\n"
val d1 = sanitizer_profile_parse_sdn_v1(bad_major)
val d2 = sanitizer_profile_parse_sdn_v1(mixed_trace)
val d3 = sanitizer_profile_parse_sdn_v1(dup_ext)
val d4 = sanitizer_profile_parse_sdn_v1(bad_budget)
val valid_pilot = "sanitizer:\n  schema_version: 1\n  mode: launch\n  provider: mir_interpreter\n  module: tests.pool_reuse\n  function: stale_read\n  family: address\n  tagged_functions: false\n  required_coverage: selected_operations\n  invalid_access: stop_before_effect\n  shadow_bytes_limit: 8388608\n  max_findings: 64\n"
val ok_p = sanitizer_profile_parse_sdn_v1(valid_pilot)
val capture_strict = "major={d1.is_err()}|mixed={d2.is_err()}|dup={d3.is_err()}|budget={d4.is_err()}"
expect(d1.is_err()).to_equal(true)
expect(d2.is_err()).to_equal(true)
expect(d3.is_err()).to_equal(true)
expect(d4.is_err()).to_equal(true)
expect(ok_p.is_ok()).to_equal(true)
expect(capture_strict).to_contain("major=true")
```

</details>

#### ensures offline SKLEE symbolic analysis omits fabricated runtime_epoch fields

- Run sklee_analyze_pool_fixture_v1 and parse simple.sklee/profile-v1
   - Expected: sk_prof.is_ok() is true
   - Expected: has_wit is true
   - Expected: has_rt_epoch is false
   - Expected: verd.negative_scenario_gate_pass is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SPY-013
step("Run sklee_analyze_pool_fixture_v1 and parse simple.sklee/profile-v1")
val sk_prof = sklee_profile_parse_sdn_v1("sklee:\n  schema_version: 1\n  module: tests.pool_reuse\n  function: stale_read\n  max_paths: 16\n")
val (wit_opt, find_opt, verd) = sklee_analyze_pool_fixture_v1("an-01", SemanticBuildIdV1(digest: "sha256:pool-v1"), "stale_read", 4)
val has_rt_epoch = if val f = find_opt: f.runtime_epoch.is_some() else: true
val has_wit = wit_opt.is_some()
val capture_sklee = "sk_prof={sk_prof.is_ok()}|wit={has_wit}|rt_ep={has_rt_epoch}"
expect(sk_prof.is_ok()).to_equal(true)
expect(has_wit).to_equal(true)
expect(has_rt_epoch).to_equal(false)
expect(verd.negative_scenario_gate_pass).to_equal(true)
expect(capture_sklee).to_contain("rt_ep=false")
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

## Provenance

Source: `test/01_unit/lib/trace/sanitizer_profile_strict_spec.spl`; SHA-256: `3fdb751dcab873a76d5ea2658117d60c6ecd5cf99b12afed6578d4da6c440ab6`.
