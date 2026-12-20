# Default compile path awaits the async parse node

> Purpose: The compiler driver's default parse of a source file (the path

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 2 | 2 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Default compile path awaits the async parse node

Purpose: The compiler driver's default parse of a source file (the path

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/driver/driver_parse_async_v1_spec.spl` |
| Updated | 2026-11-28 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Purpose: The compiler driver's default parse of a source file (the path
`compile_file` takes) now asks for the module as a Future and awaits it. This
manual states that the awaited module is the one the driver's selected frontend
returns directly, so default behaviour is unchanged.
Audience: compiler-driver engineers.

## What the reader can rely on
- `driver_parse_async_v1(driver, source)` returns the selected frontend parse
  of `source` as a Future that is already resolved.
- `parse_retained_source_with_observation_v1(driver, source, None)`, the call
  the default retained parse loop makes for every source, awaits that Future
  and returns its value.
- Oracle for "unchanged": a second driver built from the same options parses
  the same source through `parse_full_frontend_selected_v1` directly; the two
  modules agree on name, declared functions in order, and declared structs.

## Compatibility and limitations
Design step: section 19, row S1-1, of
doc/05_design/compiler/cache/pseudo_immutable_cache_async_build_design.md.
Plan: doc/03_plan/compiler/cache/pseudo_immutable_cache_impl_plan.md.
Concurrency rule: doc/04_architecture/language/concurrency/concurrency_architecture.md.
The scenarios run the driver in its default (non-AOT) mode under the
interpreter; the AOT transient-scope route and native code generation of the
Future are not exercised here.

## Scenarios

### Default driver parse through the async node

#### when the default retained loop parses a source

#### returns the module the selected frontend returns directly

- Parse the fixture through the default-path call, with no observation receipt
- Parse the same fixture directly with the selected frontend on a second driver
- Observe that the two modules agree
   - Expected: parsed.is_ok() is true
   - Expected: got.name equals `want.name`
   - Expected: got.function_order equals `want.function_order`
   - Expected: got.function_order equals `["one", "two"]`
   - Expected: got.structs.has("P") equals `want.structs.has("P")`
   - Expected: got.structs.has("P") is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Parse the fixture through the default-path call, with no observation receipt")
val parsed = parse_retained_source_with_observation_v1(default_driver(), fixture_source(), None)
step("Parse the same fixture directly with the selected frontend on a second driver")
val want = direct_parse()
step("Observe that the two modules agree")
expect(parsed.is_ok()).to_equal(true)
val got = parsed.unwrap()
expect(got.name).to_equal(want.name)
expect(got.function_order).to_equal(want.function_order)
expect(got.function_order).to_equal(["one", "two"])
expect(got.structs.has("P")).to_equal(want.structs.has("P"))
expect(got.structs.has("P")).to_equal(true)
```

</details>

#### when a caller asks the driver for the parse as a Future

#### the Future is already resolved and carries the same module

- Request the parse of the fixture as a Future
- Observe that it is resolved, then await it
   - Expected: future.is_ready() is true
   - Expected: parsed.is_ok() is true
   - Expected: parsed.unwrap().function_order equals `direct_parse().function_order`


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Request the parse of the fixture as a Future")
val future = driver_parse_async_v1(default_driver(), fixture_source())
step("Observe that it is resolved, then await it")
expect(future.is_ready()).to_equal(true)
val parsed = await_now(future)
expect(parsed.is_ok()).to_equal(true)
expect(parsed.unwrap().function_order).to_equal(direct_parse().function_order)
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

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `3dcf81ce3fe1bd5a8a75c66d61071fc9c4c37c1837e8775523955a563bb30cd5`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `3dcf81ce3fe1bd5a8a75c66d61071fc9c4c37c1837e8775523955a563bb30cd5`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `3dcf81ce3fe1bd5a8a75c66d61071fc9c4c37c1837e8775523955a563bb30cd5`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **90/100**; effective score: **90/100**; blockers: **0**.

SSpec documentization score: 90/100
source: 01_unit/compiler/driver/driver_parse_async_v1_spec.spl
mirror: doc/06_spec/01_unit/compiler/driver/driver_parse_async_v1_spec.md (current)
findings: 6 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=80 evidence=80 coverage=100 maintainability=60
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
01_unit/compiler/driver/driver_parse_async_v1_spec.spl:1:1: advice SSDOC-MNT-007 [maintainability] (-10): research, plan, architecture, or design metadata links are incomplete
  why: Reviewers need selected lifecycle evidence, not inferred project state.
  improve: Link the selected lifecycle artifacts or configure a reasoned scope suppression.
01_unit/compiler/driver/driver_parse_async_v1_spec.spl:1:1: warning SSDOC-TRC-001 [traceability] (-20): no implemented requirement identity
  why: Stable requirement identity connects intent, implementation, and evidence.
  improve: Bind scenarios to stable selected REQ identities.
01_unit/compiler/driver/driver_parse_async_v1_spec.spl:57:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'returns the module the selected frontend returns directly' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/compiler/driver/driver_parse_async_v1_spec.spl:72:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'the Future is already resolved and carries the same module' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
doc/06_spec/01_unit/compiler/driver/driver_parse_async_v1_spec.md:1:1: advice SSDOC-MNT-005 [maintainability] (-10): generated manual lacks verification or troubleshooting guidance
  why: Operators need recovery and evidence interpretation guidance.
  improve: Author verification and recovery facts in SSpec and regenerate.
doc/06_spec/01_unit/compiler/driver/driver_parse_async_v1_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: assumptions/preconditions, primary workflow, traceability, evidence, recovery/troubleshooting
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
