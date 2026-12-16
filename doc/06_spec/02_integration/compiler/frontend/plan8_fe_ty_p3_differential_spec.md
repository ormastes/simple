# Plan 8 Wave 3 Frontend / HIR / Type / Effect P1-vs-P3 Differential Integration Spec

> Compiles and executes one consolidated multi-contract fixture covering lexical

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 1 | 1 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Plan 8 Wave 3 Frontend / HIR / Type / Effect P1-vs-P3 Differential Integration Spec

Compiles and executes one consolidated multi-contract fixture covering lexical

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/02_integration/compiler/frontend/plan8_fe_ty_p3_differential_spec.spl` |
| Updated | 2026-12-14 |
| Generator | `simple spipe-docgen` (Simple) |

Compiles and executes one consolidated multi-contract fixture covering lexical
UTF-8 escapes, precedence, comparison chains, ADT/Option matching, copy/value
semantics, generic dispatch, and arithmetic boundaries through both
`P1-seed-interpreter` and `P3-llvm-aot` (`rc.75`).

## Scenarios

### Plan 8 Wave 3 FE/HIR/TY/EF P1 vs P3 Differential Parity

#### matches exact semantic oracle across P1-seed-interpreter and P3-llvm-aot

- Run consolidated FE/HIR/TY/EF source fixture through P1 and P3 rc.75
   - Expected: report.mismatch_reason equals ``
   - Expected: report.parity_ok is true
   - Expected: report.outcomes.len() equals `2`
   - Expected: report.outcomes[0].engine_id equals `P1-seed-interpreter`
   - Expected: report.outcomes[1].engine_id equals `P3-llvm-aot`
   - Expected: report.outcomes[0].binary_sha256.len() equals `64`
   - Expected: report.outcomes[1].binary_sha256.len() equals `64`
   - Expected: report.outcomes[1].artifact_sha256.len() equals `64`


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Run consolidated FE/HIR/TY/EF source fixture through P1 and P3 rc.75")
val expected_stdout = "prec=14|cmp=true|sh=47|op1=125|op2=-1|pick=14|copy=11:16|esc=a:b"
val engines = default_p1_p3_engines_v1()
val report = run_differential_source_v1(_fe_diff_fixture_source(), 0, expected_stdout, engines)
expect(report.mismatch_reason).to_equal("")
expect(report.parity_ok).to_equal(true)
expect(report.outcomes.len()).to_equal(2)
expect(report.outcomes[0].engine_id).to_equal("P1-seed-interpreter")
expect(report.outcomes[1].engine_id).to_equal("P3-llvm-aot")
expect(report.outcomes[0].binary_sha256.len()).to_equal(64)
expect(report.outcomes[1].binary_sha256.len()).to_equal(64)
expect(report.outcomes[1].artifact_sha256.len()).to_equal(64)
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
