# Engine Differential Execution Runner Integration Specification

> Executes real differential comparisons between `P1-seed-interpreter` and the admitted pure-Simple `P3-llvm-aot` compiler (`rc.75 native-build`), capturing producer/artifact SHA-256 digests and verifying fail-closed rejection on oracle mismatch or missing engine binary.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 2 | 2 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Engine Differential Execution Runner Integration Specification

Executes real differential comparisons between `P1-seed-interpreter` and the admitted pure-Simple `P3-llvm-aot` compiler (`rc.75 native-build`), capturing producer/artifact SHA-256 digests and verifying fail-closed rejection on oracle mismatch or missing engine binary.

## At a Glance

| Field | Value |
|-------|-------|
| Feature IDs | #PLAN8-W1 |
| Category | Compiler |
| Status | Active |
| Requirements | doc/03_plan/release/1.0.0/plan8_compiler_interpreter_verification_completion_2026-12-14.md |
| Plan | doc/03_plan/release/1.0.0/plan8_compiler_interpreter_verification_carbon_review_replan_2026-12-14.md |
| Design | doc/05_design/compiler/compiler_interpreter_verification_completion_carbon_2026-12-14.md |
| Research | N/A |
| Source | `test/02_integration/compiler/verify/engine_differential_runner_spec.spl` |
| Updated | 2026-12-14 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview
Executes real differential comparisons between `P1-seed-interpreter` and the
admitted pure-Simple `P3-llvm-aot` compiler (`rc.75 native-build`), capturing
producer/artifact SHA-256 digests and verifying fail-closed rejection on oracle
mismatch or missing engine binary.

## Examples
```simple
val report = run_differential_source_v1(src, 0, "sum=15", default_p1_p3_engines_v1())
expect(report.parity_ok).to_equal(true)
```

## Scenarios

### Engine Differential Execution Runner
_## Real P1-seed-interpreter vs P3-llvm-aot Differential Parity_

#### matches independent oracle and pairwise parity across P1 interpreter and P3 native LLVM

- Run canonical arithmetic and branch fixture on P1 interpreter and P3 native-build
   - Expected: report.mismatch_reason equals ``
   - Expected: report.parity_ok is true
   - Expected: report.outcomes.len() equals `2`
   - Expected: report.outcomes[0].binary_sha256.len() equals `64`
   - Expected: report.outcomes[1].binary_sha256.len() equals `64`
   - Expected: report.outcomes[1].artifact_sha256.len() equals `64`
   - Expected: report.outcomes[0].normalized_stdout equals `sum=45`
   - Expected: report.outcomes[1].normalized_stdout equals `sum=45`


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Run canonical arithmetic and branch fixture on P1 interpreter and P3 native-build")
val source = "fn step_val(n: i64) -> i64:\n    if n > 0:\n        n * 3\n    else:\n        0\n\nfn main() -> i64:\n    var acc = 0\n    var i = 1\n    while i <= 5:\n        acc = acc + step_val(i)\n        i = i + 1\n    print(\"sum=\" + acc.to_text())\n    0\n"
val engines = default_p1_p3_engines_v1()
val report = run_differential_source_v1(source, 0, "sum=45", engines)
expect(report.mismatch_reason).to_equal("")
expect(report.parity_ok).to_equal(true)
expect(report.outcomes.len()).to_equal(2)
expect(report.outcomes[0].binary_sha256.len()).to_equal(64)
expect(report.outcomes[1].binary_sha256.len()).to_equal(64)
expect(report.outcomes[1].artifact_sha256.len()).to_equal(64)
expect(report.outcomes[0].normalized_stdout).to_equal("sum=45")
expect(report.outcomes[1].normalized_stdout).to_equal("sum=45")
```

</details>

#### fails closed when oracle expectations differ or engine binary is missing

- Verify wrong oracle and missing binary both fail parity without silent fallback
   - Expected: bad_oracle.parity_ok is false
   - Expected: missing_rep.parity_ok is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 19 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Verify wrong oracle and missing binary both fail parity without silent fallback")
val p1_only = [default_p1_p3_engines_v1()[0]]
val simple_src = "fn main() -> i64:\n    print(\"actual=7\")\n    0\n"
val bad_oracle = run_differential_source_v1(simple_src, 0, "actual=99", p1_only)
expect(bad_oracle.parity_ok).to_equal(false)
expect(bad_oracle.mismatch_reason).to_contain("oracle mismatch")

val missing_eng = [
    DiffEngineConfigV1(
        engine_id: "P3-missing",
        kind: "native-build",
        binary_path: "/nonexistent/simple-missing.exe",
        backend: "llvm",
        opt_level: "none"
    )
]
val missing_rep = run_differential_source_v1(simple_src, 0, "actual=7", missing_eng)
expect(missing_rep.parity_ok).to_equal(false)
expect(missing_rep.mismatch_reason).to_contain("engine binary missing")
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


## Related Documentation

- **Requirements:** `doc/03_plan/release/1.0.0/plan8_compiler_interpreter_verification_completion_2026-12-14.md`
- **Plan:** `doc/03_plan/release/1.0.0/plan8_compiler_interpreter_verification_carbon_review_replan_2026-12-14.md`
- **Design:** `doc/05_design/compiler/compiler_interpreter_verification_completion_carbon_2026-12-14.md`


</details>
