# Formal Model Registry & Verify CLI Dispatch Specification

> Verifies that `app.verify.model_registry` registers all canonical Plan 8 TLA+ and Lean 4 model IDs with zero duplicates, and that `src/app/verify/main.spl` fails closed on unknown model IDs or unsupported backends instead of returning exit 0.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 3 | 3 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Formal Model Registry & Verify CLI Dispatch Specification

Verifies that `app.verify.model_registry` registers all canonical Plan 8 TLA+ and Lean 4 model IDs with zero duplicates, and that `src/app/verify/main.spl` fails closed on unknown model IDs or unsupported backends instead of returning exit 0.

## At a Glance

| Field | Value |
|-------|-------|
| Feature IDs | #PLAN8-W1 |
| Category | Tooling |
| Status | Active |
| Requirements | doc/03_plan/release/1.0.0/plan8_compiler_interpreter_verification_completion_2026-12-14.md |
| Plan | doc/03_plan/release/1.0.0/plan8_compiler_interpreter_verification_carbon_review_replan_2026-12-14.md |
| Design | doc/05_design/compiler/compiler_interpreter_verification_completion_carbon_2026-12-14.md |
| Research | N/A |
| Source | `test/01_unit/compiler/verify/model_registry_and_cli_spec.spl` |
| Updated | 2026-12-14 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview
Verifies that `app.verify.model_registry` registers all canonical Plan 8 TLA+ and
Lean 4 model IDs with zero duplicates, and that `src/app/verify/main.spl` fails
closed on unknown model IDs or unsupported backends instead of returning exit 0.

## Examples
```simple
val reg = find_registered_formal_model_v1("compiler.short_borrow_lease")
expect(reg.is_some()).to_equal(true)
```

## Scenarios

### Formal Model Registry & Verify CLI Dispatch
_## Registry & Fail-Closed CLI Controls_

#### registers unique TLA+ and Lean 4 model IDs with valid target paths

- Inspect all registered formal models for uniqueness
   - Expected: seen_ids does not contain `m.model_id`
   - Expected: file_exists(m.cfg_or_root) is true
   - Expected: tla_count equals `16`


<details>
<summary>Executable SSpec</summary>

Runnable source: 18 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Inspect all registered formal models for uniqueness")
val models = registered_formal_models_v1()
expect(models.len()).to_be_greater_than(25)
var seen_ids: [text] = []
var tla_count = 0
var lean_count = 0
for m in models:
    expect(seen_ids.contains(m.model_id)).to_equal(false)
    seen_ids.push(m.model_id)
    if m.backend == "tla":
        tla_count = tla_count + 1
    elif m.backend == "lean":
        lean_count = lean_count + 1
        expect(file_exists(m.cfg_or_root)).to_equal(true)
    else:
        fail("unexpected backend: " + m.backend)
expect(tla_count).to_equal(16)
expect(lean_count).to_be_greater_than(15)
```

</details>

#### rejects unknown formal models and unsupported backends with nonzero exit

- Run verify CLI with unknown --model and unsupported --backend
   - Expected: bin != "" is true
   - Expected: rc1 as i64 equals `2`
   - Expected: rc2 as i64 equals `2`


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Run verify CLI with unknown --model and unsupported --backend")
val bin = resolve_p1_seed_binary_v1()
expect(bin != "").to_equal(true)
val (out1, err1, rc1) = process_run_timeout(bin, ["run", "src/app/verify/main.spl", "--", "--model", "compiler.nonexistent_model_plan8"], 120000)
expect(rc1 as i64).to_equal(2)
expect(err1).to_contain("unknown formal model")

val (out2, err2, rc2) = process_run_timeout(bin, ["run", "src/app/verify/main.spl", "--", "--backend", "coq", "--model", "build.runner"], 120000)
expect(rc2 as i64).to_equal(2)
expect(err2).to_contain("unsupported verification backend")
```

</details>

#### reports truthful ToolUnavailable when --exec-tlc lacks tla2tools.jar

- Invoke run_verify_exec_tlc with missing jar path
   - Expected: res.exit_code equals `2`
   - Expected: res.all_passed is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Invoke run_verify_exec_tlc with missing jar path")
val res = run_verify_exec_tlc(VerifyTlcRunRequest(model_selector: "compiler.short_borrow_lease", tlc_jar_override: "/nonexistent/plan8/tla2tools.jar"))
expect(res.exit_code).to_equal(2)
expect(res.all_passed).to_equal(false)
expect(res.summary).to_start_with("TLC unavailable")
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


## Related Documentation

- **Requirements:** `doc/03_plan/release/1.0.0/plan8_compiler_interpreter_verification_completion_2026-12-14.md`
- **Plan:** `doc/03_plan/release/1.0.0/plan8_compiler_interpreter_verification_carbon_review_replan_2026-12-14.md`
- **Design:** `doc/05_design/compiler/compiler_interpreter_verification_completion_carbon_2026-12-14.md`


</details>
