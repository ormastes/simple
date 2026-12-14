# Portable Mutation Check Harness Specification

> Verifies that `compiler.tools.verify.mutation_check_harness.run_one_check` executes portably on the current host (respecting `SIMPLE_BINARY` instead of hardcoded Linux paths), detects live oracle failures under sabotage, and restores the target file byte-for-byte.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 2 | 2 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Portable Mutation Check Harness Specification

Verifies that `compiler.tools.verify.mutation_check_harness.run_one_check` executes portably on the current host (respecting `SIMPLE_BINARY` instead of hardcoded Linux paths), detects live oracle failures under sabotage, and restores the target file byte-for-byte.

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
| Source | `test/01_unit/compiler/verify/mutation_check_portable_spec.spl` |
| Updated | 2026-12-14 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview
Verifies that `compiler.tools.verify.mutation_check_harness.run_one_check` executes
portably on the current host (respecting `SIMPLE_BINARY` instead of hardcoded Linux paths),
detects live oracle failures under sabotage, and restores the target file byte-for-byte.

## Examples
```simple
val outcome = run_one_check(check)
expect(outcome.mutation_live).to_equal(true)
```

## Scenarios

### Portable Mutation Check Harness
_## Sabotage Detection & Byte-Identical Restoration_

#### proves a live oracle by going red under sabotage and restoring original source

- Create isolated temp target and SSpec oracle
   - Expected: file_write(target_path, original_src) is true
   - Expected: file_write(spec_path, spec_src) is true
   - Expected: seed_bin != "" is true
- Run positive -> sabotage -> revert cycle via run_one_check
   - Expected: out.snippet_occurrences equals `1`
   - Expected: out.positive.exit_code equals `0`
   - Expected: out.mutation_live is true
   - Expected: out.revert.exit_code equals `0`
   - Expected: file_read(target_path) equals `original_src`


<details>
<summary>Executable SSpec</summary>

Runnable source: 41 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Create isolated temp target and SSpec oracle")
val scope = match secure_temp_dir(get_temp_dir(), "plan8-mut-"):
    Ok(p): p.replace("\\", "/")
    Err(reason):
        fail("temp dir failed: " + reason)
        return
val target_path = scope + "/target.spl"
val spec_path = scope + "/oracle_spec.spl"
val original_src = "fn is_guarded() -> bool:\n    true\n"
val sabotaged_src = "fn is_guarded() -> bool:\n    false\n"
expect(file_write(target_path, original_src)).to_equal(true)

val imp_line = "use std.nogc_sync_mut.io.file_ops." + "{" + "file_read" + "}"
val spec_src = "use std.spec\n" + imp_line + "\ndescribe \"temp oracle\":\n    it \"checks guarded content\":\n        val cur = file_read(\"" + target_path + "\")\n        expect(cur).to_contain(\"    true\")\n"
expect(file_write(spec_path, spec_src)).to_equal(true)

val prev_bin = env_get("SIMPLE_BINARY")
val seed_bin = resolve_p1_seed_binary_v1()
expect(seed_bin != "").to_equal(true)
env_set("SIMPLE_BINARY", seed_bin)

step("Run positive -> sabotage -> revert cycle via run_one_check")
val chk = MutationCheck(
    req_id: "PLAN8-MUT-01",
    name: "temp target oracle detects sabotage",
    target_file: target_path,
    spec_path: spec_path,
    positive_snippet: original_src,
    sabotage_snippet: sabotaged_src
)
val out = run_one_check(chk)
env_set("SIMPLE_BINARY", prev_bin)

expect(out.snippet_occurrences).to_equal(1)
expect(out.positive.exit_code).to_equal(0)
expect(out.sabotage.exit_code).to_be_greater_than(0)
expect(out.mutation_live).to_equal(true)
expect(out.revert.exit_code).to_equal(0)
expect(file_read(target_path)).to_equal(original_src)

val _rm = dir_remove_all(scope)
```

</details>

#### aborts safely without mutating target when positive_snippet is absent

- Verify zero-occurrence guard prevents silent no-op sabotage
   - Expected: file_write(target_path, original_src) is true
   - Expected: out.snippet_occurrences equals `0`
   - Expected: out.mutation_live is false
   - Expected: file_read(target_path) equals `original_src`


<details>
<summary>Executable SSpec</summary>

Runnable source: 22 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Verify zero-occurrence guard prevents silent no-op sabotage")
val scope = match secure_temp_dir(get_temp_dir(), "plan8-mut-neg-"):
    Ok(p): p.replace("\\", "/")
    Err(reason):
        fail("temp dir failed: " + reason)
        return
val target_path = scope + "/target.spl"
val original_src = "fn intact() -> bool:\n    true\n"
expect(file_write(target_path, original_src)).to_equal(true)
val chk = MutationCheck(
    req_id: "PLAN8-MUT-02",
    name: "stale snippet aborts safely",
    target_file: target_path,
    spec_path: scope + "/missing_spec.spl",
    positive_snippet: "fn missing_fn() -> bool:\n    true\n",
    sabotage_snippet: "fn missing_fn() -> bool:\n    false\n"
)
val out = run_one_check(chk)
expect(out.snippet_occurrences).to_equal(0)
expect(out.mutation_live).to_equal(false)
expect(file_read(target_path)).to_equal(original_src)
val _rm = dir_remove_all(scope)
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
