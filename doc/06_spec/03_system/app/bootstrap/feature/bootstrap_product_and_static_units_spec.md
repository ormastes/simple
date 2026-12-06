# bootstrap_product_and_static_units_spec

> Verifies the M1 Carbon-aligned bootstrap redesign foundation: (1) allowing

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 4 | 4 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# bootstrap_product_and_static_units_spec

Verifies the M1 Carbon-aligned bootstrap redesign foundation: (1) allowing

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Source | `test/03_system/app/bootstrap/feature/bootstrap_product_and_static_units_spec.spl` |
| Updated | 2026-12-06 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Verifies the M1 Carbon-aligned bootstrap redesign foundation: (1) allowing
`--mode one-binary` with `SIMPLE_NATIVE_LIBRARY_UNITS=1` to select static
archive units (`LibraryUnitBuildModeV1.StaticUnits`) while preserving default
`FlatObjects` and `--no-library-units` opt-outs, (2) typed `--product=`
selection and fail-closed validation in `scripts/bootstrap/bootstrap.shs`, and
(3) complete, categorized coverage of all `scripts/bootstrap/` files in
`doc/03_plan/infra/bootstrap/bootstrap_caller_inventory_2026-12-06.sdn`.
Intended for bootstrap maintainers, compiler driver engineers, and release
operators executing Milestone M1 on `release/1.0.0`.

## Operator workflow
Run this specification with the Simple test runner against the repository root:
`bin/simple test test/03_system/app/bootstrap/feature/bootstrap_product_and_static_units_spec.spl`

## Compatibility and limitations
Exercises `library_unit_select_build_mode_v1` in-process and runs live POSIX
`sh scripts/bootstrap/bootstrap.shs` dry-run and path-check probes without
building binaries or mutating protected bootstrap scripts in
`config/check/bootstrap_protected_scripts.sdn`.

## Verification guidance and troubleshooting
A failure in the mode-selection scenario indicates `library_unit_link_v1.spl`
either fell back to `FlatObjects` under `--mode one-binary` with
`SIMPLE_NATIVE_LIBRARY_UNITS=1` or violated `--no-library-units` / internal
linker / whole-program opt-outs. A failure in the `--product=` scenarios
indicates `scripts/bootstrap/bootstrap.shs` dropped `product=<val>` from
`PHASE_PLAN`/`PATH_SUMMARY` or failed to exit 2 on an unknown product. A
failure in the inventory scenario indicates missing protected scripts or
uncategorized rows in `bootstrap_caller_inventory_2026-12-06.sdn`.

## Scenarios

### Bootstrap M1 StaticUnits selector, typed --product=, and caller inventory

#### selects StaticUnits for --mode one-binary with SIMPLE_NATIVE_LIBRARY_UNITS=1 while preserving opt-outs

- Select build mode for --mode one-binary with SIMPLE_NATIVE_LIBRARY_UNITS=1
- Verify default one-binary, --no-library-units, internal linker, and whole-program remain FlatObjects
   - Exec capture: after_step
   - Evidence: execution result verified by 10 expected checks
   - Expected: env_static equals `static-units`
   - Expected: policy_static equals `static-units`
   - Expected: explicit_static equals `static-units`
   - Expected: env_bindings.mode.to_text() equals `static-units`
   - Expected: env_bindings.library_units_env equals `1`
   - Expected: env_bindings.stage3_dynlib_env equals `0`
   - Expected: default_flat equals `flat-objects`
   - Expected: no_units_flat equals `flat-objects`
   - Expected: internal_flat equals `flat-objects`
   - Expected: whole_prog_flat equals `flat-objects`


<details>
<summary>Executable SSpec</summary>

Runnable source: 32 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-BOOT-M1-001
step("Select build mode for --mode one-binary with SIMPLE_NATIVE_LIBRARY_UNITS=1")
val env_static = select_one_binary_mode(["--mode", "one-binary"], "1", "", "", "")
val policy_static = select_one_binary_mode(["--mode", "one-binary"], "1", "0", "", "")
val explicit_static = select_one_binary_mode(["--mode", "one-binary", LIBRARY_UNITS_FLAG_V1], "", "", "", "")
val env_bindings = library_unit_env_bindings_for_inputs_v1(LibraryUnitModeInputsV1(
    args: ["--mode", "one-binary"],
    build_mode: "one-binary",
    stage3_env: "",
    stage4_env: "1",
    stage3_dynlib_env: "",
    library_units_env: "1",
    whole_program_env: "",
    explicit_emit_mode: "",
    target_or_os: "linux",
    linker_env: ""
))
step("Verify default one-binary, --no-library-units, internal linker, and whole-program remain FlatObjects")
val default_flat = select_one_binary_mode(["--mode", "one-binary"], "", "", "", "")
val no_units_flat = select_one_binary_mode(["--mode", "one-binary", NO_LIBRARY_UNITS_FLAG_V1], "1", "", "", "")
val internal_flat = select_one_binary_mode(["--mode", "one-binary"], "1", "", "", "internal")
val whole_prog_flat = select_one_binary_mode(["--mode", "one-binary"], "1", "", "1", "")
expect(env_static).to_equal("static-units")
expect(policy_static).to_equal("static-units")
expect(explicit_static).to_equal("static-units")
expect(env_bindings.mode.to_text()).to_equal("static-units")
expect(env_bindings.library_units_env).to_equal("1")
expect(env_bindings.stage3_dynlib_env).to_equal("0")
expect(default_flat).to_equal("flat-objects")
expect(no_units_flat).to_equal("flat-objects")
expect(internal_flat).to_equal("flat-objects")
expect(whole_prog_flat).to_equal("flat-objects")
```

</details>

#### accepts all four typed --product values in bootstrap.shs --dry-run and --path-check

- Verify host PATH environment via app.io.mod facade before invoking shell probes
- Run bootstrap.shs --dry-run across slim-compiler, all-libs, all-tools, and all
   - Exec capture: after_step
   - Evidence: execution result verified by 2 expected checks
   - Expected: rc equals `0`
   - Expected: err equals ``
- Verify space-form --product and --path-check summary emit product=slim-compiler
   - Expected: sp_rc equals `0`
   - Expected: pc_rc equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 18 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-BOOT-M1-002
step("Verify host PATH environment via app.io.mod facade before invoking shell probes")
val path_env = env_get("PATH")
expect(path_env.len()).to_be_greater_than(0)
step("Run bootstrap.shs --dry-run across slim-compiler, all-libs, all-tools, and all")
for prod in ["slim-compiler", "all-libs", "all-tools", "all"]:
    val (out, err, rc) = run_bootstrap_probe(["--product=" + prod, "--dry-run"])
    expect(rc).to_equal(0)
    expect(out).to_contain("PHASE_PLAN|phase=4|product=" + prod + "|")
    expect(err).to_equal("")
step("Verify space-form --product and --path-check summary emit product=slim-compiler")
val (sp_out, _sp_err, sp_rc) = run_bootstrap_probe(["--product", "slim-compiler", "--dry-run"])
expect(sp_rc).to_equal(0)
expect(sp_out).to_contain("PHASE_PLAN|phase=4|product=slim-compiler|")
val (pc_out, _pc_err, pc_rc) = run_bootstrap_probe(["--product=slim-compiler", "--path-check"])
expect(pc_rc).to_equal(0)
expect(pc_out).to_contain("PATH_SUMMARY|script=bootstrap.shs|")
expect(pc_out).to_contain("|product=slim-compiler|")
```

</details>

#### fails closed with exit code 2 when bootstrap.shs receives an unknown --product value

- Run bootstrap.shs --product=bogus --dry-run
   - Exec capture: after_step
- Verify exit code 2, empty plan output, and clear stderr diagnostic
   - Expected: bad_rc equals `2`
   - Expected: bad_out equals ``


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-BOOT-M1-003
step("Run bootstrap.shs --product=bogus --dry-run")
val (bad_out, bad_err, bad_rc) = run_bootstrap_probe(["--product=bogus", "--dry-run"])
step("Verify exit code 2, empty plan output, and clear stderr diagnostic")
expect(bad_rc).to_equal(2)
expect(bad_out).to_equal("")
expect(bad_err).to_contain("--product must be")
expect(bad_err).to_contain("bogus")
```

</details>

#### catalogs bootstrap.shs, all protected scripts, and every scripts/bootstrap file with zero uncategorized rows

- Read the caller inventory SDN and protected scripts manifest
   - Expected: file_exists(INVENTORY_SDN_PATH) is true
   - Expected: file_exists(PROTECTED_SDN_PATH) is true
- Validate every inventory table row and confirm all protected bootstrap scripts are listed
   - Artifact capture: after_step
   - Evidence: artifact verified by 1 expected check
   - Expected: invalid_rows equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 17 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-BOOT-M1-004
step("Read the caller inventory SDN and protected scripts manifest")
expect(file_exists(INVENTORY_SDN_PATH)).to_equal(true)
expect(file_exists(PROTECTED_SDN_PATH)).to_equal(true)
val inv_text = file_read(INVENTORY_SDN_PATH)
val prot_text = file_read(PROTECTED_SDN_PATH)
expect(inv_text.len()).to_be_greater_than(0)
expect(inv_text).to_contain("schema: \"simple.bootstrap-caller-inventory/v1\"")
expect(inv_text).to_contain("scripts/bootstrap/bootstrap.shs, production_keep, false,")
step("Validate every inventory table row and confirm all protected bootstrap scripts are listed")
val (valid_rows, invalid_rows) = validate_caller_inventory(inv_text)
expect(invalid_rows).to_equal(0)
expect(valid_rows).to_be_greater_than(202)
val protected_scripts = load_protected_bootstrap_scripts(prot_text)
expect(protected_scripts.len()).to_be_greater_than(0)
for prot_path in protected_scripts:
    expect(inv_text).to_contain(prot_path + ", protected_transitional, true,")
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 4 |
| Active scenarios | 4 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>
