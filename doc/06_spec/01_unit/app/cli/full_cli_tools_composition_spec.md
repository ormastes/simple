# full_cli_tools_composition_spec

> The complete verification CLI selects its full-tools composition before the ordinary application root. The slim CLI and explicit source requests retain existing source-selection semantics.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 4 | 4 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# full_cli_tools_composition_spec

The complete verification CLI selects its full-tools composition before the ordinary application root. The slim CLI and explicit source requests retain existing source-selection semantics.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Requirements | [REQ-004](doc/02_requirements/feature/scv_full_phase2_2026-10-27.md) |
| Plan | [FullCLI qualification](doc/03_plan/sys_test/package_qualification_fullcli.md) |
| Design | [Pure Simple FullCLI recovery](doc/05_design/compiler/bootstrap/pure_simple_full_cli_bootstrap_recovery.md) |
| Research | [Local FullCLI recovery](doc/01_research/local/pure_simple_full_cli_bootstrap_recovery.md) |
| Source | `test/01_unit/app/cli/full_cli_tools_composition_spec.spl` |
| Updated | 2026-12-03 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

The complete verification CLI selects its full-tools composition before the
ordinary application root. The slim CLI and explicit source requests retain
existing source-selection semantics.

**Requirements:** [REQ-004](doc/02_requirements/feature/scv_full_phase2_2026-10-27.md)

**Plan:** [FullCLI qualification](doc/03_plan/sys_test/package_qualification_fullcli.md)

**Design:** [Pure Simple FullCLI recovery](doc/05_design/compiler/bootstrap/pure_simple_full_cli_bootstrap_recovery.md)

**Research:** [Local FullCLI recovery](doc/01_research/local/pure_simple_full_cli_bootstrap_recovery.md)

## Preconditions and workflow

Use an admitted FullCLI and run from the repository root. The selected-source
and closure-identity tests use the real production owners, with an isolated
physical fixture for the absent-overlay refusal.

## Examples

The full verification entry is `src/app/cli/_CliMain/main_and_help.spl`; the
ordinary slim entry is `src/app/cli/main.spl`. Explicit source selectors
remain the caller's contract.

## Evidence and limits

These are source-selection and admission-identity checks, not proof that the
full compiler executable was linked or the native package commands executed.
The Stage C and Stage4 executable qualification gates remain required.

## Scenarios

### FullCLI default source composition

<details>
<summary>Advanced: selects the full-tools overlay ahead of the application root for only the full entry</summary>

#### selects the full-tools overlay ahead of the application root for only the full entry

- Resolve the complete verification command's implicit source roots
- Keep the ordinary slim CLI and test runner on their original ordered cut
   - Expected: native_build_snapshot_source_roots_v1("src/app/cli/main.spl", []) equals `BASE_ROOTS`
   - Expected: native_build_snapshot_source_roots_v1("src/app/test_runner_new/main.spl", []) equals `BASE_ROOTS`
   - Expected: native_build_snapshot_source_roots_v1("src/app/cli/bootstrap_verify_main.spl", []) equals `BASE_ROOTS`
- Respect explicit source selectors without widening the caller's intent
   - Expected: native_build_snapshot_source_roots_v1(FULL_ENTRY, explicit) equals `explicit`


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-004
step("Resolve the complete verification command's implicit source roots")
expect(native_build_snapshot_source_roots_v1(FULL_ENTRY, [])).to_equal(
    [FULL_TOOLS_ROOT] + BASE_ROOTS)
step("Keep the ordinary slim CLI and test runner on their original ordered cut")
expect(native_build_snapshot_source_roots_v1("src/app/cli/main.spl", [])).to_equal(BASE_ROOTS)
expect(native_build_snapshot_source_roots_v1("src/app/test_runner_new/main.spl", [])).to_equal(BASE_ROOTS)
expect(native_build_snapshot_source_roots_v1("src/app/cli/bootstrap_verify_main.spl", [])).to_equal(BASE_ROOTS)
step("Respect explicit source selectors without widening the caller's intent")
val explicit = ["src/compiler", "src/app", "src/lib"]
expect(native_build_snapshot_source_roots_v1(FULL_ENTRY, explicit)).to_equal(explicit)
```

</details>


</details>

<details>
<summary>Advanced: resolves the tracked production dispatcher from the selected composition</summary>

#### resolves the tracked production dispatcher from the selected composition

- Use the source-root resolver with the actual full verification cut
- Resolve the same logical name with the ordinary slim cut


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-004
step("Use the source-root resolver with the actual full verification cut")
val full_roots = native_build_snapshot_source_roots_v1(FULL_ENTRY, [])
val dispatch = "app.cli.optional_tool_dispatch_v1"
expect(resolved_module_path(_driver_resolve_source_root_entry_import_v1(dispatch, full_roots))).to_equal(
    FULL_TOOLS_ROOT + "/app/cli/optional_tool_dispatch_v1.spl")
step("Resolve the same logical name with the ordinary slim cut")
val slim_roots = native_build_snapshot_source_roots_v1("src/app/cli/main.spl", [])
expect(resolved_module_path(_driver_resolve_source_root_entry_import_v1(dispatch, slim_roots))).to_equal(
    "src/app/cli/optional_tool_dispatch_v1.spl")
```

</details>


</details>

<details>
<summary>Advanced: preserves both full-tools and backend overlays in the explicit Stage4 verification cut</summary>

#### preserves both full-tools and backend overlays in the explicit Stage4 verification cut

- Parse the ordinary FullCLI native-build request with the complete seven-root cut
   - Expected: parsed.ok is true
   - Expected: parsed.status equals `0`
   - Expected: parsed.entry_closure is true
   - Expected: parsed.entry_point equals `FULL_ENTRY`
   - Expected: parsed.source_dirs equals `explicit`
   - Expected: native_build_entry_and_sources_v1(args[1:]) equals `[FULL_ENTRY] + explicit`
- Reconstruct exactly the same ordered snapshot request on the ordinary route
   - Expected: selected equals `explicit + [FULL_ENTRY]`
   - Expected: compiler_source_authority_uncovered_root_v1(root, selected, root) equals ``
- Resolve both production providers before their respective base modules
- Keep the bounded legacy focused route distinct from the ordinary FullCLI parser


<details>
<summary>Executable SSpec</summary>

Runnable source: 29 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-004
step("Parse the ordinary FullCLI native-build request with the complete seven-root cut")
val kernel = "src/compositions/kernel_llvm_cranelift"
val explicit = [FULL_TOOLS_ROOT, kernel, "src/compiler", "src/app", "src/lib", "src/os", "src/plugins"]
var args = ["native-build", "--backend=llvm", "--entry-closure", "--entry", FULL_ENTRY,
    "--output", "build/full-cli-source-contract"]
for source in explicit:
    args = args + ["--source", source]
val parsed = cli_native_build_parse_options_v1(args)
expect(parsed.ok).to_equal(true)
expect(parsed.status).to_equal(0)
expect(parsed.entry_closure).to_equal(true)
expect(parsed.entry_point).to_equal(FULL_ENTRY)
expect(parsed.source_dirs).to_equal(explicit)
expect(native_build_entry_and_sources_v1(args[1:])).to_equal([FULL_ENTRY] + explicit)
step("Reconstruct exactly the same ordered snapshot request on the ordinary route")
val root = path_absolute(".")
val selected = native_build_selected_snapshot_source_roots_v1(root, FULL_ENTRY, parsed.source_dirs)
expect(selected).to_equal(explicit + [FULL_ENTRY])
expect(compiler_source_authority_uncovered_root_v1(root, selected, root)).to_equal("")
step("Resolve both production providers before their respective base modules")
expect(resolved_module_path(_driver_resolve_source_root_entry_import_v1(
    "app.cli.optional_tool_dispatch_v1", explicit))).to_equal(
    FULL_TOOLS_ROOT + "/app/cli/optional_tool_dispatch_v1.spl")
expect(resolved_module_path(_driver_resolve_source_root_entry_import_v1(
    "compiler.driver.bootstrap_k1_selected", explicit))).to_equal(
    kernel + "/compiler/driver/bootstrap_k1_selected.spl")
step("Keep the bounded legacy focused route distinct from the ordinary FullCLI parser")
expect(focused_native_build_error(args)).to_contain("at most six --source roots")
```

</details>


</details>

<details>
<summary>Advanced: does not admit a complete verification CLI from a snapshot missing its mandatory provider root</summary>

#### does not admit a complete verification CLI from a snapshot missing its mandatory provider root

- Create an isolated source cut with all base roots but no full-tools composition
   - Expected: dir_create_all(root + "/" + directory) is true
   - Expected: dir_create_all(root + "/src/app/cli/_CliMain") is true
   - Expected: file_write(root + "/" + FULL_ENTRY, "fn main() -> i64: 0\n") is true
- Compare the real publisher and child root selection and source authority
   - Expected: publisher equals `[FULL_TOOLS_ROOT] + BASE_ROOTS + [FULL_ENTRY]`
   - Expected: child equals `publisher`
   - Expected: compiler_source_authority_uncovered_root_v1(root, publisher, root) equals `FULL_TOOLS_ROOT`
- Materialize the required provider in the same fixture and recheck the coverage owner
   - Expected: dir_create_all(root + "/" + FULL_TOOLS_ROOT + "/app/cli") is true
   - Expected: file_write(root + "/" + FULL_TOOLS_ROOT + "/app/cli/optional_tool_dispatch_v1.spl", "fn fixture() -> text: \"full\"\n") is true
   - Expected: compiler_source_authority_uncovered_root_v1(root, publisher, root) equals ``
- Refuse replay of the source-bound request against a reordered or stripped provider list
   - Expected: dir_remove_all(root) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 25 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-004
step("Create an isolated source cut with all base roots but no full-tools composition")
val root = secure_temp_dir(host_path_canonical(get_temp_dir()), "full_cli_composition").unwrap()
for directory in BASE_ROOTS:
    expect(dir_create_all(root + "/" + directory)).to_equal(true)
expect(dir_create_all(root + "/src/app/cli/_CliMain")).to_equal(true)
expect(file_write(root + "/" + FULL_ENTRY, "fn main() -> i64: 0\n")).to_equal(true)
step("Compare the real publisher and child root selection and source authority")
val publisher = native_build_selected_snapshot_source_roots_v1(root, FULL_ENTRY, [])
val child = native_build_selected_snapshot_source_roots_v1(root, FULL_ENTRY, [])
expect(publisher).to_equal([FULL_TOOLS_ROOT] + BASE_ROOTS + [FULL_ENTRY])
expect(child).to_equal(publisher)
expect(compiler_source_authority_uncovered_root_v1(root, publisher, root)).to_equal(FULL_TOOLS_ROOT)
step("Materialize the required provider in the same fixture and recheck the coverage owner")
expect(dir_create_all(root + "/" + FULL_TOOLS_ROOT + "/app/cli")).to_equal(true)
expect(file_write(root + "/" + FULL_TOOLS_ROOT + "/app/cli/optional_tool_dispatch_v1.spl", "fn fixture() -> text: \"full\"\n")).to_equal(true)
expect(compiler_source_authority_uncovered_root_v1(root, publisher, root)).to_equal("")
step("Refuse replay of the source-bound request against a reordered or stripped provider list")
expect(native_entry_closure_request_identity_matches_v1(root, FULL_ENTRY, publisher, "producer-A",
    root, FULL_ENTRY, child, "producer-A")).to_equal(true)
expect(native_entry_closure_request_identity_matches_v1(root, FULL_ENTRY, publisher, "producer-A",
    root, FULL_ENTRY, BASE_ROOTS + [FULL_TOOLS_ROOT, FULL_ENTRY], "producer-A")).to_equal(false)
expect(native_entry_closure_request_identity_matches_v1(root, FULL_ENTRY, publisher, "producer-A",
    root, FULL_ENTRY, BASE_ROOTS + [FULL_ENTRY], "producer-A")).to_equal(false)
expect(dir_remove_all(root)).to_equal(true)
```

</details>


</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 4 |
| Active scenarios | 4 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


## Related Documentation

- **Requirements:** `[REQ-004](doc/02_requirements/feature/scv_full_phase2_2026-10-27.md)`
- **Plan:** `[FullCLI qualification](doc/03_plan/sys_test/package_qualification_fullcli.md)`
- **Design:** `[Pure Simple FullCLI recovery](doc/05_design/compiler/bootstrap/pure_simple_full_cli_bootstrap_recovery.md)`
- **Research:** `[Local FullCLI recovery](doc/01_research/local/pure_simple_full_cli_bootstrap_recovery.md)`


</details>
