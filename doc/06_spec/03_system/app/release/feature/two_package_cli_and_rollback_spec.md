# Two-Package Hosted CLI Fixture, Rollback Drill & Simple 1.x Compatibility Policy

> Verifies Gate 3 and Gate 5 production deployment and 1.x sustainability contracts: 1. A two-package reference hosted CLI (`lib_calc` + `cli_app`) reads a real file, computes deterministic SDN count, sum, and checksum output with exit code `0`, and fails closed with nonzero exit codes on missing or malformed inputs. 2. A simulated prefix upgrade/rollback drill keeps generation `A` active and launchable when defective generation `B` fails its health check and the active pointer reverts cleanly to `A`. 3. `doc/07_guide/release/simple_1_x_compatibility_policy.md` publishes the 1.x compatibility promise, explicit exceptions, deprecation windows, per-row maintenance owners, private security-reporting route, and rollback runbook.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 4 | 4 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Two-Package Hosted CLI Fixture, Rollback Drill & Simple 1.x Compatibility Policy

Verifies Gate 3 and Gate 5 production deployment and 1.x sustainability contracts: 1. A two-package reference hosted CLI (`lib_calc` + `cli_app`) reads a real file, computes deterministic SDN count, sum, and checksum output with exit code `0`, and fails closed with nonzero exit codes on missing or malformed inputs. 2. A simulated prefix upgrade/rollback drill keeps generation `A` active and launchable when defective generation `B` fails its health check and the active pointer reverts cleanly to `A`. 3. `doc/07_guide/release/simple_1_x_compatibility_policy.md` publishes the 1.x compatibility promise, explicit exceptions, deprecation windows, per-row maintenance owners, private security-reporting route, and rollback runbook.

## At a Glance

| Field | Value |
|-------|-------|
| Feature IDs | #PROD-010 |
| Category | Release Engineering & Deployment Operations |
| Status | Active |
| Requirements | doc/02_requirements/feature/simple_1_0_production_readiness.md |
| Plan | doc/03_plan/release/1.0.0/simple_1_0_production_readiness_2026-12-06.md |
| Design | doc/05_design/simple_1_0_production_readiness_design.md |
| Research | N/A |
| Source | `test/03_system/app/release/feature/two_package_cli_and_rollback_spec.spl` |
| Updated | 2026-12-06 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview
Verifies Gate 3 and Gate 5 production deployment and 1.x sustainability contracts:
1. A two-package reference hosted CLI (`lib_calc` + `cli_app`) reads a real file,
   computes deterministic SDN count, sum, and checksum output with exit code `0`,
   and fails closed with nonzero exit codes on missing or malformed inputs.
2. A simulated prefix upgrade/rollback drill keeps generation `A` active and
   launchable when defective generation `B` fails its health check and the active
   pointer reverts cleanly to `A`.
3. `doc/07_guide/release/simple_1_x_compatibility_policy.md` publishes the 1.x
   compatibility promise, explicit exceptions, deprecation windows, per-row
   maintenance owners, private security-reporting route, and rollback runbook.

## Syntax
```simple
use std.nogc_sync_mut.io.process_ops.{process_run}
use app.io.mod.{env_get}
```

## Operator workflow
```bash
SIMPLE_BINARY=bin/simple bin/simple test test/03_system/app/release/feature/two_package_cli_and_rollback_spec.spl
```

## Compatibility and limitations
Exercises the two-package hosted CLI fixture and prefix rollback drill inside
isolated temporary directories under `/tmp` without mutating live user prefixes.

## Scenarios

### Two-package hosted CLI fixture, rollback drill, and 1.x compatibility policy

#### two-package reference hosted CLI fixture

#### produces deterministic SDN count, sum, and checksum output and exits 0 on valid input

- Write real temporary input file with comments and numeric records
- Execute two-package hosted CLI fixture against the temporary input file
- Verify exit code 0 and exact checked SDN summary output
   - Expected: rc equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 18 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Write real temporary input file with comments and numeric records")
val pid = getpid()
val input_path = "/tmp/simple_two_pkg_cli_ok_{pid}.txt"
file_write(input_path, "# sample records\nalpha: 10\nbeta: 25\n-5\ngamma=30\n")

step("Execute two-package hosted CLI fixture against the temporary input file")
val (out, err, rc) = process_run(_simple_bin(), ["run", CLI_FIXTURE_ENTRY, input_path])

step("Verify exit code 0 and exact checked SDN summary output")
expect(rc).to_equal(0)
expect(out).to_contain("summary:")
expect(out).to_contain("status: \"ok\"")
expect(out).to_contain("count: 4")
expect(out).to_contain("sum: 60")
expect(out).to_contain("checksum: 20188777")

if file_exists(input_path):
    file_delete(input_path)
```

</details>

#### exits nonzero with structured SDN diagnostics on missing and invalid input files

- Invoke CLI against a nonexistent input file and expect nonzero exit
- Invoke CLI against a malformed numeric record file and expect nonzero exit


<details>
<summary>Executable SSpec</summary>

Runnable source: 17 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val pid = getpid()
val missing_path = "/tmp/simple_two_pkg_cli_missing_{pid}.txt"
val invalid_path = "/tmp/simple_two_pkg_cli_bad_{pid}.txt"

step("Invoke CLI against a nonexistent input file and expect nonzero exit")
val (miss_out, miss_err, miss_rc) = process_run(_simple_bin(), ["run", CLI_FIXTURE_ENTRY, missing_path])
expect(miss_rc).to_be_greater_than(0)
expect(miss_out).to_contain("code: \"file_not_found\"")

step("Invoke CLI against a malformed numeric record file and expect nonzero exit")
file_write(invalid_path, "alpha: not_a_number\n")
val (bad_out, bad_err, bad_rc) = process_run(_simple_bin(), ["run", CLI_FIXTURE_ENTRY, invalid_path])
expect(bad_rc).to_be_greater_than(0)
expect(bad_out).to_contain("code: \"invalid_input\"")

if file_exists(invalid_path):
    file_delete(invalid_path)
```

</details>

#### prefix upgrade and defective-patch rollback drill

#### reverts active pointer cleanly from defective generation B to launchable generation A

- Stage isolated prefix with active generation A and verification fixture
- Verify generation A launches cleanly via active pointer before upgrade
   - Expected: a1_rc equals `0`
- Stage defective generation B and run pre-activation health check
   - Expected: b_rc equals `42`
- Revert active pointer to generation A and quarantine defective generation B
- Confirm generation A remains launchable through reverted active pointer
   - Expected: a2_rc equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 59 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Stage isolated prefix with active generation A and verification fixture")
val pid = getpid()
val prefix_dir = "/tmp/simple_rollback_drill_{pid}"
val gen_a_dir = "{prefix_dir}/generations/gen-1.0.0-a"
val gen_b_dir = "{prefix_dir}/generations/gen-1.0.1-b"
val pointer_path = "{prefix_dir}/active_generation.sdn"
val sample_path = "{prefix_dir}/sample_records.txt"
val gen_b_entry = "{gen_b_dir}/defective_cli.spl"

dir_create(gen_a_dir, true)
dir_create(gen_b_dir, true)
file_write(sample_path, "r1: 10\nr2: 20\n")
file_write(pointer_path, "active_generation: \"gen-1.0.0-a\"\nstatus: \"active\"\nentrypoint: \"{CLI_FIXTURE_ENTRY}\"\n")

step("Verify generation A launches cleanly via active pointer before upgrade")
val active_a_before = _read_active_entrypoint(pointer_path)
val (a1_out, a1_err, a1_rc) = process_run(_simple_bin(), ["run", active_a_before, sample_path])
expect(a1_rc).to_equal(0)
expect(a1_out).to_contain("count: 2")
expect(a1_out).to_contain("sum: 30")
expect(a1_out).to_contain("checksum: 20990")

step("Stage defective generation B and run pre-activation health check")
file_write(
    gen_b_entry,
    "use std.nogc_sync_mut.ffi.cli.{{cli_exit}}\n\nfn main():\n    print \"error:\\n  code: \\\"defective_patch\\\"\"\n    cli_exit(42)\n"
)
val (b_out, b_err, b_rc) = process_run(_simple_bin(), ["run", gen_b_entry, sample_path])
expect(b_rc).to_equal(42)
expect(b_out).to_contain("code: \"defective_patch\"")

step("Revert active pointer to generation A and quarantine defective generation B")
file_write(
    pointer_path,
    "active_generation: \"gen-1.0.0-a\"\nstatus: \"rolled_back\"\nquarantined_generation: \"gen-1.0.1-b\"\nentrypoint: \"{CLI_FIXTURE_ENTRY}\"\n"
)
val pointer_after = file_read(pointer_path)
expect(pointer_after).to_contain("active_generation: \"gen-1.0.0-a\"")
expect(pointer_after).to_contain("status: \"rolled_back\"")
expect(pointer_after).to_contain("quarantined_generation: \"gen-1.0.1-b\"")

step("Confirm generation A remains launchable through reverted active pointer")
val active_a_after = _read_active_entrypoint(pointer_path)
val (a2_out, a2_err, a2_rc) = process_run(_simple_bin(), ["run", active_a_after, sample_path])
expect(a2_rc).to_equal(0)
expect(a2_out).to_contain("count: 2")
expect(a2_out).to_contain("sum: 30")
expect(a2_out).to_contain("checksum: 20990")

if file_exists(gen_b_entry):
    file_delete(gen_b_entry)
if file_exists(pointer_path):
    file_delete(pointer_path)
if file_exists(sample_path):
    file_delete(sample_path)
dir_remove(gen_b_dir, true)
dir_remove(gen_a_dir, true)
dir_remove("{prefix_dir}/generations", true)
dir_remove(prefix_dir, true)
```

</details>

#### Simple 1.x compatibility and maintenance policy

#### publishes compatibility promise, explicit exceptions, security intake, and rollback runbook

- Verify compatibility policy guide exists on disk
   - Expected: file_exists(COMPAT_POLICY_DOC) is true
- Read compatibility policy and verify required 1.x contract sections
- Verify explicit exceptions, deprecation windows, owners, security intake, and rollback runbook


<details>
<summary>Executable SSpec</summary>

Runnable source: 26 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Verify compatibility policy guide exists on disk")
expect(file_exists(COMPAT_POLICY_DOC)).to_equal(true)

step("Read compatibility policy and verify required 1.x contract sections")
val doc = file_read(COMPAT_POLICY_DOC)
expect(doc).to_contain("Compatibility Promise")
expect(doc).to_contain("public_api_major")
expect(doc).to_contain("compiler_abi")
expect(doc).to_contain("package_format")
expect(doc).to_contain("config/policy/diagnostic_policy.sdn")
expect(doc).to_contain("LSP")
expect(doc).to_contain("DAP")
expect(doc).to_contain("MCP")

step("Verify explicit exceptions, deprecation windows, owners, security intake, and rollback runbook")
expect(doc).to_contain("Explicit Exceptions")
expect(doc).to_contain("Security fixes")
expect(doc).to_contain("Deprecation Windows")
expect(doc).to_contain("Accountable Owner Role")
expect(doc).to_contain("Private security-reporting route")
expect(doc).to_contain("security/advisories")
expect(doc).to_contain("End-of-Support")
expect(doc).to_contain("Apache License")
expect(doc).to_contain("Defective-Patch Rollback Runbook")
expect(doc).to_contain("Revert active pointer")
expect(doc).to_contain("Quarantine defective generation")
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


## Related Documentation

- **Requirements:** `doc/02_requirements/feature/simple_1_0_production_readiness.md`
- **Plan:** `doc/03_plan/release/1.0.0/simple_1_0_production_readiness_2026-12-06.md`
- **Design:** `doc/05_design/simple_1_0_production_readiness_design.md`


</details>
