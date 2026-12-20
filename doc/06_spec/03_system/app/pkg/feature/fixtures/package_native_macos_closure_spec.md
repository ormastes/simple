# package_native_macos_closure_spec

> The operator supplies independently approved compiler, package client, legacy notice archive and toolchain manifest bytes under one fixture root. The expected record itself has an independently supplied SHA-256. The existing Python fixture is an independent archive and process oracle; it invokes the real package client and the installed product with isolated stores. No network installation or artifact discovery is needed. The fixtures directory excludes this suite from ordinary test discovery; selecting its exact path runs the case and enforces its prerequisites.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 1 | 1 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# package_native_macos_closure_spec

The operator supplies independently approved compiler, package client, legacy notice archive and toolchain manifest bytes under one fixture root. The expected record itself has an independently supplied SHA-256. The existing Python fixture is an independent archive and process oracle; it invokes the real package client and the installed product with isolated stores. No network installation or artifact discovery is needed. The fixtures directory excludes this suite from ordinary test discovery; selecting its exact path runs the case and enforces its prerequisites.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Requirements | doc/05_design/infra/simple_registry_package_distribution.md |
| Plan | doc/03_plan/sys_test/package_native_macos_closure.md |
| Design | doc/05_design/infra/simple_registry_package_distribution.md |
| Research | N/A |
| Source | `test/03_system/app/pkg/feature/fixtures/package_native_macos_closure_spec.spl` |
| Updated | 2026-12-03 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

The operator supplies independently approved compiler, package client, legacy
notice archive and toolchain manifest bytes under one fixture root. The expected
record itself has an independently supplied SHA-256. The existing Python
fixture is an independent archive and process oracle; it invokes the real
package client and the installed product with isolated stores. No network
installation or artifact discovery is needed.
The fixtures directory excludes this suite from ordinary test discovery;
selecting its exact path runs the case and enforces its prerequisites.

## Examples

Set the absolute fixture root and admitted oracle executable using the
qualification instructions. Run this exact suite on the admitted macOS AOT
runner. Missing inputs, hash mismatch and unsuccessful execution are errors.

**Requirements:** doc/05_design/infra/simple_registry_package_distribution.md
**Plan:** doc/03_plan/sys_test/package_native_macos_closure.md
**Design:** doc/05_design/infra/simple_registry_package_distribution.md
**Research:** N/A

## Scenarios

### REL-01 INSTALL-01: native macOS compiler payload closure

#### installs an independently pinned compiler and runs it from its new generation

- Read the digest-approved fixture record containing every native input identity
- Create an isolated scratch root and select the explicit approved oracle executable
- Pack and install the signed native fixture with the real package client, verify every installed member length and digest against the archive, and verify local Mach-O signature and execute version and Hello
   - Exec capture: after_step
   - Evidence: execution result verified by 2 expected checks
   - Expected: run.limit_exceeded is false
   - Expected: run.exit_code equals `0`
- Require the exact installed compiler closure receipt
   - Expected: run.stdout.replace("\r\n", "\n").split("\n") contains `PASS exact installed compiler closure payload=" + compiler_sha256 + " members=5`
- Require the exact native Apple Silicon macOS target and installed executable mode receipt
   - Expected: run.stdout.replace("\r\n", "\n").split("\n") contains `"PASS native target=aarch64-apple-darwin installed mode=0755 payload=" + comp... (full value in folded executable source)`
- Require successful local verification of the installed Mach-O code signature
   - Expected: run.stdout.replace("\r\n", "\n").split("\n") contains `PASS local installed Mach-O codesign verification`


<details>
<summary>Executable SSpec</summary>

Runnable source: 53 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Read the digest-approved fixture record containing every native input identity")
val fixture = env_get("SIMPLE_PKG_NATIVE_MACOS_CLOSURE_FIXTURE_ROOT").replace("\\", "/")
val approved = env_get("SIMPLE_PKG_NATIVE_MACOS_CLOSURE_EXPECTED_SHA256")
val record = match native_macos_closure_record(fixture, approved):
    case Ok(value): value
    case Err(reason):
        fail(reason)
        return
val compiler_sha256 = match _release_text(record, "compiler_sha256"):
    case Ok(value): value
    case Err(reason):
        fail(reason)
        return
step("Create an isolated scratch root and select the explicit approved oracle executable")
val oracle = env_get("SIMPLE_PKG_NATIVE_MACOS_CLOSURE_PYTHON")
if not is_absolute_path(oracle) or not file_is_regular_no_follow(oracle):
    fail("Native closure requires an explicit absolute real Python executable")
    return
val repository = cwd().replace("\\", "/")
val scratch = "{repository}/build/test-artifacts/pkg-native-macos-closure-{getpid()}-{time_now_unix_micros()}"
match path_entry_present(scratch):
    case Ok(false): ()
    case _:
        fail("Native closure scratch path must be absent")
        return
if not dir_create_all(scratch):
    fail("Cannot create isolated native closure scratch")
    return
val arguments = match native_macos_closure_arguments(repository, fixture, scratch, record):
    case Ok(value): value
    case Err(reason):
        fail(reason)
        return
step("Pack and install the signed native fixture with the real package client, verify every installed member length and digest against the archive, and verify local Mach-O signature and execute version and Hello")
val run = match process_run_bounded_observed_v1(oracle, arguments, 3300000, 65536):
    case Ok(value): value
    case Err(reason):
        fail("Native closure requires the matching macOS AOT provider: " + reason)
        return
if not file_write(scratch + "/oracle-output.txt", run.stdout + run.stderr):
    fail("Cannot retain native closure oracle output")
    return
expect(run.limit_exceeded).to_equal(false)
expect(run.exit_code).to_equal(0)
if run.limit_exceeded or run.exit_code != 0:
    fail("Native closure oracle refused or exceeded its bounds; see " + scratch)
    return
step("Require the exact installed compiler closure receipt")
expect(run.stdout.replace("\r\n", "\n").split("\n").contains("PASS exact installed compiler closure payload=" + compiler_sha256 + " members=5")).to_equal(true)
step("Require the exact native Apple Silicon macOS target and installed executable mode receipt")
expect(run.stdout.replace("\r\n", "\n").split("\n").contains("PASS native target=aarch64-apple-darwin installed mode=0755 payload=" + compiler_sha256)).to_equal(true)
step("Require successful local verification of the installed Mach-O code signature")
expect(run.stdout.replace("\r\n", "\n").split("\n").contains("PASS local installed Mach-O codesign verification")).to_equal(true)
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


## Related Documentation

- **Requirements:** `doc/05_design/infra/simple_registry_package_distribution.md`
- **Plan:** `doc/03_plan/sys_test/package_native_macos_closure.md`
- **Design:** `doc/05_design/infra/simple_registry_package_distribution.md`


</details>
