# seed_compiler_lib_test_build_memory_prevention_spec

> The compiler's test-profile package override disables incremental compilation and leaves the workspace test defaults and ordinary development debug settings available to other builds. These scenarios check the manifest without starting Cargo or compiling the seed harness.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 2 | 2 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# seed_compiler_lib_test_build_memory_prevention_spec

The compiler's test-profile package override disables incremental compilation and leaves the workspace test defaults and ordinary development debug settings available to other builds. These scenarios check the manifest without starting Cargo or compiling the seed harness.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Requirements | N/A |
| Plan | N/A |
| Design | N/A |
| Research | N/A |
| Source | `test/01_unit/compiler/bootstrap/seed_compiler_lib_test_build_memory_prevention_spec.spl` |
| Updated | 2026-12-13 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

The compiler's test-profile package override disables incremental compilation
and leaves the workspace test defaults and ordinary development debug settings
available to other builds. These scenarios check the manifest without starting
Cargo or compiling the seed harness.

## Examples

Run `simple test test/01_unit/compiler/bootstrap/seed_compiler_lib_test_build_memory_prevention_spec.spl`.

**Requirements:** N/A
**Plan:** N/A
**Design:** N/A
**Research:** N/A

## Scenarios

### seed compiler library test memory profile isolation

#### disables incremental compilation for the seed compiler test package

- Read the compiler test profile from the Cargo workspace manifest
- Require an explicit package-level opt-out from incremental compilation
   - Expected: toml_get(profiles, "profile.test.package.simple-compiler.incremental") equals `false`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Read the compiler test profile from the Cargo workspace manifest")
val profiles = toml_parse(file_read_text("src/compiler_rust/Cargo.toml"))
step("Require an explicit package-level opt-out from incremental compilation")
expect(toml_get(profiles, "profile.test.package.simple-compiler.incremental")).to_equal("false")
```

</details>

#### keeps test defaults and the compiler development profile outside the workaround

- Read the test defaults and compiler development settings
- Require the workspace's test defaults to inherit the development profile
   - Expected: toml_get(profiles, "profile.test.inherits") equals `dev`
   - Expected: toml_get(profiles, "profile.test.debug") equals ``
   - Expected: toml_get(profiles, "profile.test.incremental") equals ``
- Require full development debug information for the seed compiler
   - Expected: toml_get(profiles, "profile.dev.debug") equals `true`
   - Expected: toml_get(profiles, "profile.dev.package.simple-compiler.debug") equals ``
   - Expected: toml_get(profiles, "profile.dev.package.simple-compiler.incremental") equals ``


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Read the test defaults and compiler development settings")
val profiles = toml_parse(file_read_text("src/compiler_rust/Cargo.toml"))
step("Require the workspace's test defaults to inherit the development profile")
expect(toml_get(profiles, "profile.test.inherits")).to_equal("dev")
expect(toml_get(profiles, "profile.test.debug")).to_equal("")
expect(toml_get(profiles, "profile.test.incremental")).to_equal("")
step("Require full development debug information for the seed compiler")
expect(toml_get(profiles, "profile.dev.debug")).to_equal("true")
expect(toml_get(profiles, "profile.dev.package.simple-compiler.debug")).to_equal("")
expect(toml_get(profiles, "profile.dev.package.simple-compiler.incremental")).to_equal("")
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
