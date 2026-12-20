# seed_compiler_lib_test_build_memory_spec

> The seed compiler library test build exceeded a 6 GiB limit with full debug information. This scenario catches the missing package override that allowed the test build to inherit full debug information from the development profile. The capped build measurement is recorded in the build-memory bug shard.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 1 | 1 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# seed_compiler_lib_test_build_memory_spec

The seed compiler library test build exceeded a 6 GiB limit with full debug information. This scenario catches the missing package override that allowed the test build to inherit full debug information from the development profile. The capped build measurement is recorded in the build-memory bug shard.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Requirements | N/A |
| Plan | N/A |
| Design | N/A |
| Research | N/A |
| Source | `test/01_unit/compiler/bootstrap/seed_compiler_lib_test_build_memory_spec.spl` |
| Updated | 2026-12-13 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

The seed compiler library test build exceeded a 6 GiB limit with full debug
information. This scenario catches the missing package override that allowed
the test build to inherit full debug information from the development profile.
The capped build measurement is recorded in the build-memory bug shard.

## Examples

Run `simple test test/01_unit/compiler/bootstrap/seed_compiler_lib_test_build_memory_spec.spl`.

**Requirements:** N/A
**Plan:** N/A
**Design:** N/A
**Research:** N/A

## Scenarios

### seed compiler library test debug profile

#### gives the seed compiler test package line tables

- Read the Cargo workspace profile that supplies debug information to the seed library tests
- Require line tables in the compiler package's test profile
   - Expected: toml_get(profiles, "profile.test.package.simple-compiler.debug") equals `line-tables-only`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Read the Cargo workspace profile that supplies debug information to the seed library tests")
val profiles = toml_parse(file_read_text("src/compiler_rust/Cargo.toml"))
step("Require line tables in the compiler package's test profile")
expect(toml_get(profiles, "profile.test.package.simple-compiler.debug")).to_equal("line-tables-only")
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
