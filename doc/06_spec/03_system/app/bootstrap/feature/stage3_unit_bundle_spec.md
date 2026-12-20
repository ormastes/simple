# Verifying a Stage 3 compiler and its library inventory

> A Stage 3 executable can keep its SHA-256 digest even when an adjacent shared library changes. This scenario gives release maintainers a way to check the complete set of files declared by the linker.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 1 | 1 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Verifying a Stage 3 compiler and its library inventory

A Stage 3 executable can keep its SHA-256 digest even when an adjacent shared library changes. This scenario gives release maintainers a way to check the complete set of files declared by the linker.

## At a Glance

| Field | Value |
|-------|-------|
| Feature IDs | REQ-BOOT-STAGE3-UNIT-BUNDLE |
| Category | Bootstrap |
| Status | Active |
| Requirements | doc/02_requirements/feature/bootstrap_compiler_backend_stage_split.md |
| Plan | doc/03_plan/release/1.0.0/robust_boundaries_library_units_sffi_backends_plan_2026-11-15.md |
| Design | doc/05_design/lib/stdlib/semantic_library_units.md |
| Research | doc/01_research/local/pure_simple_full_cli_bootstrap_recovery.md |
| Source | `test/03_system/app/bootstrap/feature/stage3_unit_bundle_spec.spl` |
| Updated | 2026-12-11 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

A Stage 3 executable can keep its SHA-256 digest even when an adjacent
shared library changes. This scenario gives release maintainers a way to
check the complete set of files declared by the linker.

**Feature ID:** REQ-BOOT-STAGE3-UNIT-BUNDLE
**Category:** Bootstrap
**Status:** Active
**Requirements:** doc/02_requirements/feature/bootstrap_compiler_backend_stage_split.md
**Plan:** doc/03_plan/release/1.0.0/robust_boundaries_library_units_sffi_backends_plan_2026-11-15.md
**Design:** doc/05_design/lib/stdlib/semantic_library_units.md
**Research:** doc/01_research/local/pure_simple_full_cli_bootstrap_recovery.md

## Inventory layout

The fixture starts with three files in a private temporary directory.

| File | Evidence it supplies |
|------|----------------------|
| `simple` | Candidate bytes identified by `output_sha256` in the inventory. |
| `simple.unit-libraries.sdn` | Linker inventory with the schema `simple-unit-libraries-v1`. |
| `lib/libsimple-a.so` | One declared member with a path and a SHA-256 digest. |

The verifier checks the candidate against the inventory, walks the actual
library directory and reads each declared member. The resulting bundle
digest also covers each library's mode. Changing only the mode from
`0644` to `0600` must therefore change the digest.

## Examples

Run the executable specification from the repository root.

```sh
bin/simple test test/03_system/app/bootstrap/feature/stage3_unit_bundle_spec.spl
```

To see the first unexpected acceptance directly, run the underlying probe.

```sh
sh test/01_unit/scripts/bootstrap_stage3_unit_bundle_test.shs
```

The SSpec expects status zero, empty standard error and this summary.

```text
PASS Stage 3 inventory validation
```

## Reading the result

| Change applied by the probe | Expected result |
|-----------------------------|-----------------|
| Remove the declared file | Reject the incomplete set. |
| Substitute a symlink to the original bytes | Reject the symlink. |
| Add an undeclared `lib/stale` file | Reject the extra member. |
| List the same path twice | Reject the duplicate declaration. |
| Append a byte to the library | Reject the content mismatch. |
| Remove the directory and declare zero libraries | Accept the empty set for that candidate. |
| Change the candidate after writing the empty inventory | Reject the candidate digest mismatch. |

An `accepted missing`, `accepted extra` or similar diagnostic names the
mutation the verifier unexpectedly accepted. A successful result covers
inventory and digest handling with fixture bytes. Native qualification
also requires executing a built compiler with the libraries it loads.

## Reading a linker inventory

In this example, `<candidate digest>` and `<library digest>` stand for
the respective SHA-256 values. The filename in the row is relative to
the directory containing the compiler.

```text
schema: simple-unit-libraries-v1
output_sha256: <candidate digest>
libraries |path, sha256|
    lib/libsimple-a.so, <library digest>
```

For an empty inventory, the table header remains and there are no member
rows. The probe first removes the old library directory, then writes
this form and checks that it can be hashed.

When investigating a changed digest, check the inventory header before
comparing individual files. Next compare the declared names with the
actual names under `lib/`. Finally compare each member's bytes and mode.
A mode-only change yields a new bundle digest even though the hash inside
the library's inventory row stays the same.

## Related material

The [bootstrap requirements](../../../../../02_requirements/feature/bootstrap_compiler_backend_stage_split.md) define producer and artifact identity across stages.
The [release plan](../../../../../03_plan/release/1.0.0/robust_boundaries_library_units_sffi_backends_plan_2026-11-15.md) tracks library-unit integration.
The [library-unit design](../../../../../05_design/lib/stdlib/semantic_library_units.md) explains why one compiler can require several staged files.
The [bootstrap recovery research](../../../../../01_research/local/pure_simple_full_cli_bootstrap_recovery.md) describes the surrounding self-hosting workflow.

## Scenarios

### Activated Stage 3 unit library receipt

#### binds the candidate and each staged library before admitting the bundle

- Verify the candidate and its declared library set in a private directory
   - Expected: status equals `0`
   - Expected: err equals ``


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-BOOT-STAGE3-UNIT-BUNDLE
step("Verify the candidate and its declared library set in a private directory")
val (out, err, status) = process_run_timeout("sh", ["test/01_unit/scripts/bootstrap_stage3_unit_bundle_test.shs"], 10000)
expect(status).to_equal(0)
expect(out).to_contain("PASS Stage 3 inventory validation")
expect(err).to_equal("")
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

- **Requirements:** `doc/02_requirements/feature/bootstrap_compiler_backend_stage_split.md`
- **Plan:** `doc/03_plan/release/1.0.0/robust_boundaries_library_units_sffi_backends_plan_2026-11-15.md`
- **Design:** `doc/05_design/lib/stdlib/semantic_library_units.md`
- **Research:** `doc/01_research/local/pure_simple_full_cli_bootstrap_recovery.md`


</details>
