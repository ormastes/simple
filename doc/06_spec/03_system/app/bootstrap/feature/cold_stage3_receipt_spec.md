# Verifying the cold Stage 3 compiler receipt

> A cold bootstrap publishes the Stage 3 compiler that Stage 4 will execute. This scenario checks that its v7 receipt describes the command selected by the cold launcher and the libraries staged alongside the compiler.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 1 | 1 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Verifying the cold Stage 3 compiler receipt

A cold bootstrap publishes the Stage 3 compiler that Stage 4 will execute. This scenario checks that its v7 receipt describes the command selected by the cold launcher and the libraries staged alongside the compiler.

## At a Glance

| Field | Value |
|-------|-------|
| Feature IDs | REQ-BOOT-COLD-STAGE3-RECEIPT |
| Category | Bootstrap |
| Status | Active |
| Requirements | doc/02_requirements/feature/bootstrap_compiler_backend_stage_split.md |
| Plan | doc/03_plan/release/1.0.0/robust_boundaries_library_units_sffi_backends_plan_2026-11-15.md |
| Design | doc/05_design/lib/stdlib/semantic_library_units.md |
| Research | doc/01_research/local/pure_simple_full_cli_bootstrap_recovery.md |
| Source | `test/03_system/app/bootstrap/feature/cold_stage3_receipt_spec.spl` |
| Updated | 2026-12-11 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

A cold bootstrap publishes the Stage 3 compiler that Stage 4 will execute.
This scenario checks that its v7 receipt describes the command selected
by the cold launcher and the libraries staged alongside the compiler.

**Feature ID:** REQ-BOOT-COLD-STAGE3-RECEIPT
**Category:** Bootstrap
**Status:** Active
**Requirements:** doc/02_requirements/feature/bootstrap_compiler_backend_stage_split.md
**Plan:** doc/03_plan/release/1.0.0/robust_boundaries_library_units_sffi_backends_plan_2026-11-15.md
**Design:** doc/05_design/lib/stdlib/semantic_library_units.md
**Research:** doc/01_research/local/pure_simple_full_cli_bootstrap_recovery.md

## What the probe runs

The probe evaluates the selector and launch expressions from
`scripts/bootstrap/bootstrap-from-scratch.sh`. It runs the real
transcript writer and shell wrapper with a command-only compiler and
a fixture watchdog. It records the selected policy with the production
manifest writer and verifies the resulting receipt. Output paths deliberately contain spaces.

The launch plan hashes the explicit environment and compiler arguments.
The transcript also records the resource share chosen by the command
owner and the shell wrapper used to start the admitted Stage 2 compiler.
The focused verifier reconstructs each representation separately.

## Cases covered

| Cold settings | Check |
|---------------|-------|
| Default per-file build without a file-worker setting | The planned hash and transcript match the cold defaults. |
| Per-file build with one file worker | The selected file-worker setting appears in the reconstructed invocation. |
| Whole-program build with file workers set to zero | The whole-program option and explicit zero survive reconstruction. |
| Activated library units, one worker, progress logging and slim sources disabled | The recorded command has the selected activation and source list. |

For each case, the serialized `source_roots` must match the ordered
`--source` arguments in the transcript. Changing the activated manifest
to claim an inactive build must make the transcript check fail.

## Examples

Run the executable specification from the repository root.

```sh
bin/simple test test/03_system/app/bootstrap/feature/cold_stage3_receipt_spec.spl
```

Use the underlying probe to inspect the first failing command or receipt.

```sh
sh test/01_unit/scripts/bootstrap_cold_stage3_receipt_test.shs
```

The SSpec requires status zero and both lines below.

```text
PASS cold Stage 3 planned and transcribed commands
PASS cold Stage 3 library set revalidation
```

## Interpreting the library check

The fixture places a candidate file, `simple.unit-libraries.sdn`
and a library below the candidate's `lib/` directory. It asks the cold
writer to record the inventory path, inventory digest and bundle digest.
Both the published-file check and the canonical verifier's bound-artifact
check must accept those bytes. After the probe appends bytes to the
library, both checks must refuse the same receipt.

A command mismatch points to the selector, policy serialization or worker
arguments. A failure after the first PASS points to the inventory or bundle
check. These assertions exercise receipt handling; a native cold bootstrap
is needed to qualify the produced compiler and its Stage 4 output.

## Receipt fields used during diagnosis

| Field | Compare with |
|-------|--------------|
| `focused_whole_program` | Presence of the whole-program environment setting. |
| `focused_file_workers` | The selected file-worker value, including explicit zero. |
| `focused_lib_units_activate` | Presence of library-unit activation on the worker. |
| `focused_shard_budget` | The resource share actually written into the child transcript. |
| `source_roots` | Every ordered source argument, including optional slim sources. |
| `output_unit_bundle_sha256` | The digest recomputed from the candidate and inventoried members. |

Keep the inventory beside the candidate when inspecting a published run.
The inventory's own digest identifies the declaration that was sealed;
the bundle digest also depends on the files that declaration describes.
Checking the inventory text alone cannot detect a library that changed
later without a corresponding edit to its inventory row.

The published-file check starts from the candidate's path. The bound
check uses the candidate, its parent directory and the inventory supplied
by the authority map. The mutation case exercises both routes.

## Related material

The [stage-split requirements](../../../../../02_requirements/feature/bootstrap_compiler_backend_stage_split.md) describe the Stage 3 producer and Stage 4 consumer.
The [release plan](../../../../../03_plan/release/1.0.0/robust_boundaries_library_units_sffi_backends_plan_2026-11-15.md) and [library-unit design](../../../../../05_design/lib/stdlib/semantic_library_units.md) cover staged library units.
The [bootstrap recovery research](../../../../../01_research/local/pure_simple_full_cli_bootstrap_recovery.md) documents the wider full-CLI bootstrap path.

## Scenarios

### Cold Stage 3 compiler provenance

#### binds the cold compiler invocation and revalidates its staged libraries

- Compare cold launch plans with their transcripts and recheck a sealed library
   - Expected: status equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-BOOT-COLD-STAGE3-RECEIPT
step("Compare cold launch plans with their transcripts and recheck a sealed library")
val (out, err, status) = process_run_timeout("sh", ["test/01_unit/scripts/bootstrap_cold_stage3_receipt_test.shs"], 30000)
expect(status).to_equal(0)
expect(out).to_contain("PASS cold Stage 3 planned and transcribed commands")
expect(out).to_contain("PASS cold Stage 3 library set revalidation")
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
