# Verifying a resumed Stage 3 compiler invocation

> After an interrupted bootstrap, Stage 3 must inherit the sources admitted by Stage 2 and run the worker settings recorded for this attempt. This scenario lets a release maintainer compare the launcher's planned command with the worker's actual transcript, including arguments containing spaces.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 1 | 1 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Verifying a resumed Stage 3 compiler invocation

After an interrupted bootstrap, Stage 3 must inherit the sources admitted by Stage 2 and run the worker settings recorded for this attempt. This scenario lets a release maintainer compare the launcher's planned command with the worker's actual transcript, including arguments containing spaces.

## At a Glance

| Field | Value |
|-------|-------|
| Feature IDs | REQ-BOOT-STAGE3-RESUME-INVOCATION |
| Category | Bootstrap |
| Status | Active |
| Requirements | doc/02_requirements/feature/bootstrap_compiler_backend_stage_split.md |
| Plan | doc/03_plan/agent_tasks/pure_simple_full_cli_bootstrap_recovery.md |
| Design | doc/05_design/compiler/bootstrap/stage3_provenance_safe_recovery.md |
| Research | doc/01_research/local/pure_simple_full_cli_bootstrap_recovery.md |
| Source | `test/03_system/app/bootstrap/feature/stage3_resume_invocation_spec.spl` |
| Updated | 2026-12-11 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

After an interrupted bootstrap, Stage 3 must inherit the sources admitted
by Stage 2 and run the worker settings recorded for this attempt. This
scenario lets a release maintainer compare the launcher's planned command
with the worker's actual transcript, including arguments containing spaces.

**Feature ID:** REQ-BOOT-STAGE3-RESUME-INVOCATION
**Category:** Bootstrap
**Status:** Active
**Requirements:** doc/02_requirements/feature/bootstrap_compiler_backend_stage_split.md
**Plan:** doc/03_plan/agent_tasks/pure_simple_full_cli_bootstrap_recovery.md
**Design:** doc/05_design/compiler/bootstrap/stage3_provenance_safe_recovery.md
**Research:** doc/01_research/local/pure_simple_full_cli_bootstrap_recovery.md

## Evidence checked

1. Recover the Stage 2 builder's argument digest from its command
   transcript. The recorded resource controls are excluded from the parent
   hash, which covers the environment and argv supplied by the builder.
2. Use the reconstructed digest and the fixture admission receipt to
   identify the parent invocation. The child inherits the ordered source
   arguments and entry-closure setting from that parent.
3. Run the real Stage 3 worker with a command-only compiler fixture. The
   resumed verifier reconstructs the expected environment and argv from
   the receipt and compares them with the recorded worker invocation.

The per-file case activates library units and includes the Stage 3 marker.
The whole-program case uses a flat compiler and monitor-mode memory
accounting. A flat receipt carrying unit-bundle fields must be rejected.

## Examples

Run the executable specification from the repository root.

```sh
bin/simple test test/03_system/app/bootstrap/feature/stage3_resume_invocation_spec.spl
```

Use the shell probe to inspect the worker diagnostics directly.

```sh
sh test/01_unit/scripts/bootstrap_resume_invocation_receipt_test.shs
```

The SSpec requires status zero and the final line below. The probe also
prints a separate parent-digest result before testing the child.

```text
PASS Stage 3 parent command digest
PASS Stage 3 resumed worker command and manifest policy
```

## Diagnosing a failure

| Evidence changed by the fixture | What must happen |
|---------------------------------|------------------|
| Declared argv length no longer matches its payload | Parent command recovery fails. |
| Shard budget uses the malformed spelling `000` | Resource transport validation fails. |
| The Linux fixture records an unexpected SIMPLE_SHARD_MEM_CLAMP setting | The parent digest is refused. |
| The manifest changes the go-to-end setting | The child invocation fails verification. |
| The worker's Stage 3 marker changes from 1 to 0 | Verification detects the environment mismatch. |
| A recorded source changes from `src/app` to `src/lib` | Verification detects the argv mismatch. |

For a parent failure, inspect the encoded rows and the admitted parent
digest first. For a child failure, compare the manifest settings and the
ordered environment and argv, preserving spaces in a single argument.
The fixture passes commands through its watchdog and stubs the Stage 2
certificate check. Compiler output, peak memory and
full Stage 4 admission require evidence from a native bootstrap.

## Interpreting a transcript row

The record type identifies the role of a payload. The decimal length
counts the payload bytes and makes boundaries explicit. A space within a
source path remains part of that one argument.

```text
argv:8:--source
argv:7:src/app
```

The mutation case changes the second payload to `src/lib`, also seven
bytes long. The row still has a valid length. The verifier must catch
the changed source by checking it against the authorized command.

When tracing a mismatch, collect these pieces from the same attempt:

- The Stage 2 transcript and admission's `build_args_sha256`.
- The snapshot that binds the source-policy helper used for recovery.
- The resumed policy fields and `stage3_build_args_sha256`.
- The Stage 3 worker transcript, including the compiler and source argv.

## Related material

The [stage-split requirements](../../../../../02_requirements/feature/bootstrap_compiler_backend_stage_split.md) establish which compiler produces each stage.
The [recovery plan](../../../../../03_plan/agent_tasks/pure_simple_full_cli_bootstrap_recovery.md) and [local research](../../../../../01_research/local/pure_simple_full_cli_bootstrap_recovery.md) cover the recovery workflow.
The [Stage 3 recovery design](../../../../../05_design/compiler/bootstrap/stage3_provenance_safe_recovery.md) describes the parent admission and retained evidence.

## Scenarios

### Stage 3 resumed compiler invocation

#### binds the admitted parent source policy and selected worker settings

- Replay the recorded worker against the admitted parent and build settings
   - Expected: status equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-BOOT-STAGE3-RESUME-INVOCATION
step("Replay the recorded worker against the admitted parent and build settings")
val (out, err, status) = process_run_timeout("sh", ["test/01_unit/scripts/bootstrap_resume_invocation_receipt_test.shs"], 30000)
expect(status).to_equal(0)
expect(out).to_contain("PASS Stage 3 resumed worker command and manifest policy")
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
- **Plan:** `doc/03_plan/agent_tasks/pure_simple_full_cli_bootstrap_recovery.md`
- **Design:** `doc/05_design/compiler/bootstrap/stage3_provenance_safe_recovery.md`
- **Research:** `doc/01_research/local/pure_simple_full_cli_bootstrap_recovery.md`


</details>
