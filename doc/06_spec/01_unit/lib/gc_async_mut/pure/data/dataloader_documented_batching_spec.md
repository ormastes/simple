# DataLoader documented batching

> Library maintainers execute the actual DataLoader batching example with the complete owner source, preserving private helper access and module scope.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 1 | 1 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# DataLoader documented batching

Library maintainers execute the actual DataLoader batching example with the complete owner source, preserving private helper access and module scope.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Standard Library |
| Status | Active |
| Requirements | doc/08_tracking/bug/dataloader_doc_example_not_iterable_2026-10-30.md |
| Plan | N/A |
| Design | N/A |
| Research | N/A |
| Source | `test/01_unit/lib/gc_async_mut/pure/data/dataloader_documented_batching_spec.spl` |
| Updated | 2026-11-30 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

Library maintainers execute the actual DataLoader batching example with the
complete owner source, preserving private helper access and module scope.

## Purpose and audience

Check that the runnable example initializes loader state through the existing
factory, yields both complete flattened batches in order, and ends empty.

## Scope and requirements

This documentation correction uses the existing unit contract REQ-SSPEC-UNIT.
The original whole-run failure supplies the reproducer, while the existing
batching implementation and pending iterator record define the boundary.
No new feature research, plan, or implementation design is required.

## Preconditions

Run from the repository root with SIMPLE_BINARY identifying the selected
compiler, SIMPLE_LIB pointing to its source library, and a writable TEMP.

## Operator workflow

Run the selected compiler with `test test/01_unit/lib/gc_async_mut/pure/data/dataloader_documented_batching_spec.spl --no-db --no-session-daemon --mode=interpreter`.
Read the owner source, select its first simple fence, and execute the fence
after the full owner source using the canonical same-file doctest composition.

## Expected outcome and evidence

The child exits zero only after comparing the first batch to [1,2,3,4],
the second to [5,6,7,8], and the exhausted next batch length to zero.
Require one executed parent scenario, one pass, and no failures.

## Examples

Four two-feature samples and batch size two produce two flattened batches,
each containing four values. This distinguishes sample count from value count.

## Compatibility and limitations

Custom for-in over DataLoaderIterator remains in development and is shown
only in an explicitly illustrative text fence. This regression does not
implement or qualify that language protocol, native execution, or MC/DC.

## Troubleshooting

A missing compiler or unwritable temporary directory is a harness error.
An array mismatch or nonempty terminal batch is a real batching failure.

## Generation history

Authored 2026-11-30 for the existing DataLoader documentation bug. Generate
the mirrored manual with SPipe docgen and retain actual execution evidence.

## Scenarios

### DataLoader documented batching

<details>
<summary>Advanced: executes initialized batching with ordered flattened values and exhaustion</summary>

#### executes initialized batching with ordered flattened values and exhaustion

- Read the actual DataLoader batching example
   - Expected: fences.len() equals `2`
   - Expected: file_write(path, program) is true
- Execute the same-file example against the existing batching implementation
   - Expected: code equals `0`
- Remove only the owned temporary invocation
   - Expected: root.replace("\\", "/").lower().starts_with(parent.replace("\\", "/").lower() + "/") is true
   - Expected: dir_remove_all(root) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 33 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-UNIT
step("Read the actual DataLoader batching example")
val source = (file_read("src/lib/gc_async_mut/pure/data/dataloader.spl") ?? "").replace("\r\n", "\n")
val fences = source.split("```simple\n")
expect(fences.len()).to_equal(2)
val example = fences[1].split("```")[0]
expect(example).to_contain("create_dataloader(")
expect(example).to_contain("[1.0, 2.0, 3.0, 4.0]")
expect(example).to_contain("[5.0, 6.0, 7.0, 8.0]")
expect(example).to_contain("next_batch().len()")
var lines: [text] = []
for line in example.split("\n"):
    if line.starts_with("        "):
        lines.push(line.substring(8))
    else:
        lines.push(line)
val program = source + "\n\nuse std.spec.*\n" + lines.join("\n") + "\n"
val configured_temp = env_get("TEMP")
val parent = if configured_temp == "": "/tmp" else: configured_temp
val root = secure_temp_dir(parent, "dataloader-example-").unwrap()
val path = root + "/batching.spl"
expect(file_write(path, program)).to_equal(true)
val binary = env_get("SIMPLE_BINARY")
expect(binary.len()).to_be_greater_than(0)
step("Execute the same-file example against the existing batching implementation")
val (stdout, stderr, code) = process_run_bounded(binary, [path], 90000, 1048576)
if code != 0:
    print "DataLoader batching example failed: {stdout}{stderr}"
expect(code).to_equal(0)
step("Remove only the owned temporary invocation")
expect(root.replace("\\", "/").lower().starts_with(parent.replace("\\", "/").lower() + "/")).to_equal(true)
expect(root).to_contain("dataloader-example-")
expect(dir_remove_all(root)).to_equal(true)
```

</details>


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

- **Requirements:** `doc/08_tracking/bug/dataloader_doc_example_not_iterable_2026-10-30.md`


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-SSPEC-UNIT.`
- `REQ-SSPEC-UNIT`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `8409ac79d801525177e8240f02770bea4566e3b14fd459f223ae5485b57b443e`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `8409ac79d801525177e8240f02770bea4566e3b14fd459f223ae5485b57b443e`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `8409ac79d801525177e8240f02770bea4566e3b14fd459f223ae5485b57b443e`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **93/100**; effective score: **93/100**; blockers: **0**.

SSpec documentization score: 93/100
source: 01_unit/lib/gc_async_mut/pure/data/dataloader_documented_batching_spec.spl
mirror: doc/06_spec/01_unit/lib/gc_async_mut/pure/data/dataloader_documented_batching_spec.md (current)
findings: 3 blockers: 0
  narrative=100 structure=100 oracle=80
  traceability=100 evidence=90 coverage=100 maintainability=90
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
01_unit/lib/gc_async_mut/pure/data/dataloader_documented_batching_spec.spl:1:1: advice SSDOC-MNT-007 [maintainability] (-10): research, plan, architecture, or design metadata links are incomplete
  why: Reviewers need selected lifecycle evidence, not inferred project state.
  improve: Link the selected lifecycle artifacts or configure a reasoned scope suppression.
01_unit/lib/gc_async_mut/pure/data/dataloader_documented_batching_spec.spl:1:1: advice SSDOC-ORA-003 [oracle] (-20): 2 unexplained numeric expected value(s)
  why: Reviewers need to know why a magic expected value is authoritative.
  improve: Name the authoritative expected value or add a '# oracle:' explanation.
01_unit/lib/gc_async_mut/pure/data/dataloader_documented_batching_spec.spl:73:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'executes initialized batching with ordered flattened values and exhaustion' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
<!-- sspec-maintain:scorecard:end -->
