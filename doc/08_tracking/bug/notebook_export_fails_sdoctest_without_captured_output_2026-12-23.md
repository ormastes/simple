# A notebook cell without captured output exports to a document that fails `simple test --sdoctest`

**Status:** FIXED 2026-12-23 (P2). Decided by the coordinator after a review: an unknown output is not an empty one.

`simple_lab/export_sdoctest.spl` writes a code cell as `>>> ` lines and the captured output below. A cell that was never
run has no captured output, so nothing follows the prompt. The runner (`test_runner/nogc_sync_mut/sdoctest/runner.spl`)
compares the output with the text after the prompt and says:

```
Output mismatch: expected <>, got <Hello, Simple Lab!
>
```

The header of the exporter still says that the runner looks only at the exit code. The runner compares now; the exporter
was not adapted.

## Seen with

- `test/01_unit/app/simple_lab/export_sdoctest_spec.spl`: 8 passed, 1 failed ("produces output that passes ...").
- `test/02_integration/app/jupyter_kernel_export_comm_spec.spl`: 1 passed, 1 failed, with a `bin/simple` that can start
  processes. Until 2026-12-23 it did not get that far: its fixture directory has no tracked file, so in a fresh checkout
  the first write failed. The spec writes below the temporary directory now. The reply of the exporter is right.

Both with the seed.

## Repaired

A cell that never ran (no execution count and no output) becomes a fence without prompts. The runner has always run such a
fence and passed it when it ends without an error; it compares nothing. So no new block modifier is needed. A cell that
ran keeps its prompts and the exact comparison, also when it printed nothing: that output is known. The header of the
exporter says so now.

With a `bin/simple` that can start processes: `export_sdoctest_spec` 13 of 13, with cases for a cell that prints, a cell
that ends with an error (the document fails) and a cell that ran without output and now prints (the document fails);
`jupyter_kernel_export_comm_spec` 2 of 2.
