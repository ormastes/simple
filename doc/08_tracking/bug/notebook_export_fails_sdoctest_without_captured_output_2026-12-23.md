# A notebook cell without captured output exports to a document that fails `simple test --sdoctest`

**Status:** OPEN (P2)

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

## To decide

What a cell without captured output should mean in the document. The block modifier `ignore_output` exists, but the runner
then reports the block as skipped and not as passed. The other way is to refuse the export, or to run the cell for its
output.
