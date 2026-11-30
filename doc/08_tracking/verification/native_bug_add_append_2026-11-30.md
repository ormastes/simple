# Native bug-add append and end-of-file verification

The Linux x86-64 phase 1 compiler built `src/app/bug_add/main.spl` from source `7cfd4e7b6f11bab19a14992aeab65ff82c878871` with matching library and runtime sources. The application entry point and synchronous database owner files matched release `1608d7a7bb2d19a55f5e3b46c8a32006263bb31e`. [Issue #17](https://github.com/ormastes/simple/issues/17) · [Published phase 1 handoff](https://github.com/ormastes/simple/actions/runs/46263828321/artifacts/15312643098)

The build driver reached linking with 109 objects and timed out with exit 124. The ELF and link receipt appeared after the timeout. The executable SHA-256 matched the link receipt before and after the diagnostic run. Its digest was `13d5375fc2551451cbc803093348f1e89331fc95ab6bbe5c8a48787c3c4d9319`. The phase 1 compiler digest was `aebe74742803efdca265b0a79815b14bb1806c37fa48e655a3e8b6f0f544dacf`.

The native executable ran only in disposable directories. The probes supplied the current `--id`, `--severity`, `--title`, `--file`, `--line`, and `--date` flags.

| Probe | Result |
| --- | --- |
| Create and append | Both commands exited zero and the resulting database contained both IDs. |
| Duplicate ID | The command exited 1, printed the duplicate-ID diagnostic, and left the database byte-for-byte unchanged. |
| Append at end of file | After removing the final newline from a copy of the valid database, the command exited zero and retained both old IDs alongside the new ID. |
| Malformed existing file | The command exited 1 and preserved the original bytes. It printed the same generic diagnostic as the duplicate case, so the check for a specific malformed-file message failed. |
| Existing table with a bad checksum | The command exited 1 with the no-replace diagnostic and preserved the original bytes. |
| Dangling database symlink | The command exited 1 with the no-replace diagnostic, retained the link and left the target absent. |
| Missing database parent | The command exited 1 with the no-replace diagnostic and left the path absent. |

The final three probes use the corresponding inputs from `test/02_integration/app/bug_add_database_preservation_spec.spl`. These results cover the exercised native operations. Successful build completion, managed CLI dispatch, and full runner qualification remain pending.
