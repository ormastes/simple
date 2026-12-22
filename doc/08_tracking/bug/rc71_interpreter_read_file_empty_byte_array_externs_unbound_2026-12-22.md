# rc.71 interpreter: io_runtime.read_file returns empty text for a readable file

- Status: fix-implemented-verification-pending (source on release/1.0.0 carries the change; no binary built from it was run for this record)
- Severity: P1
- Observed: 2026-12-22 on rc.71 `simple.exe run`, Windows x86_64 (sha256 3cc67ee38ab1fdf46576b671f47ae6fa429f18d30dd8dc2dacc66ff4490b183f, tag commit 8d226d6a95bd; the binary itself looks older)
- Separate from `interpreter_index_store_leaves_unknown_value_rc71_2026-12-13`: the failing program below has no index store.

## Symptom

Run from the repository root, reading `VERSION` (11 bytes) through
`std.nogc_sync_mut.io_runtime`:

```
file_read len 11
read_file len 0
result err external text at byte -1: external text byte buffer allocation failed
```

`read_file` and `read_file_text` turn the error into `""`, so a caller cannot
tell it from an empty file. `read_file_text_result` shows the error.

## Cause

The text codec path allocates through `rt_byte_array_new` and checks
`rt_array_data_ptr`. The rc.71 interpreter binds neither, so both return nil
(measured with a direct extern call: `arr nil`, `ptr nil`) and the allocation
is reported as failed. The library used was the current release/1.0.0 source,
so this is also a library newer than the binary.

`seed_interpreter_text_codec_file_io_empty_2026-10-19` has the same message on
the Rust seed, where the externs exist but behave differently.

## Workaround on rc.71

Use `io_runtime.file_read`, or call `read_file_text_result` and handle `Err`.

## State on release/1.0.0

`interpreter_run_abi.spl:3480` and `:3716` bind both externs. Existing cover for
the allocation: `interpreter_tier2_abi_and_object_dispatch_spec.spl`. Not run here.
The error-to-empty-text conversion in `read_file` is unchanged.
