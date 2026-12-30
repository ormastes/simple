# Phase1 Unix millisecond clock extern missing

Status: closed

The original Linux seed sweep failed the JavaScript compatibility spec with unknown extern rt_time_now_unix_millis. Its Date.now example explicitly requires registering the existing native clock rather than changing the assertion.

Register an interpreter provider using the existing native Unix-microsecond bridge. Convert nonnegative microseconds to integer milliseconds and preserve the native -1 failure sentinel. Avoid floating-point conversion and introduce no clock substitute.

A parsed-Simple registration regression failed before the repair and passed afterward. It requires the timestamp to fall within the actual host Unix-epoch millisecond interval, so a positive monotonic or incorrectly scaled value cannot pass. One namespace compile error was corrected to use the public value::sffi bridge. Enforcing watchdog evidence records exit 0, quiescent 1, peak 4807140 KiB, and maximum sample gap 3069 ms. Evidence is retained under /tmp/simple-unix-millis-repair.

Canonical source d271c43add70ec11858433412d57fe73dadc4a65 passed all five preflight checks after isolating writable Cargo storage. Prepared seed SHA-256 is 45f53775592db419ee85e0f2a6cdb19bf5ec8f814414acb864464bb76bfc0f49. The unchanged original Date.now block now reports one passed example and zero failures through the default Pure-Simple runner with the child binary explicitly pinned. Raw named example output, producer verdict and guarded receipts are retained under /tmp/simple-clock-phase1-products; no structured result.json was fabricated. Whole seed and subsequent phase qualification remain pending.

## 2026-12-23: missing in the native link of Stage 2

A program compiled by the admitted Stage 2 (source eefba6a212f, Cranelift) failed to link with `undefined symbol: rt_time_now_unix_millis`. The function, like `rt_time_millis`, is defined only in `src/runtime/runtime_core_host_services.c`, which the default list of C files lacked. 7db7a342452 added the file to that list later the same day, so the callers stay as they are.

| caller | use | unit wanted |
|---|---|---|
| `sffi/system.spl` `time_now_unix_millis`, `time_millis` | wrappers, no caller found in `src` or `examples` | ms |
| `js_compat.spl` `js_date_now` | `Date.now` | Unix ms |
| `build_native_pipeline.spl` `current_time_ms` | `compile_time_ms`, `link_time_ms`, texts that end in `ms` | ms |
| `build_log.spl` `time_millis` | step duration | ms |
| `incremental.spl` | `mtime_ms` | ms |
| `layout_recorder.spl` | difference times 1000 | ms in, microseconds out |

The C function divides the Unix microsecond clock by 1000. No timeout, log stamp or file name is built from these functions. `clock_units.spl` compares the clocks in a native program, `js_compat_spec` in the interpreter.

Closed 2026-12-23: the admitted Stage 2 (source eefba6a212f, sha256 12300caf1aed) passes `default_runtime_functions_native_spec` 8/8 with the changed list. It reads the list from the source tree, so the old compiler tests the repair.
