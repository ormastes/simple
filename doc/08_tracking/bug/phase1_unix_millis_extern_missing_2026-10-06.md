# Phase1 Unix millisecond clock extern missing

The original Linux seed sweep failed the JavaScript compatibility spec with unknown extern rt_time_now_unix_millis. Its Date.now example explicitly requires registering the existing native clock rather than changing the assertion.

Register an interpreter provider using the existing native Unix-microsecond bridge. Convert nonnegative microseconds to integer milliseconds and preserve the native -1 failure sentinel. Avoid floating-point conversion and introduce no clock substitute.

A parsed-Simple registration regression failed before the repair and passed afterward. It requires the timestamp to fall within the actual host Unix-epoch millisecond interval, so a positive monotonic or incorrectly scaled value cannot pass. One namespace compile error was corrected to use the public value::sffi bridge. Enforcing watchdog evidence records exit 0, quiescent 1, peak 4807140 KiB, and maximum sample gap 3069 ms. Evidence is retained under /tmp/simple-unix-millis-repair.

Canonical source d271c43add70ec11858433412d57fe73dadc4a65 passed all five preflight checks after isolating writable Cargo storage. Prepared seed SHA-256 is 45f53775592db419ee85e0f2a6cdb19bf5ec8f814414acb864464bb76bfc0f49. The unchanged original Date.now block now reports one passed example and zero failures through the default Pure-Simple runner with the child binary explicitly pinned. Raw named example output, producer verdict and guarded receipts are retained under /tmp/simple-clock-phase1-products; no structured result.json was fabricated. Whole seed and subsequent phase qualification remain pending.

## 2026-12-23: missing in the native link of Stage 2

A program compiled by the admitted Stage 2 (source eefba6a212f, Cranelift) fails to link with `undefined symbol: rt_time_now_unix_millis`. The function is defined only in `src/runtime/runtime_core_host_services.c`, which that link does not include. `src/lib/nogc_async_mut/async_host/future.spl` was changed to use the microsecond clock. Remaining users in source:

- `src/lib/nogc_sync_mut/sffi/system.spl:360` `time_now_unix_millis`, re-exported by `nogc_sync_mut/ffi`, `nogc_sync_mut/sffi` and `nogc_async_mut/sffi`; no caller in `src` or `examples` was found
- `src/lib/gc_async_mut/gpu/browser_engine/script/js_compat.spl:511` (`Date.now`)
- `src/compiler/70.backend/build_native_pipeline.spl:409`
- `src/plugins/backend_llvm_lib/llvm_lib_translate.spl:398` only declares it

These three calls were found by reading and were not linked. Next: define the symbol beside `rt_time_now_unix_micros` in `runtime_native.c`, or make these callers divide the microsecond clock.
