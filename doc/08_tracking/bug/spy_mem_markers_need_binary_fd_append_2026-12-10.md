# Spy memory markers need a binary-safe append-to-fd runtime primitive

Status: verification-pending (fix landed on branch work/release/spy-fd-append-20261210; not verified natively)

## Problem
`driver_mem_snapshot.spl` emits Spy Entry/Exit phase markers (96-byte
TraceEventV1 records) when SIMPLE_MEM_SNAPSHOT_FILE and SIMPLE_SPY_TRACE_FILE
are both set. The runtime has no binary-safe append to an fd:
`rt_mem_snapshot_append_flush` requires the record to end in `\n` and is text
only, and there is no `rt_file_append_bytes`.

## Workaround in place
- The trace path is claimed at begin with `rt_mem_snapshot_open` (O_EXCL |
  O_NOFOLLOW) and released immediately.
- Markers are buffered in a Simple `[u8]` (about 192 bytes per sample) and
  written once at finish/abort with `file_write_bytes`.

## Consequences
- The buffer lives on the heap the probe measures, so `heap_live_bytes` is
  biased by roughly 192 B per sample. `simple spy profile --mem` says its heap
  values are approximate for this reason.
- `buffer = buffer + record` re-copies the buffer each sample (quadratic).
- A small window remains between the claim and the final write; an abort before
  finish loses all markers.

## Fix
Add `rt_mem_trace_append_bytes(fd, ptr, len)` (binary safe, flush per record)
with C (`src/runtime/runtime.c`, Windows and POSIX) and Rust twins, register it
with the interpreter externs and runtime symbol lists, keep the claim fd open
for the build, and append each marker at its sample. Then drop the in-heap
buffer and `file_write_bytes`.

## Resolution (2026-12-10, verification-pending)
- Added `rt_mem_trace_append_bytes(fd, ptr, len)` (binary safe, write loop +
  flush per record, NUL and non-newline records accepted): C in
  `src/runtime/runtime.c` and `runtime_legacy_core.c` (Windows `WriteFile` +
  `FlushFileBuffers`, POSIX `write` + `fsync`), Rust twin in
  `src/compiler_rust/runtime/src/mem_snapshot.rs`.
- Added the array-valued twin `rt_mem_trace_append_array(fd, [u8])` (C in
  `runtime_native.c`, Rust in `mem_snapshot.rs`) because compiled `[u8]` is a
  runtime array value, not a ptr/len pair. Registered in the interpreter
  externs, `runtime_symbols.rs` and `codegen/runtime_sffi.rs`.
- `driver_mem_snapshot.spl` keeps the claimed trace fd open and appends each
  marker at its sample; the in-heap buffer and `file_write_bytes` are gone.
- C test: `test/01_unit/runtime/mem_trace_append_bytes_test.c`.
- Remaining: each sample still encodes a transient 96/192-byte `[u8]` marker
  (`mem_snapshot_spy_markers_v1`) after the snapshot record, so heap values
  after the first sample can still include that transient; the `spy profile
  --mem` caveat is reworded, not removed. Native verification is not done.
- Review fixes (Fable, FIX-FIRST): both symbols added to the bootstrap capsule
  requested/owned lists (`native_project/tools.rs`, `tests.rs`,
  `linker/native_binary/stubs.rs`, native_all re-export) and `api_registry.sdn`;
  EINTR retried; per-record fsync dropped (write-through only); record cap 4096;
  fd trust boundary documented; interpreter mapping fixed (array name only,
  non-int element fails). The capsule-list change is `cargo check`-clean but the
  `test_bootstrap_mutex_capsule_*` / `mixed_native_all_*` tests were not run
  (the simple-compiler test target does not build on this Windows host: unrelated
  `run_consume` import error).
