# Spy memory markers need a binary-safe append-to-fd runtime primitive

Status: open (PR #15886 ships the workaround below)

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
