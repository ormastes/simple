# Native: unpacking an array out of a fresh tuple copies it element by element

- **Status:** closed (fixed in `534d07f1aa41c6b37632b48176949aa87584db6e`, Wave 4P)
- **Severity:** performance, high for pixel buffers
- **Found:** 2026-12-22, Apple M4, `release/1.0.0` `6bbfd89f48a`, LLVM backend, `core-c-bootstrap` runtime

## Symptom

`val (pixels, ck) = f()` with `f() -> ([u32], i64)` emits an inline
`rt_array_len` / `rt_array_new` / `rt_array_get` + `rt_array_push` loop over
`pixels`. Each pair re-validates both array headers. Cost: about 53 ns per
element, so 440 ms of a 455 ms Metal `read_pixels()` at 3840x2160. The download
(0.9 ms), checksum (0.5 ms) and array construction (13.6 ms) were not the cost.

## Cause

`maybe_copy_array_value` (`src/compiler/50.mir/mir_lowering_stmts.spl`) copies
when `init_is_place`. Its own contract says a fresh call result needs no copy.
Disassembly shows the copy loop right after the call that returns the tuple; the
probable reason is that the unpacked element is lowered as a field read of the
temporary tuple and so counts as a place. The exact call site is not confirmed.

## Fix direction

Treat the elements of a tuple temporary that nothing else names as fresh.
Separately, a real copy could be one bulk slot copy instead of a checked
get/push per element.

## Workaround

Return the array alone and pass the scalar another way (`readback_checksum`).
