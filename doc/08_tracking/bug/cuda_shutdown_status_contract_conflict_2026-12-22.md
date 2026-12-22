# rt_cuda_shutdown: the declaration says 0 is failure, its caller treats 0 as success

**Bug ID:** `cuda_shutdown_status_contract_conflict_2026-12-22`
**Status:** open (P3)
**Created:** 2026-12-22
**Updated:** 2026-12-22
**File:** `src/lib/nogc_sync_mut/gpu/engine2d/sffi_cuda.spl` (lines 26 and 185)
**Reproducible by:** reading the two lines; no implementation of the function exists
**Shard:** `doc/08_tracking/bug/db/cuda_shutdown_status_contract_conflict_2026-12-22.sdn`

## Description

The `@unsafe` contract of `rt_cuda_shutdown() -> i64` says "0 means the operation failed".
`CudaFfi.shutdown` returns `rt_cuda_shutdown() == 0`, so it reports success for 0.
The other CUDA status functions in `src/runtime/runtime_dynload.c` return a nonzero value
(3 or -3) when no provider is loaded, which fits the caller rather than the declaration.

There is no wrong result today, because no runtime defines the function. A provider written
to the declared contract would make `CudaFfi.shutdown` report the opposite of what happened.

## Needed

Decide the meaning of 0 before the function gets an implementation, then correct the side that is
wrong and add a test of `CudaFfi.shutdown` for both outcomes. Neither side was changed here.
