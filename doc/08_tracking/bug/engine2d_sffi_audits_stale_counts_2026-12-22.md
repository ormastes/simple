# Two Engine2D SFFI audits already fail on release/1.0.0 because their counts are stale

**Bug ID:** `engine2d_sffi_audits_stale_counts_2026-12-22`
**Status:** open (P3)
**Created:** 2026-12-22
**Updated:** 2026-12-22
**File:** `scripts/audit/engine2d-cuda-sffi-contracts.shs`, `scripts/audit/webgpu-sffi-owner-authority.shs`
**Reproducible by:** `sh scripts/audit/engine2d-cuda-sffi-contracts.shs; sh scripts/audit/webgpu-sffi-owner-authority.shs`
**Shard:** `doc/08_tracking/bug/db/engine2d_sffi_audits_stale_counts_2026-12-22.sdn`

## Description

Both exit 1 on 81a00fccbfd2a, before any other change:

- CUDA: expects 23 `rt_cuda_*` and `rt_engine2d_*` declarations, `sffi_cuda.spl` has 31. It prints
  "Engine2D CUDA extern inventory changed without contract review". The checks after the count do not
  run, among them the rule that six named functions must stay without an implementation.
- WebGPU: expects 11 `@unsafe(reason: "raw WebGPU` labels, `webgpu_sffi.spl` has 10. The label of
  `rt_webgpu_upload_pixels` now starts with "WebGPU upload reads pixel_count". It prints nothing.

`scripts/check/guard_wiring_unwired_baseline.txt` lists the CUDA audit as not wired to any gate, so nothing
reported the failure.

The commits that caused this are not known: both files and both audits come from the history squash
7a26d97c1110 (2026-12-20).

## Needed

A contract review of the 8 additional CUDA declarations and of the upload label, then new counts.
The counts must not be raised only to make the audits pass.
