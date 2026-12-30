# DirectX resident arena calls an epoch function that does not exist in that form

**Bug ID:** `directx_resident_epoch_contract_mismatch_2026-12-23`
**Status:** verification_pending (P1)
**Created:** 2026-12-23
**Updated:** 2026-12-23
**File:** `src/lib/gc_async_mut/gpu/engine2d/directx_resident_2d.spl`
**Reproducible by:** `test/01_unit/lib/gpu/engine2d/directx_resident_epoch_spec.spl`
**Shard:** `doc/08_tracking/bug/db/directx_resident_epoch_contract_mismatch_2026-12-23.sdn`

## Description

Every program that imports the file fails to compile, for example the window manager and everything
that uses `gpu_web/layout/manager.spl`. In the file:

- `engine2d_gpu_epoch_admit` was called twice with 9 arguments. It takes 4: request, ring token,
  device available, capabilities.
- The refusal built `Engine2dGpuEpochReceipt` with fields it does not have (`frame_id`,
  `payload_lease`, `fallback_used`, `route_reason` and others) and left out required ones.
- `SosixOperationSlot.occupied` does not exist.
- Reason codes were passed as `u16`; the constants are `u32`.
- The header says frames go through the bounded store. No code did that, so there was no ring token.

## Where it comes from

c69bbf8fc5a9 (2026-12-20) added the file in this state. `gpu_epoch.spl` has had no other commit on
release/1.0.0 since the squashed history of the same day. No open pull request or branch with a
repair was found. The tips of release/1.0.0 (d193fca978c19) and main (0ccc12d5753e1) have the same
two calls.

## Fix

The file follows `metal_resident_2d.spl`. What the old arguments stood for is not documented; read
from their names in the old receipt, they are covered like this:

| Old | Now |
|---|---|
| device available (constant `true`) | the caller's `device_available` |
| required and supported capabilities | required ones follow from the profile, supported ones are the caller's `caps` |
| fallback used, readback avoided, fallback reason | not in the epoch receipt; the route and fallback level are in `DirectXOffloadReceipt` |
| truth labels (none) | set to none by the function itself |
| capacity 16 | the real limit of the bounded store, which now refuses too many rows |

A refused frame is terminal, has no token and proves nothing. `frame.generation` is now the
generation of the store, as for Vulkan and Metal, and no longer the arena generation.

## Verified

The six cases of the spec as a native program: 35 checks, 0 failures (rc.71, Windows). They need no
DirectX device. The spec itself was not run: the interpreter of rc.71 corrupts indexed writes.

## Not verified, and open

- No frame was run on a DirectX device.
- `directx_2d_full_parity_spec.spl` expects `evidence_qualifies` and `device_execution_proven` to be
  true on a device. `engine2d_directx_resident_slice_run` reports `device_timestamp_available: false`,
  and `engine2d_gpu_device_evidence_qualifies` requires device timestamps. By reading, these two
  checks must fail on real hardware. The rule was not loosened; the module needs a D3D11 timestamp
  query, or the spec must expect false.
- When a slice run fails after a queued frame, `last_phase` stays `queued`: an epoch cannot be
  advanced to `rejected`. `device_execution_proven` is false in that case.
