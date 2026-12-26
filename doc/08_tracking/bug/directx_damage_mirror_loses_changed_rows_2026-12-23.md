# The DirectX host mirror keeps old pixels after a damaged readback

**Bug ID:** `directx_damage_mirror_loses_changed_rows_2026-12-23`
**Status:** verification_pending (P1)
**Created:** 2026-12-23
**Updated:** 2026-12-26
**File:** `src/lib/gc_async_mut/gpu/engine2d/backend_directx.spl`
**Reproducible by:** `test/01_unit/lib/gpu/engine2d/directx_damage_mirror_spec.spl`
**Shard:** `doc/08_tracking/bug/db/directx_damage_mirror_loses_changed_rows_2026-12-23.sdn`

## Description

`read_pixels_damaged` reads each changed rect back from the device and writes its rows into the kept host
mirror. It did so through `var mir = self.damage_mirror`. Compiled code copies an array at such a binding
(`native_struct_array_field_read_leaks_copy_2026-11-24`), so the rows went into the copy: the mirror, which
is what the caller gets, kept the old pixels, and one copy of the surface was left behind per rect. The
interpreter puts the local back into the field and was right.

## Fix

The loop is a method of its own, `_write_damage_patch`, so that it can be tested without a device. Compiled
code writes through the field; the interpreter still takes the mirror, writes and puts it back.

## Evidence

- `directx_damage_mirror_spec.spl`, native Windows program (rc.71 with the local workaround patches): 0 of 2
  cases pass before the fix (the old colour is still there), 2 of 2 after it.
- `directx_damage_mirror_spec.spl`, Windows x86_64 seed (`--mode=interpreter`, source `4b545a5caf7ca8b06624cf24cf2285aebaa50131`, seed sha256 `9fe7046adce7afbb88b8e664f325a12eaabf7f2f2d53144136904ad00d4c4f4d`): 4 of 4 cases pass (exit 0, 4.4s) on 2026-12-26 (2 regression cases for clipping and empty/undersized patches were added after the rc.71 run).

## Remaining

- Not run on a DirectX device. The fix is verification-pending.
