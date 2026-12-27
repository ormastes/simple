# The DirectX host mirror keeps old pixels after a damaged readback

**Bug ID:** `directx_damage_mirror_loses_changed_rows_2026-12-23`
**Status:** CLOSED (2026-12-27)
**Created:** 2026-12-23
**Updated:** 2026-12-27
**File:** `src/lib/gc_async_mut/gpu/engine2d/backend_directx.spl`
**Reproducible by:** `test/01_unit/lib/gpu/engine2d/directx_damage_mirror_spec.spl`
**Prevention spec:** `test/01_unit/lib/gpu/engine2d/directx_damage_mirror_hw_prevention_spec.spl`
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
- `directx_damage_mirror_spec.spl`, native Windows MSVC stage2 (`x86_64-pc-windows-msvc`, `--backend llvm --threads 1`, exe sha256 `b92df54603d379b51b0c2409abaeb6c8b8202857adee73988107f6e687271ef0`): 4 of 4 cases pass (exit 0) on 2026-12-27.
- `directx_damage_mirror_hw_prevention_spec.spl`, native Windows MSVC stage2 on live `Intel(R) UHD Graphics 770` DirectX 11 hardware (`spl_directx.dll` sha256 `603b95e22effee3368ef2bca96dbbbf209e1ff3e8c36cfb17d7e92b534616d20`, exe sha256 `63b726e94f03f4c191e099455bf53c36e45e90134fbe39a34bbf75bd31276dc7`): 1 of 1 comprehensive live-device spec passes (exit 0) on 2026-12-27.

## Closure (2026-12-27)

Closed on `DESKTOP-VMF96U6` (Windows x86_64, `Intel(R) UHD Graphics 770`, DirectX 11 hardware) by Lane W-DX1.
Full verification record: `doc/08_tracking/evidence/win_dx1_damage_mirror_hw_2026-12-27.md`.

While compiling the native Windows closure of `DirectXBackend`, two pre-existing `E1003` (`char` returned where
`text` is declared) errors were also fixed with 1-line `.substring(index, index + 1)` changes:
- `src/lib/gc_async_mut/gpu/engine2d/glyph.spl:34` (`_e2d_char_from_code`)
- `src/lib/common/encoding/sfnt.spl:334` (`_sfnt_char_from_code`)

`SEED_EXE` interpreter re-run of `directx_damage_mirror_spec.spl` passed 4/4 (1718ms, exit 0) after those fixes.
