# Evidence: Lane W-DX1 — DirectX 11 Damage Mirror Live Hardware Closure (2026-12-27)

- **Bug:** `directx_damage_mirror_loses_changed_rows_2026-12-23` (P1, `platform_specific`, `app_lib.ui`)
- **Host:** `DESKTOP-VMF96U6`, Windows `x86_64`, live `Intel(R) UHD Graphics 770` (`dxgi-vendor=0x8086 device=0x4680 rev=12`, feature level `0xb100`, 128 MB dedicated VRAM, adapter identity `0x09f71b7f38ce265c`)
- **Worktree / Branch / Base SHA:** `C:\dev\wt-win-dx1`, `work/win-dx1-damage-mirror-hw-20261227`, `9b3724ab974f66584090ddaa87e454b2aef3bca0`
- **Compiler (`STAGE2_MSVC_EXE`):** `stage2-admitted\simple.exe` SHA-256 `54e02ebe664a968b99a186831863d879b38fc7b324897c793ed52c45e7fbd088`
- **Seed (`SEED_EXE`):** `stage2-runtime-authority\simple.exe` SHA-256 `d806cbe85e7275669650aa903554da341f6acc337402cdb17cbd8a3b4e0144dc`
- **DirectX SFFI DLL (`build/sffi/spl_directx.dll`):** built via `scripts/build/build_spl_directx.shs --msvc` (`clang-cl`), SHA-256 `603b95e22effee3368ef2bca96dbbbf209e1ff3e8c36cfb17d7e92b534616d20`

## Compile-time unblocking fixes (2 lines)

Building the `DirectXBackend` entry closure with `STAGE2_MSVC_EXE` surfaced two pre-existing `E1003` (`char` vs `text`) return-type errors:
1. `src/lib/gc_async_mut/gpu/engine2d/glyph.spl:34` (`_e2d_char_from_code`): `return chars[index]` -> `return chars.substring(index, index + 1)`
2. `src/lib/common/encoding/sfnt.spl:334` (`_sfnt_char_from_code`): `return chars[index]` -> `return chars.substring(index, index + 1)`

## Test Results

### 1. `spl_directx_selftest.exe` (live Intel UHD 770 DX11)
- `available=1 adapter_count=2 dev=4294967297 identity=0x09f71b7f38ce265c`
- `4K 3840x2160 x3 alloc/clear/checksum/free PASSED`
- `D3D11 standalone fence create/wait/timeout/invalid-handle PASSED`
- `GPU timestamps: t0=12649037800 t1=12649039275 freq=19200000 Hz disjoint=0 elapsed=76822 ns`
- `spl_dx3d_* shared-device 3D render + readback PASSED`
- `SimpleGpuProviderAbiV1 DirectX provider roundtrip PASSED`
- `ALL CHECKS PASSED` (exit 0)

### 2. `directx_damage_mirror_spec.spl` (native MSVC `STAGE2_MSVC_EXE`)
- Executable: `build/tests/directx_damage_mirror_spec.exe` (8352768 B, SHA-256 `b92df54603d379b51b0c2409abaeb6c8b8202857adee73988107f6e687271ef0`)
- Result: **4/4 PASS** (`RUN_EXIT=0`):
  - `it shows a rect that was read back from the device ... ok`
  - `it keeps an earlier rect when a second one follows ... ok`
  - `it clips rects that extend past the mirror edge without wrapping rows ... ok`
  - `it ignores empty mirrors and undersized patches safely ... ok`

### 3. `directx_damage_mirror_hw_prevention_spec.spl` (native MSVC `STAGE2_MSVC_EXE`, live DX11)
- Executable: `build/tests/directx_damage_mirror_hw_prevention_spec.exe` (8354816 B, SHA-256 `63b726e94f03f4c191e099455bf53c36e45e90134fbe39a34bbf75bd31276dc7`)
- Executed with `SIMPLE_SPL_DIRECTX_PATH=C:\dev\wt-win-dx1\build\sffi\spl_directx.dll`
- Result: **1/1 PASS** (`RUN_EXIT=0`):
  - Verified live D3D11 device initialization (`device_handle > 0`, `device_identity > 0`, `d_framebuffer > 0`, `cpu_fallback_used == false`, `leaf == "leaf=native-d3d11"`)
  - Initial `clear` + full readback into `damage_mirror` (`8192` bytes, 2048 px)
  - Clean reuse (`0` bytes read back)
  - Tracked damaged sub-rect 1 (`12x6`, `288` bytes read back, updated inside, preserved 1976 background px)
  - Repeated tracked damaged sub-rect 2 (`10x8`, `320` bytes read back, updated rect 2, preserved rect 1 and 1896 background px)
  - Overlapping tracked damaged sub-rect 3 (`12x6`, `288` bytes read back, updated rect 3, preserved remaining 40 px of rect 1, 80 px of rect 2, and 1856 background px)
  - Staged multi-rect damage (`4x4` + `6x5`, `184` bytes read back, updated both staged rects, preserved prior rects and 1810 background px)
  - Full GPU `read_pixels()` matched `after_staged` and `b.damage_mirror` pixel-for-pixel across all 2048 pixels

### 4. `directx_damage_mirror_spec.spl` (`SEED_EXE --mode=interpreter --no-session-daemon`)
- Result: **4/4 PASS** (1718ms, `SEED_EXIT=0`)
