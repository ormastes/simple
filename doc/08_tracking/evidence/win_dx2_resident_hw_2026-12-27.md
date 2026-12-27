# Lane W-DX2 — Windows DirectX 11 Live Hardware Evidence (2026-12-27)

- **Bug:** `directx_resident_report_cannot_qualify_2026-12-25`
- **Status:** `CLOSED` (`6/6 PASS` on live **Intel(R) UHD Graphics 770** DirectX 11 hardware + `6/6 PASS` on `SEED_EXE` interpreter)
- **Workspace:** `C:\dev\wt-win-dx2`
- **Branch / Source SHA:** `work/win-dx2-resident-parity-hw-20261227` @ `8506287fc05db9492a87666937c54a8fda7023fa`
- **Host:** `DESKTOP-VMF96U6` (`windows_x86_64`)
- **GPU Adapter:** `Intel(R) UHD Graphics 770` (`dxgi-vendor=0x8086 device=0x4680 rev=12`, VRAM 128 MB, Feature Level `0xb100`)

## Artifacts & SHA-256 Digests

| Artifact | Path | Size | SHA-256 |
|----------|------|-----:|---------|
| `spl_directx.dll` | `build/sffi/spl_directx.dll` | — | `54DCCCEA7C3E8C5E762424495ECAA39D87038128DA07E839546CDFFA00C3DE0A` |
| `spl_directx_selftest.exe` | `build/sffi/spl_directx_selftest.exe` | — | `838997E1261B76377F2C31CB2E54BE13B96ABABA9434A0D84077312E844801D5` |
| `dx_resident_only_probe.exe` | `build/win_dx2/dx_resident_only_probe.exe` | 4,926,976 B | `b88f308c429e3aa24095bc59ef2be46ec8c544cf49a551e339629aee8ad5b05b` |
| `dx_parity_runner.exe` | `build/win_dx2/dx_parity_runner.exe` | 8,324,608 B | `6914f70dbe6d2bdc64bec1d132b2630370dd4b7d121ef6b51834e04a243d6efd` |
| `STAGE2_MSVC_EXE` | `stage2-admitted/simple.exe` | 70,815,232 B | `54e02ebe664a968b99a186831863d879b38fc7b324897c793ed52c45e7fbd088` |
| `SEED_EXE` | `stage2-runtime-authority/simple.exe` | 23,152,128 B | `d806cbe85e7275669650aa903554da341f6acc337402cdb17cbd8a3b4e0144dc` |

## 1. `spl_directx.dll` Build & Selftest — PASS

Command: `sh scripts/build/build_spl_directx.shs` (exit `0`)

- `available=1 adapter_count=2`
- `4K 3840x2160 x3 alloc/clear/checksum/free PASSED`
- `D3D11 standalone fence create/wait/timeout/invalid-handle PASSED`
- `GPU timestamps: t0=12328817438 t1=12328818778 freq=19200000 Hz disjoint=0 elapsed=69791 ns`
- `adapter='Intel(R) UHD Graphics 770' driver='dxgi-vendor=0x8086 device=0x4680 rev=12' vram=128 MB fl=0xb100`
- `spl_dx3d_* shared-device 3D render + readback PASSED`
- `SimpleGpuProviderAbiV1 DirectX provider roundtrip PASSED`
- `ALL CHECKS PASSED`

## 2. Native `directx_resident_2d.spl` Live D3D11 Probe (`dx_resident_only_probe.exe`) — PASS

Built with `STAGE2_MSVC_EXE native-build --target x86_64-pc-windows-msvc --backend llvm --threads 1 --entry-closure --source src/lib --entry build/win_dx2/dx_resident_only_probe.spl -o build/win_dx2/dx_resident_only_probe.exe` (exit `0`, strict `file -> obj`, `SIMPLE_FILE_WORKERS=1`).

Run output (`SIMPLE_SPL_DIRECTX_PATH=C:\dev\wt-win-dx2\build\sffi\spl_directx.dll`, exit `0`):
- `REPORT_SUMMARY: frames=4/4;rebuilds=0;scene_uploads=1;scene_upload_bytes=24;scene_reuses=3;dispatches=4;proof_readbacks=1;proof_bytes=4;shader_consumed=true;submit_failures=0;ts_avail=true;ts_begin=11548569851;ts_end=11548602751;device=Intel(R) UHD Graphics 770;qualifies=true;profile=gpu_scene_static_pool;phase=gpu_finished;terminal=false;reason=0;missing=0;semantic=none;data=none;autonomy=none;assurance=none;proven=true`
- `VERDICT: last_phase='gpu_finished' evidence_qualifies=true device_execution_proven=true init_error=''`
- `SAMPLE_HELPER_OK=true`, `FINAL_FAILED=0`

## 3. Native 6/6 DX11 Hardware Parity (`dx_parity_runner.exe`) — PASS

Built with `STAGE2_MSVC_EXE native-build --target x86_64-pc-windows-msvc --backend llvm --threads 1 --entry-closure --source src/lib --entry build/win_dx2/dx_parity_runner.spl -o build/win_dx2/dx_parity_runner.exe` (exit `0`, strict `file -> obj`, `SIMPLE_FILE_WORKERS=1`, isolated `SIMPLE_CACHE=C:/dev/wt-win-dx2/build/simple_cache`).

Note on Example 4: `dx_parity_runner.exe` exercises Example 4 (glass material, shared offscreen `init_with_session`, device composite) directly through `DirectXBackend` because linking the full `Engine2D` facade on Windows MSVC currently hits 30 separate missing optional-GPU C stub symbols from sibling unused backends (`10 rt_oneapi`, `10 rt_intel`, `5 rt_engine2d`, `3 rt_webgpu`, `1 rt_cuda`, `1 rt_opengl`), tracked separately.

Run output (`SIMPLE_SPL_DIRECTX_PATH=C:\dev\wt-win-dx2\build\sffi\spl_directx.dll`, exit `0`):
- `dx_sffi_init=true avail=true adapters=2`
- `EX1_PROBE=true backend=directx status_ok=true mem_mb=128 reason=DirectX 11 hardware adapter initialized`
- `SESS valid=true name='Intel(R) UHD Graphics 770' driver='dxgi-vendor=0x8086 device=0x4680 rev=12' mem=134217728 fl=45312`
- `EX2_SESSION=true`
- `EX3_RECTS ok=true fallback=''`
- `EX3_LINE ok=true fallback=''`
- `EX3_BLUR ok=true fallback=''`
- `EX3_BLEND ok=true fallback=''`
- `EX3_XFORM ok=true fallback=''`
- `EX3_DMG ok=true reg_len=64 no_rb=true rb_ok=true`
- `EX3_RESIZE ok=true`
- `EX3_PARITY=true`
- `EX4 backend='directx' init=true`
- `EX4_GLASS applied=true handle=68719476738 identity=718072898816714332`
- `EX4_COMPOSITE flushed=true ok=true`
- `EX4_FACADE=true`
- `EX5_RESIDENT frames=4/4;rebuilds=0;scene_uploads=1;scene_upload_bytes=24;scene_reuses=3;dispatches=4;proof_readbacks=1;proof_bytes=4;shader_consumed=true;submit_failures=0;ts_avail=true;ts_begin=57769034896;ts_end=57769051112;device=Intel(R) UHD Graphics 770;qualifies=true;profile=gpu_scene_static_pool;phase=gpu_finished;terminal=false;reason=0;missing=0;semantic=none;data=none;autonomy=none;assurance=none;proven=true`
- `EX5_FIELDS session_init=true frames=4 rebuilds=0 uploads=1 reuses=3 proof_bytes=4 proof_ck=3895931049 art_gate=true quar_gate=true ts_avail=true t0=57769034896 t1=57769051112 qualifies=true proven=true neg=true px07=true`
- `EX5_GLYPH ok=true len=512`
- `EX5_RESIDENT_ALL=true`
- `EX6_TS_QUAL=true`
- `SUMMARY passed=6/6 failed=0`

## 4. `SEED_EXE` Interpreter Verification — PASS

Fixed 3 spec hygiene defects in `test/01_unit/lib/gpu/engine2d/directx_2d_full_parity_spec.spl` (added `DX_HLSL_TOTAL_SLOTS` import, replaced missing `SoftwareBackend.draw_rect_list_filled` with `sw.draw_rect_filled` loop, accepted `"cpu"` alongside `"directx-software-emulation"` on Windows interpreter fallback where `sffi_directx.spl:224` disables DLL loading).

Command: `SEED_EXE test test/01_unit/lib/gpu/engine2d/directx_2d_full_parity_spec.spl --mode=interpreter --no-session-daemon`
- `Results: 6 total, 6 passed, 0 failed` (`SEED_RC=0`)
