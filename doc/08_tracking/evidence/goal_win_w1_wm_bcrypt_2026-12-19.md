# Windows SPipe `/goal` Wave 1 Worker W1-2 Verification Evidence (`2026-12-19`)

- **Branch:** `work/goal-win-w1-wm-bcrypt-20261219`
- **Base SHA:** `b9d4e0ff05204922aa151ec802df0bfc1152034c`
- **Host OS / Arch:** `windows_x86_64`
- **Seed Interpreter:** `C:\dev\simple\src\compiler_rust\target\bootstrap\simple.exe` (`sha256=f9e2a738355ca9ee96f1258f79bc14e3dd7f00a6b8c2a263c7e11f3269fe6273`, `SIMPLE_LIB=src`)
- **Stage-4 Native Probe Binary:** `C:\dev\simple\bin\release\bootstrap-rc-1.0.0-rc.76\simple.exe` (`sha256=63bce82fe6d8de8f723fd9c66d47985fd67cb1fab2098ffb57f1ee1937c8d234`)

---

## 1. `wm_scene_web_lane_layout_scrambled_2026-07-03` (`verification_pending`)

### Executed Specs (`--mode=interpreter`)
| Criterion | Spec | Timeout | Result | Duration | Notes |
|---|---|---|---|---|---|
| `crit_backdrop_blur_chrome159` | `test/01_unit/browser_engine/backdrop_filter_blur_chrome159_spec.spl` | `600s` | **PASS (`3/3`, `rc=0`)** | `7m32s` | Previously timed out at 180s in Wave 8 |
| `crit_backdrop_color_chrome159` | `test/01_unit/browser_engine/backdrop_filter_color_functions_chrome159_spec.spl` | `600s` | **PASS (`3/3`, `rc=0`)** | `3m28s` | Previously timed out at 180s in Wave 8 |
| `crit_wm_scene_perf` | `test/01_unit/os/compositor/wm_scene_css_render_perf_spec.spl` | `300s` | **FAIL (`4/5`, `rc=1`)** | `2m01s` | `80x60` (`5403814403399381108`), `320x200` (`17264902467920769818`), `800x600`, narrow spans pass; `100x100` CSS FNV1a `9993527128587888802 != 4029685309664493365` |

### Root Cause of `100x100` CSS FNV1a Drift
- `standard_wm_scene(80, 60)` places `.label` (`y=60`) offscreen, so no TTF glyphs render inside the `80x60` framebuffer (`5403814403399381108` is host-font-independent and passes on both Linux and Windows).
- `standard_wm_scene(320, 200)` and `(800, 600)` exceed `WM_SCENE_CSS_RENDER_PIXEL_CAP` (`10000`) and use `wm_scene_direct_rect_pixels` (5x7 bitmap glyphs; host-font-independent).
- `standard_wm_scene(100, 100)` (`10000 <= 10000`) takes the CSS raster path and renders `.label` `"Simple Web WM"` (`font: 600 12px system-ui`, `x=68, y=60`). `src/lib/nogc_sync_mut/text_layout/font_provider.spl:84` resolves `sans-serif`/`system-ui` to `/usr/share/fonts/truetype/liberation/LiberationSans-Regular.ttf` on Linux (`4029685309664493365`, pinned in `d95247e7b00` from `c19ab87bf83`) vs `C:/Windows/Fonts/arial.ttf` on Windows (`9993527128587888802`).
- Direct pixel probe of `standard_wm_scene(100, 100)` confirmed `.glass` at `(60, 80)` renders `0xFF2C455D` (matching the prior Windows Edge comparison `0xFF2C445D` in `doc/08_tracking/bug/wm_scene_perf_goldens_and_overview_width_drift_2026-12-17.md`).

### Stage-4 Native (`crit_native_stage4_verify`)
- `not_run` on Windows: `rc.76` `native-build` fails with 7 module AOT ICEs (`secure temporary directory creation failed` in `lib.nogc_sync_mut.spec`, `lib.common.io.types`, etc.).

---

## 2. `std_bcrypt_hash_always_2a_prefix_2026-12-15` (`verification_pending`)

### Executed Specs
| Criterion | Spec | Invocation | Result | Duration | Notes |
|---|---|---|---|---|---|
| `crit_kat_72_byte_cap` | `test/01_unit/lib/crypto/std_bcrypt_kat_72_byte_cap_spec.spl` | `test --mode=interpreter --timeout 600` | **PASS (`1/1`, `rc=0`)** | `6m24s` | Previously timed out at 180s |
| `crit_kat_utf8` | `test/01_unit/lib/crypto/std_bcrypt_kat_utf8_spec.spl` | `test --mode=interpreter --timeout 600` | **PASS (`2/2`, `rc=0`)** | `4m08s` | Previously timed out at 180s |
| `crit_2b_hash_roundtrip` | `test/01_unit/lib/crypto/std_bcrypt_hash_2b_prefix_spec.spl` | `test --mode=interpreter --timeout 600` | **ABORT (`rc=1`, no verdict)** | `1m14s` | Known 5-derivation test-runner child abort (`credential_kdf_multi_derivation_spec_aborts_runner_2026-08-08.md`) |
| `crit_2b_hash_roundtrip` | `test/01_unit/lib/crypto/std_bcrypt_hash_2b_prefix_spec.spl` | direct `simple.exe <spec>` | **PASS (`3/3`, `rc=0`)** | `6m24s` | `SPEC FILE VERDICT: ... outcome=OK` |

### Native Probe (`crit_native_jit_verify`)
- `C:\dev\simple\bin\release\bootstrap-rc-1.0.0-rc.76\simple.exe native-build test/01_unit/lib/crypto/std_bcrypt_verify_prefix_spec.spl -o build/goal-win/std_bcrypt_verify_prefix.exe`:
  - Failed AOT compile (`exit=1`, `build/ice/22388_6975083989180992355/ice_receipt.tsv`) with 7 module ICEs (`secure temporary directory creation failed` in `lib.common.io.types`, `lib.nogc_sync_mut.src.testing.mock.prevention`, `lib.common.testing.mock.builder`, `lib.common.bcrypt.salt`, `lib.common.bcrypt.types`, `lib.nogc_sync_mut.spec`, `lib.common.encoding.unicode_scalar`).
- `crit_native_jit_verify` stays `not_run` (`blk_native_jit_2b_verify`).

---

## 3. `web_css_package_authority_adapter_2026-07-27` (`verification_pending`)

- Inspected `scripts/check/check-aetheric-host-web-gui-evidence.shs`, `scripts/check/produce-aetheric-host-web-gui-evidence.shs`, and `tools/electron-live-bitmap/aetheric_electron_identity.js`:
  - `produce-aetheric-host-web-gui-evidence.shs:77` requires macOS Darwin (`[ "$(uname -s)" = Darwin ]`), `xcrun`, `nm -gU`, `.dylib` WM providers, `libsqlite3.tbd` (`check-aetheric-host-web-gui-evidence.shs:209`), and `tools/electron-shell/node_modules/electron/dist/Electron.app/Contents/MacOS/Electron` (`aetheric_electron_identity.js:76-94`).
  - On Windows, `tools/electron-shell/node_modules` is absent, and `sh scripts/check/check-pinned-electron-resolver.shs --self-test` exits `1` (`pinned-electron-resolver-self-test: worktree-resolution:missing-pinned-electron`).
- `crit_aetheric_web_gui_capture` remains `not_run` on Windows (`blk_admitted_simple_electron_capture`).
