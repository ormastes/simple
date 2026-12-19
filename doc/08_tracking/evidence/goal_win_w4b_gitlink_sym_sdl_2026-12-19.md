# Goal Win W4-B Verification Evidence: TODO #1350, #1220, #1324 (2026-12-19)

- **Lane:** `W4-B`
- **Worktree:** `C:/dev/wt-goal-w4-gitlink-sym-sdl`
- **Branch:** `work/goal-win-w4-gitlink-sym-sdl-20261219`
- **Base Commit:** `37193233b52` (`origin/release/1.0.0`)
- **Host OS:** Windows (`x86_64`, live desktop display `LG HDR 4K`)
- **Binaries / Libraries Observed:**
  - Seed (`src/compiler_rust/target/bootstrap/simple.exe`): `sha256=f9e2a738355ca9ee96f1258f79bc14e3dd7f00a6b8c2a263c7e11f3269fe6273`
  - RC76 (`bin/release/bootstrap-rc-1.0.0-rc.76/simple.exe`): `sha256=63bce82fe6d8de8f723fd9c66d47985fd67cb1fab2098ffb57f1ee1937c8d234`
  - `SDL2.dll` (`C:/dev/tool/msys2/mingw64/bin/SDL2.dll`): `sha256=d221781b2d78903a46626304de02a203f02b99a43f69f1700c39526c831d8c86`

---

## Summary Status

| TODO | Linked Bug Shard | Current Status | Summary |
|---|---|---|---|
| `#1350` | `msvc_private_pin_gitlink_native_reparse_2026_11_30` (`closed` at PR #18521) | `verification_pending` | Fixed hardcoded `C:/Program Files/Git/...` (`GIT` & `BASH`) in `scripts/check/fixtures/private-windows-gitlink-owner.py` and fixed MSYS2/Git-Bash `/tmp` path mismatch in `scripts/bootstrap/bootstrap-pin-archive.shs` `--selftest`. `msvc_private_pin_gitlink_prevention_spec.spl` (2/2), `private_windows_gitlink_repro_spec.spl` (1/1), `private_windows_gitlink_prevention_spec.spl` (2/2), `materialize-symlinks-windows.shs --selftest`, `bootstrap-pin-archive.shs --selftest` (11/11), and `windows_checkout_placeholder_contract_test.shs` all PASS. `private-windows-gitlink-owner.py -v` executes `git` and `bash` cleanly on this host and fails at `fatal: unable to read tree (db75f8499d948d7fcd2e079ee000eb22831c93bc)` because shared `D:/dev/simple/.git/modules/.spipe/spipe` (read-only external) stops at `0a00354`; online GH Actions `producer_only` artifact inspection on `.spipe/spipe` also remains pending. |
| `#1220` | `posix_gated_runtime_symbols_invisible_on_windows_2026-08-31` (`closed`) | `open` (`blk_todo1220_owner_decision_11_win32`) | Hardened `scripts/check/check-windows-gnu-stage2-symbols.shs` against Windows CRLF output from `llvm-readobj`/`llvm-nm`/`authority.env`/`link_log` + added CRLF selftest fixture; `--selftest` PASS; `check-unbacked-extern-ratchet.shs --selftest` (6/6) & `--target x86_64-pc-windows-gnu` (0 actionable exclusions) PASS. Live PE audit of `bootstrap-rc-1.0.0-rc.76/simple.exe` confirms `11/11` `rt_win32_*` symbols present (`91290` total `T` symbols); `target/bootstrap/simple.exe` is stripped (`0` symbols). No `x86_64-pc-windows-gnullvm` `libsimple_native_all.a` + `authority.env` + Stage 2 `simple_stage2.exe` pair exists on host; owner decision `blk_todo1220_owner_decision_11_win32` remains open. |
| `#1324` | `editor_sdl_dock_visual_placement_2026-09-23` (`verification_pending`) | `blocked` / `verification_pending` | `editor_sdl_dock_placement_spec.spl` (1/1), `gui_sdl_dock_raster_spec.spl` (1/1), `dock_pixel_layout_spec.spl` (3/3), and `editor_dock_zone_spec.spl` (16/16) PASS on seed. Live SDL2 probe against `src/runtime/runtime_sdl2.c` + `SDL2.dll` PASS (`rt_sdl_init=1`, `num_displays=1`, `display0=LG HDR 4K`, window `1200x800` -> `860x640`). Live Simple editor SDL window verification stays blocked (`blk_1324_sdl_live_window_exec`): seed interpreter lacks `rt_sdl_*` dispatch (`unknown extern function: rt_sdl_init`) and `libspl_sdl2` leaves `rt_sdl2_present_rgba` native-only, while `rc.76 native-build` on `src/app/editor/main.spl` exited `-1` after SCV cold-apply and no Windows native runtime archive is on host. Shard updated & resealed (`xxh3_7a0fd7097fc042dc`). |

---

## 1. TODO #1350 (`private-windows-gitlink-owner.py`, symlink materializer & gitlink specs)

### Code Fixes
1. `scripts/check/fixtures/private-windows-gitlink-owner.py` (`sha256=869d90874cc4ea816d1b1cb6667c3f66cda1dc7b1fd6cd373ff29d435ead7b9d`):
   - Replaced hardcoded `GIT = "C:/Program Files/Git/cmd/git.exe"` and `BASH = "C:/Program Files/Git/bin/bash.exe"` with `_resolve_git()` (`GIT_EXE` -> `shutil.which("git")` -> `C:/dev/tool/Git/cmd/git.exe` / `C:/Program Files/Git/cmd/git.exe`) and `_resolve_bash(git_exe)` (`BASH_EXE` / `BOOTSTRAP_BASH` -> Git install root relative `bin/bash.exe` / `usr/bin/bash.exe` -> Windows fallback paths -> `shutil.which("bash")` skipping `System32\bash.exe`).
2. `scripts/bootstrap/bootstrap-pin-archive.shs` (`sha256=3e68f39fde21ec6a174cfc7ba693a29643348dbde94ab347f7944fc0b0db9581`):
   - In `selftest()`, normalized `$st` for the `filter.lfs.smudge` command via `cygpath -m "$st"` when `cygpath` is available, resolving the `/tmp` mount mismatch when `process_ops.spl` invokes `C:/dev/tool/msys2/usr/bin/sh.exe` and `git.exe` invokes Git for Windows's MSYS `sh.exe`.

### Verification Outputs
- `sh scripts/setup/materialize-symlinks-windows.shs --selftest` (under `C:/dev/tool/Git/bin/bash.exe`):
  - `PASS — selftest only: undo fixtures (junction/hardlink/broken-junction/mismatch/re-run), 0 failed` (`exit 0`)
- `sh scripts/bootstrap/bootstrap-pin-archive.shs --selftest`:
  - `PASS — 11 selftest assertion(s) checked, pinned snapshot is a git checkout isolated from live edits` (`exit 0`)
- `sh test/01_unit/scripts/windows_checkout_placeholder_contract_test.shs`:
  - `PASS: real Git checkout true fails actual C# placeholder predicate; false passes; tampered bytes fail` (`exit 0`)
- `SIMPLE_LIB=C:/dev/wt-goal-w4-gitlink-sym-sdl/src simple.exe test test/01_unit/scripts/msvc_private_pin_gitlink_prevention_spec.spl --mode=interpreter` (seed):
  - `SPEC FILE VERDICT: test/01_unit/scripts/msvc_private_pin_gitlink_prevention_spec.spl outcome=OK declared>=2 executed=2 passed=2 failed=0 skipped=0 blocked=0 dropped=0` (`exit 0`, `23s`)
- `SIMPLE_LIB=C:/dev/wt-goal-w4-gitlink-sym-sdl/src simple.exe test test/01_unit/scripts/private_windows_gitlink_repro_spec.spl --mode=interpreter` (seed):
  - `SPEC FILE VERDICT: test/01_unit/scripts/private_windows_gitlink_repro_spec.spl outcome=OK declared>=1 executed=1 passed=1 failed=0 skipped=0 blocked=0 dropped=0` (`exit 0`, `28.6s`)
- `SIMPLE_LIB=C:/dev/wt-goal-w4-gitlink-sym-sdl/src simple.exe test test/01_unit/scripts/private_windows_gitlink_prevention_spec.spl --mode=interpreter` (seed):
  - `SPEC FILE VERDICT: test/01_unit/scripts/private_windows_gitlink_prevention_spec.spl outcome=OK declared>=2 executed=2 passed=2 failed=0 skipped=0 blocked=0 dropped=0` (`exit 0`, `26.6s`)
- `python scripts/check/fixtures/private-windows-gitlink-owner.py -v`:
  - `exit 1` (`3.787s`): resolved `C:/dev/tool/Git/cmd/git.exe` and `C:/dev/tool/Git/bin/bash.exe`, cloned shared `D:/dev/simple/.git/modules/.spipe/spipe`, and failed cleanly at `fatal: unable to read tree (db75f8499d948d7fcd2e079ee000eb22831c93bc)` because the shared submodule bare mirror stops at `0a00354` (cannot be mutated from this worktree lane).
  - Consequently, `msvc_private_pin_gitlink_reproducer_spec.spl` (which shells out directly to `private-windows-gitlink-owner.py -v`) shares this external `D:/dev/simple/.git/modules/.spipe/spipe` object prerequisite.

---

## 2. TODO #1220 (`check-windows-gnu-stage2-symbols.shs` & 11 Win32 Symbol Audit)

### Code Fixes
- `scripts/check/check-windows-gnu-stage2-symbols.shs` (`sha256=480f084cd29ae1ff70795fa873aa9120ef35a384bed40e0d4770eb0c13077d7c`):
  - Stripped `\r` in `field()`, `find_missing_symbols()`, `link_log` grep, and `llvm-readobj` header capture (preserving tool exit codes) so native Windows LLVM tools emitting CRLF do not break exact `grep -qx` / `awk` matches.
  - Added CRLF Windows tool output regression fixture in `selftest()`.

### Verification & Live Audit Outputs
- `sh scripts/check/check-windows-gnu-stage2-symbols.shs --selftest`:
  - `PASS — Windows GNU Stage 2 symbol census fixtures` (`exit 0`, `22s`)
- `sh scripts/check/check-unbacked-extern-ratchet.shs --selftest`:
  - `PASS — 6 selftest fixture(s) checked, 0 failures` (`exit 0`)
- `sh scripts/check/check-unbacked-extern-ratchet.shs --target x86_64-pc-windows-gnu`:
  - `PASS — verified target census, 0 actionable C source exclusions` (`exit 0`, `19s`)
- Host PE symbol audit via `C:/dev/tool/llvm-mingw-20260908-ucrt-x86_64/bin/llvm-readobj.exe --file-headers` and `llvm-nm.exe --defined-only --extern-only --format=posix`:
  - **`C:/dev/simple/bin/release/bootstrap-rc-1.0.0-rc.76/simple.exe`** (`sha256=63bce82fe6d8de8f723fd9c66d47985fd67cb1fab2098ffb57f1ee1937c8d234`):
    - `Format: COFF-x86-64` (`IMAGE_FILE_EXECUTABLE_IMAGE`), `91290` defined external `T` symbols, **`11/11` required `rt_win32_*` symbols present**:
      - `rt_win32_dib_create T 1401b005e 0`
      - `rt_win32_dib_fill_rect T 1401b0203 0`
      - `rt_win32_dib_free T 1401b0370 0`
      - `rt_win32_dib_present T 1401b05dd 0`
      - `rt_win32_dib_present_rect T 1401b0719 0`
      - `rt_win32_dib_read_pixel T 1401b08e5 0`
      - `rt_win32_dib_resize T 1401b0a1e 0`
      - `rt_win32_message_pump T 1401b0b7a 0`
      - `rt_win32_window_close T 1401b0d31 0`
      - `rt_win32_window_new T 1401b0e71 0`
      - `rt_win32_window_resize T 1401b125d 0`
  - **`C:/dev/simple/src/compiler_rust/target/bootstrap/simple.exe`** (`sha256=f9e2a738355ca9ee96f1258f79bc14e3dd7f00a6b8c2a263c7e11f3269fe6273`):
    - `Format: COFF-x86-64`, `SymbolCount: 0` (`no symbols`, stripped).
  - **Gap / Blocker:** No `x86_64-pc-windows-gnullvm` `libsimple_native_all.a` + `authority.env` + GNU Stage 2 `simple_stage2.exe` + `link_log` pair exists on this host (built in `.github/workflows/build-binaries.yml`), and owner decision `blk_todo1220_owner_decision_11_win32` on whether ordinary Windows GNU Stage 2 CLI must retain all 11 Win32 functions remains open.

---

## 3. TODO #1324 (`editor_sdl_dock_placement_spec.spl` & Live SDL Display Probe)

### Spec & Live Display Probe Results
- `editor_sdl_dock_placement_spec.spl` (seed `--mode=interpreter`): `1/1 PASS` (`exit 0`, `19.4s`)
- `gui_sdl_dock_raster_spec.spl` (seed `--mode=interpreter`): `1/1 PASS` (`exit 0`, `14.1s`)
- `dock_pixel_layout_spec.spl` (seed `--mode=interpreter`): `3/3 PASS` (`exit 0`, `5.0s`)
- `editor_dock_zone_spec.spl` (seed `--mode=interpreter`): `16/16 PASS` (`exit 0`, `4.6s`)
- Live SDL2 C probe (`clang.exe` + `src/runtime/runtime_sdl2.c` + `C:/dev/tool/msys2/mingw64/bin/SDL2.dll`):
  - `rt_sdl_init=1` (`err=`), `num_displays=1`, `display0=LG HDR 4K`
  - `rt_sdl_create_window("Dock Probe", 1200, 800)` -> `win=65 w=1200 h=800`
  - `rt_sdl2_set_window_size(win, 860, 640)` -> `resized w=860 h=640`, clean `rt_sdl_destroy_window`/`rt_sdl_quit` (`exit 0`).
- Live Simple editor execution probes:
  - Seed interpreter (`simple.exe run` calling `gui_sdl_init` + `gui_sdl_present_frame`): `exit 1` (`158.7s`) — `error: semantic: src/lib/editor/70.backend/gui_sdl_bridge.spl:122:12: unknown extern function: rt_sdl_init` (`interpreter_extern/mod.rs` only dispatches `rt_sdl2_*`, and `libspl_sdl2` leaves `rt_sdl2_present_rgba` native-only).
  - RC76 native build (`rc76 native-build --source src --entry src/app/editor/main.spl -o build/tmp/editor_sdl.exe`): `exit -1` (`4294967295`) after `[scv] cold-apply done entries=53588` (no Windows native runtime archive `libsimple_native_all.a`/`simple_native_all.lib` on host).
- Updated `doc/08_tracking/bug/db/editor_sdl_dock_visual_placement_2026-09-23.sdn` (`status=verification_pending`, `updated_at=2026-12-19`, added log line 2 and blocker `blk_1324_sdl_live_window_exec`) and resealed (`xxh3_7a0fd7097fc042dc`, row-shape `8 row(s) checked, 0 malformed`).

---

## 4. Guard, Schema, and Seal Checks

- `sh scripts/audit/direct-env-runtime-guard.shs --working` -> `STATUS: PASS direct-env-runtime-guard` (`exit 0`)
- `sh scripts/audit/direct-env-runtime-guard.shs --staged` -> `STATUS: PASS direct-env-runtime-guard` (`exit 0`)
- `sh scripts/check/check-sdn-row-shape.shs` -> `PASS — 11994 row(s) checked, 0 malformed` (`exit 0`)
- `sh scripts/check/check-sdn-row-shape.shs doc/08_tracking/bug/db/editor_sdl_dock_visual_placement_2026-09-23.sdn` -> `PASS — 8 row(s) checked, 0 malformed` (`exit 0`)
- `sh scripts/check/check-sdn-crc32-sealed.shs --no-selftest --range origin/release/1.0.0..HEAD` -> `PASS — 3083 sealed .sdn file(s) checked at HEAD (range origin/release/1.0.0..HEAD, 1 in range), 0 stale` (`exit 0`)
- `sh scripts/check/check-sdn-crc32-sealed.shs --no-selftest --rev HEAD` -> `FAIL — 3083 sealed .sdn file(s) checked at HEAD, 2 stale: doc/08_tracking/bug/bug_db.sdn doc/08_tracking/todo/todo_db.sdn` (`exit 1`, pre-existing base `37193233b52` drift outside lane scope; `todo_db.sdn` untouched per lane rule).
