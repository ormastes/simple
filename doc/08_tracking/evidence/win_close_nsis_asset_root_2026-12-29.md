# Windows NSIS Asset-Root Verification & Closure Evidence (2026-12-29)

- Lane: **Lane C1 (Win NSIS Asset-Root Closer)**
- Worktree: `C:\dev\wt-win-close-nsis`
- Branch: `work/rel100-win-close-nsis-asset-root-20261229`
- Base commit (`origin/release/1.0.0`): `a4187b4eb0ed3a0a6a7b3399641537dbfb262dfa`
- Target bug: `windows_package_compiler_has_no_asset_root_2026-12-23` (P2)
- Verdict: **PASS — closed (`bug_disposition=fixed`, `bug_closure=closed`)**

## Host & Toolchain

- OS: Windows x86_64 (`IS_ADMIN=False` in calling PowerShell session; NSIS installer elevated via `RequestExecutionLevel admin` / `ShellExecute`)
- `winget install --id NSIS.NSIS --silent --accept-package-agreements --accept-source-agreements`: failed with `0x800704c7` (UAC canceled elevation in non-elevated shell).
- Installed NSIS via MSYS2 `pacman` (`C:\msys64\usr\bin\pacman.exe -S --noconfirm --needed mingw-w64-ucrt-x86_64-nsis`, `rc=0`):
  - Package: `mingw-w64-ucrt-x86_64-nsis 3.13-2`
  - Binary: `C:\msys64\ucrt64\bin\makensis.exe` (`v3.13`)
- Stage-2 MSVC `simple.exe` (`cc2c5d385200`, read-only source copy):
  - Path: `C:\dev\wt-win-tip-msvc-bootstrap\build\bootstrap\pinned-src\pinned-cc2c5d385200\.simple\storage\build\bootstrap\stage2\x86_64-pc-windows-msvc\simple.exe`
  - SHA-256: `77603158443092fdc10bb5128c002af8349bc5cde9a0d82db4e0d6302b205991`
  - Size: `76,340,224` bytes
- Rust bootstrap seed `simple.exe` (read-only):
  - Path: `C:\dev\simple\src\compiler_rust\target\bootstrap\simple.exe`
  - SHA-256: `f9e2a738355ca9ee96f1258f79bc14e3dd7f00a6b8c2a263c7e11f3269fe6273`

## 1. Staging & `makensis.exe` Compile

Staged outside git at `C:\Users\ormas\AppData\Local\Temp\simple-nsis-c1-20261229\stage`:
- `bin\simple.exe` (stage-2 MSVC `simple.exe`, SHA-256 `77603158443092fdc10bb5128c002af8349bc5cde9a0d82db4e0d6302b205991`)
- `lib\*` (full `src/lib`, `9,965` files, `80.36 MiB`)
- `scripts\check\private_import_baseline.txt`
- `doc\README.md`, `doc\LICENSE`

Substituted `config/packaging/windows/simple.nsi` placeholders (`VERSION=1.0.0-rc.1`, `PACKAGE_NAME=simple-lang`, `DISPLAY_NAME=Simple Language`, `DESCRIPTION=Simple Language Compiler and Runtime`, `PUBLISHER=Simple Language Team`, `HOMEPAGE=https://simple-lang.org`, `SOURCE_DIR=.../stage`, `OUTPUT_DIR=.../out`) and compiled with:

```text
C:\msys64\ucrt64\bin\makensis.exe -V3 -NOCD <temp>\out\simple-installer.nsi
```

Result:
- `MakeNSIS v3.13`, target `amd64-unicode`
- `0` warnings, `0` errors, `MAKENSIS_RC=0`, `ELAPSED_S=98.58`
- Output: `simple-lang-1.0.0-rc.1-setup.exe`
- Size: `45,328,097` bytes (`27.9%` of `162,172,625` bytes uncompressed, zlib)
- SHA-256: `3c5d261b1060e7c0b526fe3deddb3d01abea4642c73ed0a8772092ee97656ed8`
- Install: `5 pages (320 bytes), 3 sections (2 required), 11825 instructions, 6686 strings, 1 language table`
- Uninstall: `1 page (128 bytes), 1 section, 205 instructions, 133 strings, 1 language table`

## 2. Silent Install Verification

Pre-state:
- `PRE_SIMPLE_ASSET_ROOT=<>`
- `PRE_PATH_HAS_INST=False`

Command:
```powershell
Start-Process -FilePath "<temp>\out\simple-lang-1.0.0-rc.1-setup.exe" -ArgumentList @('/S', "/D=<temp>\install") -Wait -PassThru
```

Result: `INSTALL_EXIT_CODE=0`, `INST_EXISTS=True`.
- Files verified:
  - `bin\simple.exe`: `EXISTS=True` (SHA-256 `77603158443092fdc10bb5128c002af8349bc5cde9a0d82db4e0d6302b205991`)
  - `src\lib\common\string_core.spl`: `EXISTS=True` (`INSTALLED_SRC_LIB_FILES=9965`)
  - `scripts\check\private_import_baseline.txt`: `EXISTS=True`
  - `doc\README.md`: `EXISTS=True`
  - `doc\LICENSE`: `EXISTS=True`
  - `uninst.exe`: `EXISTS=True`
- Shortcuts verified:
  - `%APPDATA%\Microsoft\Windows\Start Menu\Programs\Simple Language\Simple REPL.lnk`: `EXISTS=True`
  - `%APPDATA%\Microsoft\Windows\Start Menu\Programs\Simple Language\Uninstall.lnk`: `EXISTS=True`
  - `%USERPROFILE%\OneDrive\Desktop\Simple REPL.lnk`: `EXISTS=True`
- HKLM registry verified:
  - `HKLM\Software\Microsoft\Windows\CurrentVersion\App Paths\simple.exe`: `EXISTS=True`, default=`<temp>\install\bin\simple.exe`
  - `HKLM\Software\Microsoft\Windows\CurrentVersion\Uninstall\Simple Language`: `EXISTS=True`, `DisplayName=Simple Language 1.0.0-rc.1`, `UninstallString=<temp>\install\uninst.exe`, `DisplayVersion=1.0.0-rc.1`
  - `HKLM\SYSTEM\CurrentControlSet\Control\Session Manager\Environment\SIMPLE_ASSET_ROOT`: `<temp>\install`
  - `HKLM\SYSTEM\CurrentControlSet\Control\Session Manager\Environment\Path` contains `<temp>\install\bin`: `True`

## 3. Outside-Directory Stdlib Resolution Verification

Created isolated outside directory `<temp>\outside-proj\src\main.spl`:
```simple
use std.common.string_core.{str_concat}
fn main():
    print str_concat("std ", "ok")
```
Cleared `SIMPLE_ASSET_ROOT` and `SIMPLE_LIB` in the process environment (`ENV_SIMPLE_ASSET_ROOT=<>`, `ENV_SIMPLE_LIB=<>`).

- **Out-of-scope DLL observation:** Using the host's default `PATH` (which contains `C:\dev\install\clang+llvm-18.1.8-x86_64-pc-windows-msvc\bin`), `$INSTDIR\bin\simple.exe` exited `-1073741511` (`0xC0000139`, `STATUS_ENTRYPOINT_NOT_FOUND`) because `simple.exe` imports `LLVM-C.dll` built against LLVM `23.1.1` (confirmed via `llvm-objdump -p`) and `simple.nsi` currently only installs `bin\simple.exe` without bundling `LLVM-C.dll`. This is a separate runtime DLL bundling follow-up unrelated to `SIMPLE_ASSET_ROOT`.
- **With `C:\dev\tool\clang+llvm-23.1.1-x86_64-pc-windows-msvc\bin` prepended to `PATH` (still with `SIMPLE_ASSET_ROOT` and `SIMPLE_LIB` unset):**
  - `$INSTDIR\bin\simple.exe --version`: `Simple v1.0.2` (`VER_RC=0`)
  - `$INSTDIR\bin\simple.exe run src/main.spl` (cwd `<temp>\outside-proj`): resolved `C:/Users/ormas/AppData/Local/Temp/simple-nsis-c1-20261229/install/src/lib/common/string_core.spl`, printed `std ok`, `RUN_RC=0`.

## 4. Silent Uninstall Verification

Command:
```powershell
Start-Process -FilePath "<temp>\install\uninst.exe" -ArgumentList @('/S') -Wait -PassThru
```

Result: `UNINST_LAUNCH_EXIT=0` (waited for NSIS temp-copy child uninstaller to complete).
- `INST_EXISTS=False` (all installed files, `bin`, `src\lib`, `src`, `scripts\check`, `scripts`, `doc`, `uninst.exe`, and `$INSTDIR` removed)
- Shortcuts removed:
  - `%APPDATA%\Microsoft\Windows\Start Menu\Programs\Simple Language\Simple REPL.lnk`: `EXISTS=False`
  - `%APPDATA%\Microsoft\Windows\Start Menu\Programs\Simple Language\Uninstall.lnk`: `EXISTS=False`
  - `%APPDATA%\Microsoft\Windows\Start Menu\Programs\Simple Language`: `EXISTS=False`
  - `%USERPROFILE%\OneDrive\Desktop\Simple REPL.lnk`: `EXISTS=False`
- HKLM registry cleaned:
  - `APP_PATHS_EXISTS=False`
  - `UNINST_KEY_EXISTS=False`
  - `POST_SIMPLE_ASSET_ROOT=<>`
  - `POST_PATH_HAS_INST=False`

## 5. Unit Specs (Rust Seed Interpreter)

Executed via `C:\dev\simple\src\compiler_rust\target\bootstrap\simple.exe test <spec> --mode=interpreter`:
- `test/01_unit/app/io/cli_bundled_source_path_spec.spl`: `8 total, 8 passed, 0 failed` (`SPEC1_RC=0`)
- `test/01_unit/packaging/windows_nsis_installer_contract_spec.spl`: `5 total, 5 passed, 0 failed` (`SPEC2_RC=0`)

## 6. Temp Cleanup

- `C:\Users\ormas\AppData\Local\Temp\simple-nsis-c1-20261229` removed (`TMP_ROOT_EXISTS=False`).
