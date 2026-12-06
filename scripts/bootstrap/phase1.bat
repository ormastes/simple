@echo off
rem Canonical thin Windows Phase 1 bootstrap launcher.
rem Delegates Phase 1 (Rust seed + runtime archives) to scripts/bootstrap/bootstrap.shs
rem (with clean fallback to scripts/bootstrap/bootstrap-windows.cmd) without duplicating phase logic.
rem Design: doc/05_design/infra/bootstrap_redesign_carbon_architecture_v1.md
setlocal EnableExtensions

set "SCRIPT_DIR=%~dp0"
set "DRY_RUN=0"
set "PROFILE=release"
set "OUT_DIR="

:parse_args
if "%~1"=="" goto :args_done
set "ARG=%~1"
if /i "%ARG%"=="--help" goto :show_help
if /i "%ARG%"=="-h" goto :show_help
if /i "%ARG%"=="/?" goto :show_help
if /i "%ARG%"=="--dry-run" (
  set "DRY_RUN=1"
  shift
  goto :parse_args
)
if /i "%ARG%"=="--profile=debug" (
  set "PROFILE=debug"
  shift
  goto :parse_args
)
if /i "%ARG%"=="--profile=release" (
  set "PROFILE=release"
  shift
  goto :parse_args
)
if /i "%ARG%"=="--profile" (
  if "%~2"=="" (
    echo error: phase1.bat: --profile requires a value ^(debug or release^) 1>&2
    exit /b 2
  )
  if /i "%~2"=="debug" (
    set "PROFILE=debug"
  ) else if /i "%~2"=="release" (
    set "PROFILE=release"
  ) else (
    echo error: phase1.bat: --profile must be debug or release ^(got '%~2'^) 1>&2
    exit /b 2
  )
  shift
  shift
  goto :parse_args
)
if /i "%ARG:~0,9%"=="--output=" (
  set "OUT_DIR=%ARG:~9%"
  if not defined OUT_DIR (
    echo error: phase1.bat: --output requires a non-empty directory path 1>&2
    exit /b 2
  )
  shift
  goto :parse_args
)
if /i "%ARG%"=="--output" (
  if "%~2"=="" (
    echo error: phase1.bat: --output requires a directory path 1>&2
    exit /b 2
  )
  set "OUT_DIR=%~2"
  shift
  shift
  goto :parse_args
)
echo error: phase1.bat: unknown option '%ARG%' 1>&2
exit /b 2

:show_help
echo Usage: scripts\bootstrap\phase1.bat [options]
echo.
echo Canonical thin Windows Phase 1 launcher ^(delegates to scripts/bootstrap/bootstrap.shs^).
echo.
echo Options:
echo   --help, -h, /?             Show this help message and exit 0
echo   --dry-run                  Print the Phase 1 launcher plan without building
echo   --profile=^<debug^|release^>  Phase 1 seed build profile ^(default: release^)
echo   --output=^<dir^>             Output root forwarded to bootstrap.shs
exit /b 0

:args_done
set "OUT_DISPLAY=%OUT_DIR%"
if not defined OUT_DISPLAY set "OUT_DISPLAY=build/bootstrap"

if "%DRY_RUN%"=="1" (
  if defined OUT_DIR (
    echo PHASE1_PLAN^|launcher=phase1.bat^|stage=phase1^|profile=%PROFILE%^|output=%OUT_DISPLAY%^|delegate=scripts/bootstrap/bootstrap.shs^|args=--from=1 --to=1 --output=%OUT_DIR%
  ) else (
    echo PHASE1_PLAN^|launcher=phase1.bat^|stage=phase1^|profile=%PROFILE%^|output=%OUT_DISPLAY%^|delegate=scripts/bootstrap/bootstrap.shs^|args=--from=1 --to=1
  )
  exit /b 0
)

set "SIMPLE_PHASE1_PROFILE=%PROFILE%"

set "BOOTSTRAP_SH="
for /f "delims=" %%G in ('where git.exe 2^>nul') do call :sh_from_git "%%~dpG"
if not defined BOOTSTRAP_SH if exist "C:\Program Files\Git\bin\sh.exe" set "BOOTSTRAP_SH=C:\Program Files\Git\bin\sh.exe"
if not defined BOOTSTRAP_SH if exist "C:\msys64\usr\bin\sh.exe" set "BOOTSTRAP_SH=C:\msys64\usr\bin\sh.exe"
if not defined BOOTSTRAP_SH for /f "delims=" %%B in ('where sh.exe 2^>nul') do call :sh_from_path "%%~fB"
if not defined BOOTSTRAP_SH if exist "C:\Program Files\Git\bin\bash.exe" set "BOOTSTRAP_SH=C:\Program Files\Git\bin\bash.exe"
if not defined BOOTSTRAP_SH if exist "C:\msys64\usr\bin\bash.exe" set "BOOTSTRAP_SH=C:\msys64\usr\bin\bash.exe"
if not defined BOOTSTRAP_SH for /f "delims=" %%B in ('where bash.exe 2^>nul') do call :sh_from_path "%%~fB"

if defined BOOTSTRAP_SH if exist "%SCRIPT_DIR%bootstrap.shs" (
  set "ADD_EXCL=/msvc;/mingw;--win-config=;CL=;--bootstrap-target="
  if defined MSYS2_ARG_CONV_EXCL (
    set "MSYS2_ARG_CONV_EXCL=%MSYS2_ARG_CONV_EXCL%;%ADD_EXCL%"
  ) else (
    set "MSYS2_ARG_CONV_EXCL=%ADD_EXCL%"
  )
  if defined OUT_DIR (
    "%BOOTSTRAP_SH%" "%SCRIPT_DIR%bootstrap.shs" --from=1 --to=1 "--output=%OUT_DIR%"
  ) else (
    "%BOOTSTRAP_SH%" "%SCRIPT_DIR%bootstrap.shs" --from=1 --to=1
  )
  exit /b %ERRORLEVEL%
)

if exist "%SCRIPT_DIR%bootstrap-windows.cmd" (
  if defined OUT_DIR (
    call "%SCRIPT_DIR%bootstrap-windows.cmd" --stop-after-seed "--output=%OUT_DIR%"
  ) else (
    call "%SCRIPT_DIR%bootstrap-windows.cmd" --stop-after-seed
  )
  exit /b %ERRORLEVEL%
)

echo error: phase1.bat requires Git Bash/MSYS2 sh.exe and scripts\bootstrap\bootstrap.shs 1>&2
exit /b 3

:sh_from_git
if defined BOOTSTRAP_SH exit /b 0
if exist "%~1..\bin\sh.exe" (
  set "BOOTSTRAP_SH=%~1..\bin\sh.exe"
  exit /b 0
)
if exist "%~1..\bin\bash.exe" set "BOOTSTRAP_SH=%~1..\bin\bash.exe"
exit /b 0

:sh_from_path
if defined BOOTSTRAP_SH exit /b 0
if /i "%~1"=="%SystemRoot%\System32\bash.exe" exit /b 0
if /i "%~1"=="%LocalAppData%\Microsoft\WindowsApps\bash.exe" exit /b 0
set "BOOTSTRAP_SH=%~1"
exit /b 0
