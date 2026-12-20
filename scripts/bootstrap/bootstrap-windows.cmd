@echo off
rem ==============================================================================
rem PROTECTED BOOTSTRAP SCRIPT — DO NOT MODIFY UNLESS EXPLICITLY REQUESTED BY USER
rem Guarded by: scripts/check/fast-verify-bootstrap-scripts.shs
rem ==============================================================================
setlocal
rem Forwards flags (including --path-check, --mingw, --msvc) to ./bootstrap-windows.sh.
if "%~1"=="" if not defined CI if not "%SIMPLE_NONINTERACTIVE%"=="1" (
  echo DEPRECATED: Do not use scripts\bootstrap\bootstrap-windows.cmd directly for interactive Phase 3/4 builds. 1>&2
  echo Use 'scripts\bootstrap\build-phase3-phase4.bat' ^(default --win-config=mingw; optional --win-config=msvc^): 1>&2
  echo   Default file -^> obj build:    scripts\bootstrap\build-phase3-phase4.bat --win-config=mingw --phase=p3 --compile-mode=file 1>&2
  echo   Phased HIR/MIR debug only ^(set SIMPLE_ALLOW_PHASED_DEBUG_BUILD=1^): scripts\bootstrap\build-phase3-phase4.bat --win-config=mingw --phase=p3 --compile-mode=shard 1>&2
  echo   Phase 4 ^(release + xray^):     scripts\bootstrap\build-phase3-phase4.bat --win-config=mingw --phase=p4 1>&2
  pause
  exit /b 0
)
set "BOOTSTRAP_BASH="

rem Prefer the Bash shipped beside Git.  Windows' System32 bash.exe is the
rem WSL launcher and cannot consume the native path passed below.
rem Cache policy flags are forwarded unchanged: --clean-rebuild and
rem --invalidate-cache=PHASE. Compatible caches persist by default.
for /f "delims=" %%G in ('where git.exe 2^>nul') do call :bash_from_git "%%~dpG"
if not defined BOOTSTRAP_BASH if exist "C:\Program Files\Git\bin\bash.exe" set "BOOTSTRAP_BASH=C:\Program Files\Git\bin\bash.exe"
if not defined BOOTSTRAP_BASH if exist "C:\msys64\usr\bin\bash.exe" set "BOOTSTRAP_BASH=C:\msys64\usr\bin\bash.exe"
if not defined BOOTSTRAP_BASH for /f "delims=" %%B in ('where bash.exe 2^>nul') do call :bash_from_path "%%~fB"

if not defined BOOTSTRAP_BASH (
  echo error: bootstrap-windows.cmd requires Git Bash or MSYS2 bash.exe 1>&2
  exit /b 1
)
pushd "%~dp0"
"%BOOTSTRAP_BASH%" "./bootstrap-windows.sh" %*
set "BOOTSTRAP_RC=%ERRORLEVEL%"
popd
exit /b %BOOTSTRAP_RC%

:bash_from_git
if defined BOOTSTRAP_BASH exit /b 0
if exist "%~1..\bin\bash.exe" set "BOOTSTRAP_BASH=%~1..\bin\bash.exe"
exit /b 0

:bash_from_path
if defined BOOTSTRAP_BASH exit /b 0
if /i "%~1"=="%SystemRoot%\System32\bash.exe" exit /b 0
if /i "%~1"=="%LocalAppData%\Microsoft\WindowsApps\bash.exe" exit /b 0
set "BOOTSTRAP_BASH=%~1"
exit /b 0
