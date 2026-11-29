@echo off
rem ==============================================================================
rem PROTECTED BOOTSTRAP SCRIPT — DO NOT MODIFY UNLESS EXPLICITLY REQUESTED BY USER
rem Guarded by: scripts/check/fast-verify-bootstrap-scripts.shs
rem ==============================================================================
rem Windows Batch Entrypoint for Shared Cross-Platform Phased Build (Phase 3 / Phase 4).
rem Supports 2 Windows configs (mingw = DEFAULT, msvc = optional) and forwards to
rem scripts/bootstrap/build-phase3-phase4.shs so all platforms share ONE script!

setlocal
set "SCRIPT_DIR=%~dp0"
set "WIN_CFG=%SIMPLE_WIN_CONFIG%"
if not defined WIN_CFG set "WIN_CFG=mingw"

for %%A in (%*) do (
  if /i "%%~A"=="/msvc" set "WIN_CFG=msvc"
  if /i "%%~A"=="--msvc" set "WIN_CFG=msvc"
  if /i "%%~A"=="--win-config=msvc" set "WIN_CFG=msvc"
  if /i "%%~A"=="/mingw" set "WIN_CFG=mingw"
  if /i "%%~A"=="--mingw" set "WIN_CFG=mingw"
  if /i "%%~A"=="--win-config=mingw" set "WIN_CFG=mingw"
)

set "BOOTSTRAP_SH="
for /f "delims=" %%G in ('where git.exe 2^>nul') do call :sh_from_git "%%~dpG"
if not defined BOOTSTRAP_SH if exist "C:\Program Files\Git\bin\sh.exe" set "BOOTSTRAP_SH=C:\Program Files\Git\bin\sh.exe"
if not defined BOOTSTRAP_SH if exist "C:\msys64\usr\bin\sh.exe" set "BOOTSTRAP_SH=C:\msys64\usr\bin\sh.exe"
if not defined BOOTSTRAP_SH for /f "delims=" %%B in ('where sh.exe 2^>nul') do call :sh_from_path "%%~fB"
if not defined BOOTSTRAP_SH if exist "C:\Program Files\Git\bin\bash.exe" set "BOOTSTRAP_SH=C:\Program Files\Git\bin\bash.exe"
if not defined BOOTSTRAP_SH if exist "C:\msys64\usr\bin\bash.exe" set "BOOTSTRAP_SH=C:\msys64\usr\bin\bash.exe"
if not defined BOOTSTRAP_SH for /f "delims=" %%B in ('where bash.exe 2^>nul') do call :sh_from_path "%%~fB"

if not defined BOOTSTRAP_SH (
  echo error: build-phase3-phase4.bat requires Git Bash or MSYS2 sh.exe/bash.exe 1>&2
  exit /b 1
)

set "MSYS2_ARG_CONV_EXCL=/msvc;/mingw;--win-config=;CL="
"%BOOTSTRAP_SH%" "%SCRIPT_DIR%build-phase3-phase4.shs" --win-config=%WIN_CFG% %*
exit /b %ERRORLEVEL%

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
