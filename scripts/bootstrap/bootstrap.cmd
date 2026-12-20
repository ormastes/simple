@echo off
rem Thin Windows CMD launcher for scripts/bootstrap/bootstrap.shs.
setlocal
set "SCRIPT_DIR=%~dp0"

set "BOOTSTRAP_SH="
for /f "delims=" %%G in ('where git.exe 2^>nul') do call :sh_from_git "%%~dpG"
if not defined BOOTSTRAP_SH if exist "C:\Program Files\Git\bin\sh.exe" set "BOOTSTRAP_SH=C:\Program Files\Git\bin\sh.exe"
if not defined BOOTSTRAP_SH if exist "C:\msys64\usr\bin\sh.exe" set "BOOTSTRAP_SH=C:\msys64\usr\bin\sh.exe"
if not defined BOOTSTRAP_SH for /f "delims=" %%B in ('where sh.exe 2^>nul') do call :sh_from_path "%%~fB"
if not defined BOOTSTRAP_SH if exist "C:\Program Files\Git\bin\bash.exe" set "BOOTSTRAP_SH=C:\Program Files\Git\bin\bash.exe"
if not defined BOOTSTRAP_SH if exist "C:\msys64\usr\bin\bash.exe" set "BOOTSTRAP_SH=C:\msys64\usr\bin\bash.exe"
if not defined BOOTSTRAP_SH for /f "delims=" %%B in ('where bash.exe 2^>nul') do call :sh_from_path "%%~fB"

if not defined BOOTSTRAP_SH (
  echo error: bootstrap.cmd requires Git Bash or MSYS2 sh.exe/bash.exe 1>&2
  exit /b 1
)

set "ADD_EXCL=/msvc;/mingw;--win-config=;CL=;--bootstrap-target="
if defined MSYS2_ARG_CONV_EXCL (
  set "MSYS2_ARG_CONV_EXCL=%MSYS2_ARG_CONV_EXCL%;%ADD_EXCL%"
) else (
  set "MSYS2_ARG_CONV_EXCL=%ADD_EXCL%"
)
"%BOOTSTRAP_SH%" "%SCRIPT_DIR%bootstrap.shs" %*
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
