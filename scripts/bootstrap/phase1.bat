@echo off
rem Canonical thin Windows Phase 1 bootstrap launcher.
rem Delegates Phase 1 (Rust seed + runtime archives) to scripts/bootstrap/bootstrap.shs
rem (with clean fallback to scripts/bootstrap/bootstrap-windows.cmd), or verifies a local
rem --seed-bundle against --trust-anchor using built-in certutil SHA256 and routes onto
rem scripts/bootstrap/phase1-shs-entry.shs without Git Bash, MSYS, WSL, Python, or PowerShell.
rem Design: doc/05_design/infra/bootstrap_redesign_carbon_architecture_v1.md
setlocal EnableExtensions

set "SCRIPT_DIR=%~dp0"
set "DRY_RUN=0"
set "PROFILE=release"
set "OUT_DIR="
set "PRODUCT=all"
set "SEED_BUNDLE="
set "TRUST_ANCHOR="
set "SHS_ENTRY=0"
set "PASSTHROUGH="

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
if /i "%ARG%"=="--shs-entry" (
  set "SHS_ENTRY=1"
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
if /i "%ARG:~0,9%"=="--output=" goto :parse_output_inline
if /i "%ARG%"=="--output" goto :parse_output
if /i "%ARG:~0,10%"=="--product=" (
  set "PRODUCT=%ARG:~10%"
  goto :validate_product
)
if /i "%ARG%"=="--product" (
  if "%~2"=="" (
    echo error: phase1.bat: --product requires a value 1>&2
    exit /b 2
  )
  set "PRODUCT=%~2"
  shift
  goto :validate_product_shift
)
if /i "%ARG:~0,14%"=="--seed-bundle=" (
  set "SEED_BUNDLE=%ARG:~14%"
  if not defined SEED_BUNDLE (
    echo error: phase1.bat: --seed-bundle requires a non-empty directory path 1>&2
    exit /b 2
  )
  shift
  goto :parse_args
)
if /i "%ARG%"=="--seed-bundle" (
  if "%~2"=="" (
    echo error: phase1.bat: --seed-bundle requires a directory path 1>&2
    exit /b 2
  )
  set "SEED_BUNDLE=%~2"
  shift
  shift
  goto :parse_args
)
if /i "%ARG:~0,15%"=="--trust-anchor=" (
  set "TRUST_ANCHOR=%ARG:~15%"
  if not defined TRUST_ANCHOR (
    echo error: phase1.bat: --trust-anchor requires a SHA-256 hex digest 1>&2
    exit /b 2
  )
  shift
  goto :parse_args
)
if /i "%ARG%"=="--trust-anchor" (
  if "%~2"=="" (
    echo error: phase1.bat: --trust-anchor requires a SHA-256 hex digest 1>&2
    exit /b 2
  )
  set "TRUST_ANCHOR=%~2"
  shift
  shift
  goto :parse_args
)
if "%ARG%"=="--" (
  shift
  goto :collect_passthrough
)
echo error: phase1.bat: unknown option '%ARG%' 1>&2
exit /b 2

:parse_output_inline
set "OUT_DIR=%ARG:~9%"
if not defined OUT_DIR goto :err_output_empty
shift
goto :parse_args

:parse_output
if "%~2"=="" goto :err_output_missing
set "OUT_DIR=%~2"
shift
shift
goto :parse_args

:validate_product
if /i "%PRODUCT%"=="slim-compiler" ( shift & goto :parse_args )
if /i "%PRODUCT%"=="all-libs" ( shift & goto :parse_args )
if /i "%PRODUCT%"=="all-tools" ( shift & goto :parse_args )
if /i "%PRODUCT%"=="all" ( shift & goto :parse_args )
echo error: phase1.bat: --product must be slim-compiler, all-libs, all-tools, or all ^(got '%PRODUCT%'^) 1>&2
exit /b 2

:validate_product_shift
if /i "%PRODUCT%"=="slim-compiler" ( shift & goto :parse_args )
if /i "%PRODUCT%"=="all-libs" ( shift & goto :parse_args )
if /i "%PRODUCT%"=="all-tools" ( shift & goto :parse_args )
if /i "%PRODUCT%"=="all" ( shift & goto :parse_args )
echo error: phase1.bat: --product must be slim-compiler, all-libs, all-tools, or all ^(got '%PRODUCT%'^) 1>&2
exit /b 2

:collect_passthrough
if "%~1"=="" goto :args_done
if defined PASSTHROUGH (
  set "PASSTHROUGH=%PASSTHROUGH% %1"
) else (
  set "PASSTHROUGH=%1"
)
shift
goto :collect_passthrough

:show_help
echo Usage: scripts\bootstrap\phase1.bat [options] [-- passthrough...]
echo.
echo Canonical thin Windows Phase 1 launcher ^(delegates to scripts/bootstrap/bootstrap.shs,
echo or routes through verified seed/shs onto scripts/bootstrap/phase1-shs-entry.shs^).
echo.
echo Options:
echo   --help, -h, /?             Show this help message and exit 0
echo   --dry-run                  Print the Phase 1 launcher plan without building
echo   --profile=^<debug^|release^>  Phase 1 seed build profile ^(default: release^)
echo   --output=^<dir^>             Output root forwarded to delegate
echo   --product=^<prod^>           Bootstrap product ^(slim-compiler^|all-libs^|all-tools^|all^)
echo   --seed-bundle=^<dir^>        Local seed bundle dir containing simple.exe or bin\simple.exe
echo   --trust-anchor=^<sha256^>    Expected 64-hex SHA-256 digest of seed binary
echo   --shs-entry                Route Phase 1 through scripts\bootstrap\phase1-shs-entry.shs
exit /b 0

:args_done
set "OUT_DISPLAY=%OUT_DIR%"
if not defined OUT_DISPLAY set "OUT_DISPLAY=build/bootstrap"

if defined SEED_BUNDLE if not defined TRUST_ANCHOR goto :err_need_trust_anchor
if defined TRUST_ANCHOR if not defined SEED_BUNDLE goto :err_need_seed_bundle

set "SEED_BIN="
set "SHS_BIN="
if not defined SEED_BUNDLE goto :after_seed_verify

if "%TRUST_ANCHOR:~63,1%"=="" goto :err_bad_anchor
if not "%TRUST_ANCHOR:~64,1%"=="" goto :err_bad_anchor
if exist "%SEED_BUNDLE%\simple.exe" set "SEED_BIN=%SEED_BUNDLE%\simple.exe"
if not defined SEED_BIN if exist "%SEED_BUNDLE%\bin\simple.exe" set "SEED_BIN=%SEED_BUNDLE%\bin\simple.exe"
if not defined SEED_BIN if exist "%SEED_BUNDLE%\simple" set "SEED_BIN=%SEED_BUNDLE%\simple"
if not defined SEED_BIN if exist "%SEED_BUNDLE%\bin\simple" set "SEED_BIN=%SEED_BUNDLE%\bin\simple"
if not defined SEED_BIN goto :err_missing_seed_bin

set "ACTUAL_SHA="
for /f "skip=1 delims=" %%H in ('certutil -hashfile "%SEED_BIN%" SHA256 2^>nul') do (
  if not defined ACTUAL_SHA set "ACTUAL_SHA=%%H"
)
if errorlevel 1 goto :err_certutil_failed
if not defined ACTUAL_SHA goto :err_empty_sha
set "ACTUAL_SHA=%ACTUAL_SHA: =%"
if "%ACTUAL_SHA:~63,1%"=="" goto :err_malformed_sha
if not "%ACTUAL_SHA:~64,1%"=="" goto :err_malformed_sha
if /i not "%ACTUAL_SHA%"=="%TRUST_ANCHOR%" goto :err_sha_mismatch
set "SHS_ENTRY=1"
if exist "%SEED_BUNDLE%\shs.exe" set "SHS_BIN=%SEED_BUNDLE%\shs.exe"
if not defined SHS_BIN if exist "%SEED_BUNDLE%\bin\shs.exe" set "SHS_BIN=%SEED_BUNDLE%\bin\shs.exe"
if not defined SHS_BIN if exist "%SEED_BUNDLE%\shs" set "SHS_BIN=%SEED_BUNDLE%\shs"
if not defined SHS_BIN if exist "%SEED_BUNDLE%\bin\shs" set "SHS_BIN=%SEED_BUNDLE%\bin\shs"

:after_seed_verify
if not "%SHS_ENTRY%"=="1" goto :after_shs_entry
if not exist "%SCRIPT_DIR%phase1-shs-entry.shs" goto :err_missing_shs_entry
if "%DRY_RUN%"=="1" goto :dry_run_shs_entry
set "SHS_ARGS=--profile=%PROFILE% --product=%PRODUCT%"
if defined OUT_DIR set "SHS_ARGS=%SHS_ARGS% --output=%OUT_DIR%"
if defined SEED_BUNDLE set "SHS_ARGS=%SHS_ARGS% --seed-bundle=%SEED_BUNDLE% --trust-anchor=%TRUST_ANCHOR%"
if defined PASSTHROUGH set "SHS_ARGS=%SHS_ARGS% %PASSTHROUGH%"
if defined SHS_BIN goto :exec_shs_bin
if defined SEED_BIN goto :exec_seed_shs
echo bootstrap-trust-error: phase1.bat: --shs-entry without --seed-bundle requires shs.exe 1>&2
exit /b 64

:dry_run_shs_entry
if defined SEED_BUNDLE (
  echo PHASE1_PLAN^|launcher=phase1.bat^|stage=phase1^|profile=%PROFILE%^|output=%OUT_DISPLAY%^|delegate=scripts/bootstrap/phase1-shs-entry.shs^|seed_bundle=%SEED_BUNDLE%^|trust_anchor=%TRUST_ANCHOR%^|trust=verified^|args=--from=1 --to=1 --product=%PRODUCT%
) else (
  echo PHASE1_PLAN^|launcher=phase1.bat^|stage=phase1^|profile=%PROFILE%^|output=%OUT_DISPLAY%^|delegate=scripts/bootstrap/phase1-shs-entry.shs^|args=--from=1 --to=1 --product=%PRODUCT%
)
echo PHASE_PLAN^|phase=1^|product=%PRODUCT%^|mode=file^|--backend=llvm
exit /b 0

:exec_shs_bin
"%SHS_BIN%" "%SCRIPT_DIR%phase1-shs-entry.shs" %SHS_ARGS%
exit /b %ERRORLEVEL%

:exec_seed_shs
"%SEED_BIN%" run "%SCRIPT_DIR%..\..\src\app\shs\main.spl" "%SCRIPT_DIR%phase1-shs-entry.shs" %SHS_ARGS%
exit /b %ERRORLEVEL%

:err_need_trust_anchor
echo bootstrap-trust-error: phase1.bat: --seed-bundle requires --trust-anchor=^<sha256^> 1>&2
exit /b 64

:err_need_seed_bundle
echo bootstrap-trust-error: phase1.bat: --trust-anchor requires --seed-bundle=^<dir^> 1>&2
exit /b 64

:err_bad_anchor
echo bootstrap-trust-error: phase1.bat: --trust-anchor must be a 64-character hex SHA-256 digest 1>&2
exit /b 64

:err_missing_seed_bin
echo bootstrap-trust-error: phase1.bat: seed binary missing under %SEED_BUNDLE% ^(expected simple.exe or bin\simple.exe^) 1>&2
exit /b 64

:err_certutil_failed
echo bootstrap-trust-error: phase1.bat: certutil SHA256 verification failed for %SEED_BIN% 1>&2
exit /b 64

:err_empty_sha
echo bootstrap-trust-error: phase1.bat: certutil returned empty SHA256 for %SEED_BIN% 1>&2
exit /b 64

:err_malformed_sha
echo bootstrap-trust-error: phase1.bat: malformed SHA256 from certutil 1>&2
exit /b 64

:err_sha_mismatch
echo bootstrap-trust-error: phase1.bat: seed SHA-256 mismatch ^(expected %TRUST_ANCHOR%, got %ACTUAL_SHA%^) 1>&2
exit /b 64

:err_missing_shs_entry
echo error: phase1.bat: missing SHS entry %SCRIPT_DIR%phase1-shs-entry.shs 1>&2
exit /b 3

:after_shs_entry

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
    "%BOOTSTRAP_SH%" "%SCRIPT_DIR%bootstrap.shs" --from=1 --to=1 "--product=%PRODUCT%" "--output=%OUT_DIR%"
  ) else (
    "%BOOTSTRAP_SH%" "%SCRIPT_DIR%bootstrap.shs" --from=1 --to=1 "--product=%PRODUCT%"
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

:err_output_empty
echo error: phase1.bat: --output requires a non-empty directory path 1>&2
exit /b 2

:err_output_missing
echo error: phase1.bat: --output requires a directory path 1>&2
exit /b 2
