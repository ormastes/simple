@echo off
setlocal
rem Simple MCP server launcher (Windows). Mirrors bin/simple_mcp_server:
rem   1. an admitted native exe, hash-checked against its .sha256 sidecar
rem   2. otherwise, unless SIMPLE_MCP_ALLOW_SOURCE_FALLBACK=0, the pure-Simple
rem      source entry on the deployed runtime with isolated SCV snapshot root.
rem The native path inherits stderr; the source path logs it to a per-process
rem dir under <temp>\simple\mcp (see below). Until 2026-09-12 the source path hopped
rem through bin\release\<triple>\simple_mcp_server.cmd, which redirected stderr
rem to ONE process-global %TEMP%\simple_mcp_server.err; the second client
rem (Codex + Claude Code) then died with "The process cannot access the file
rem because it is being used by another process" and never answered.
set "REL=%~dp0release\x86_64-pc-windows-msvc"
rem Default Windows lane is llvm-mingw (gnu triple); deploy-gh-rc-local.shs installs there.
if exist "%~dp0release\x86_64-pc-windows-gnu\simple_mcp_server.exe" set "REL=%~dp0release\x86_64-pc-windows-gnu"
set "EXE="
if not "%SIMPLE_MCP_NATIVE%"=="" (
    set "EXE=%SIMPLE_MCP_NATIVE%"
    goto :exe_selected
)
if exist "%~dp0release\x86_64-pc-windows-gnu\simple_mcp_server.exe" set "EXE=%~dp0release\x86_64-pc-windows-gnu\simple_mcp_server.exe"
if not defined EXE if exist "%~dp0release\x86_64-pc-windows-msvc\simple_mcp_server.exe" set "EXE=%~dp0release\x86_64-pc-windows-msvc\simple_mcp_server.exe"
if not defined EXE if exist "%~dp0release\aarch64-pc-windows-gnu\simple_mcp_server.exe" set "EXE=%~dp0release\aarch64-pc-windows-gnu\simple_mcp_server.exe"
if not defined EXE if exist "%~dp0release\aarch64-pc-windows-msvc\simple_mcp_server.exe" set "EXE=%~dp0release\aarch64-pc-windows-msvc\simple_mcp_server.exe"
if not defined EXE if exist "%~dp0..\build\bootstrap\mcp-package\simple_mcp_server.exe" set "EXE=%~dp0..\build\bootstrap\mcp-package\simple_mcp_server.exe"
if not defined EXE if not "%SIMPLE_MCP_TOOLS_DIR%"=="" if exist "%SIMPLE_MCP_TOOLS_DIR%\simple_mcp_server.exe" set "EXE=%SIMPLE_MCP_TOOLS_DIR%\simple_mcp_server.exe"
if not defined EXE if not "%LOCALAPPDATA%"=="" if exist "%LOCALAPPDATA%\simple\bin\simple_mcp_server.exe" set "EXE=%LOCALAPPDATA%\simple\bin\simple_mcp_server.exe"
if not defined EXE set "EXE=%REL%\simple_mcp_server.exe"
:exe_selected
if "%SIMPLE_LOG%"=="" set "SIMPLE_LOG=error"
if "%RUST_LOG%"=="" set "RUST_LOG=error"
rem Same default as the POSIX wrapper: advertise the full table on the first
rem tools/list instead of auto-mode's 19-tool core set + list_changed upgrade.
if "%SIMPLE_MCP_TOOL_SET%"=="" set "SIMPLE_MCP_TOOL_SET=all"
if not exist "%EXE%" goto :no_exe
if not exist "%EXE%.sha256" (
    echo error: %EXE% has no .sha256 sidecar; refusing an unadmitted native server 1>&2
    exit /b 2
)
set "EXPECTED="
set /p EXPECTED=<"%EXE%.sha256"
for /f "tokens=1" %%h in ("%EXPECTED%") do set "EXPECTED=%%h"
set "ACTUAL="
for /f "skip=1 tokens=1" %%h in ('certutil -hashfile "%EXE%" SHA256') do if not defined ACTUAL set "ACTUAL=%%h"
if /i not "%ACTUAL%"=="%EXPECTED%" (
    echo error: sha256 mismatch for %EXE% 1>&2
    echo   expected %EXPECTED% 1>&2
    echo   actual   %ACTUAL% 1>&2
    exit /b 2
)
"%EXE%" %*
exit /b %ERRORLEVEL%

:no_exe
if not "%SIMPLE_MCP_NATIVE%"=="" (
    echo error: SIMPLE_MCP_NATIVE not found: %SIMPLE_MCP_NATIVE% 1>&2
    exit /b 127
)
if "%SIMPLE_MCP_ALLOW_SOURCE_FALLBACK%"=="0" (
    echo error: simple_mcp_server: no admitted native simple_mcp_server.exe and SIMPLE_MCP_ALLOW_SOURCE_FALLBACK=0 1>&2
    exit /b 127
)
set "SIMPLE_RUNTIME=%REL%\simple.exe"
if not "%SIMPLE_BINARY%"=="" set "SIMPLE_RUNTIME=%SIMPLE_BINARY%"
rem A Windows host may run the GNU lane rather than MSVC (see
rem config/host/<hostname>.sdn rustup_host_triple), and bin\release\<triple> may
rem hold no deployed runtime at all -- both are true on a GNU-lane host, where
rem the hardcoded MSVC path above resolves to nothing and this wrapper exited
rem 127 with "no admitted simple_mcp_server.exe and no runtime at ...".  The
rem sibling wrappers (simple_lsp_mcp_server.cmd, t32_mcp_server.cmd) do not hit
rem this because they delegate to bin\simple.cmd, which probes further.  Probe
rem the same places here.  An explicit SIMPLE_BINARY still wins over all of them.
if not "%SIMPLE_BINARY%"=="" goto :runtime_resolved
if exist "%SIMPLE_RUNTIME%" goto :runtime_resolved
if exist "%~dp0release\x86_64-pc-windows-gnu\simple.exe" set "SIMPLE_RUNTIME=%~dp0release\x86_64-pc-windows-gnu\simple.exe"
if exist "%SIMPLE_RUNTIME%" goto :runtime_resolved
rem Same precedence as bin\simple.cmd: the committed bin\simple.exe matches
rem the tree; a stale local target\bootstrap seed predating merged syntax
rem (e.g. @when) must not shadow it.
if exist "%~dp0simple.exe" set "SIMPLE_RUNTIME=%~dp0simple.exe"
if exist "%SIMPLE_RUNTIME%" goto :runtime_resolved
if exist "%~dp0..\src\compiler_rust\target\bootstrap\simple.exe" set "SIMPLE_RUNTIME=%~dp0..\src\compiler_rust\target\bootstrap\simple.exe"
:runtime_resolved
if not exist "%SIMPLE_RUNTIME%" (
    echo error: no admitted simple_mcp_server.exe and no runtime at %SIMPLE_RUNTIME% 1>&2
    exit /b 127
)
rem Loud on stderr (before the per-process log redirect below): this branch
rem interprets src\app\mcp\main.spl, which cold-loads the ~915-file compiler
rem closure on EVERY start (minutes, multi-GB working set). The fix
rem is a native simple_mcp_server.exe shipped in the RC, see
rem doc/08_tracking/bug/db/2026-12-16_mcp_run_main_spl_triggers_scv_source_closure_build_multi_gb_rss.sdn
rem and mcp_native_server_exe_not_shipped_in_rc_2026-12-16. SIMPLE_MCP_SOURCE_WARNING=0 silences it.
if not "%SIMPLE_MCP_SOURCE_WARNING%"=="0" 1>&2 echo WARNING: simple_mcp_server: no admitted native %EXE%; falling back to interpreting src\app\mcp\main.spl
if not "%SIMPLE_MCP_SOURCE_WARNING%"=="0" 1>&2 echo WARNING: this cold-loads the compiler source closure on every start: slow startup and multi-GB RSS
if not "%SIMPLE_MCP_SOURCE_WARNING%"=="0" 1>&2 echo WARNING: deploy a native simple_mcp_server.exe with its .sha256 sidecar to avoid this
if "%SIMPLE_LIB%"=="" set "SIMPLE_LIB=%~dp0..\src"
rem Same default as bin\simple_lsp_mcp_server.cmd. On the source path this is
rem CORRECTNESS, not tuning: under the Rust seed's default JIT the explicit
rem `Some(x)` optional constructor lowers to a corrupt value, so
rem storage_root_environment_snapshot()'s LOCALAPPDATA/HOME fields read back as
rem neither nil nor their text, _default_user() answers nil, and every CLI
rem passthrough tool returns "centralized child storage environment is
rem unavailable". Interpreter mode is also FASTER to first reply here
rem (measured 2026-09-13, initialize: 1.20s interpreter vs 3.27s JIT).
rem Seed defect: doc/08_tracking/bug/seed_jit_some_constructor_corrupts_value_2026-09-13.md
rem Interpreter is also what keeps tools/call alive until a fixed seed is
rem deployed: the seed JIT segfaults (rc 139) on the dispatch path. See
rem doc/08_tracking/bug/seed_jit_app_module_function_call_segfaults_windows_2026-09-13.md
rem and doc/08_tracking/bug/seed_jit_function_local_use_segfaults_2026-09-13.md.
if "%SIMPLE_EXECUTION_MODE%"=="" set "SIMPLE_EXECUTION_MODE=interpreter"
rem This branch deliberately runs the seed runtime; its banner is acknowledged.
if "%SIMPLE_RUST_SEED_WARNING%"=="" set "SIMPLE_RUST_SEED_WARNING=0"
set "MCP_TMP=%TEMP%"
if "%MCP_TMP%"=="" set "MCP_TMP=%TMP%"
if "%MCP_TMP%"=="" set "MCP_TMP=%LOCALAPPDATA%\Temp"
set "MCP_LOG_DIR=%MCP_TMP%\simple\mcp"
rem The seed prints ~5 KB of compile-time diagnostics (co-compiled collisions,
rem gc-family and prelude-shadow warnings) before main.spl runs, and MCP
rem clients surface stderr. Default: send stderr to a PER-PROCESS log file under
rem <temp>\simple\mcp (created first; a missing dir or a shared filename made
rem the old %TEMP% redirect fail). SIMPLE_MCP_STDERR=inherit keeps it on stderr.
if /i "%SIMPLE_MCP_STDERR%"=="inherit" (
    if "%SIMPLE_SCV_SNAPSHOT_ROOT%"=="" (
        set "SIMPLE_SCV_SNAPSHOT_ROOT=%MCP_TMP%\simple\scv\mcp_fallback"
        if not exist "%MCP_TMP%\simple\scv\mcp_fallback\" mkdir "%MCP_TMP%\simple\scv\mcp_fallback" 2>nul
    )
    "%SIMPLE_RUNTIME%" run "%~dp0..\src\app\mcp\main.spl" %*
    exit /b %ERRORLEVEL%
)
if not exist "%MCP_LOG_DIR%\" mkdir "%MCP_LOG_DIR%" 2>nul
rem Prune: keep the 20 newest run dirs (by creation time; the stamp in the name
rem is not sortable across days). A running server holds its stderr.log open,
rem so rd fails on that dir and it survives: a live log is never deleted.
for /f "skip=20 delims=" %%d in ('dir /b /ad /t:c /o-d "%MCP_LOG_DIR%\simple_mcp_server_*" 2^>nul') do rd /s /q "%MCP_LOG_DIR%\%%d" 2>nul
set "MCP_STAMP=%DATE:/=%%TIME: =0%"
set "MCP_STAMP=%MCP_STAMP::=%"
set "MCP_STAMP=%MCP_STAMP:.=%"
set "MCP_STAMP=%MCP_STAMP:,=%"
set "MCP_STAMP=%MCP_STAMP: =%"
rem %RANDOM% is seeded per second, so concurrent launches collide; claim a
rem unique per-process directory with mkdir, which fails if it already exists.
set "MCP_N=0"
:mcp_log_claim
set "MCP_RUN_DIR=%MCP_LOG_DIR%\simple_mcp_server_%MCP_STAMP%_%MCP_N%"
mkdir "%MCP_RUN_DIR%" 2>nul && goto :mcp_log_claimed
set /a MCP_N+=1
if %MCP_N% LSS 100 goto :mcp_log_claim
rem Temp dir unwritable: isolate SCV in temp fallback and keep stderr.
if "%SIMPLE_SCV_SNAPSHOT_ROOT%"=="" set "SIMPLE_SCV_SNAPSHOT_ROOT=%MCP_TMP%\simple\scv\mcp_fallback"
"%SIMPLE_RUNTIME%" run "%~dp0..\src\app\mcp\main.spl" %*
exit /b %ERRORLEVEL%
:mcp_log_claimed
if "%SIMPLE_SCV_SNAPSHOT_ROOT%"=="" (
    set "SIMPLE_SCV_SNAPSHOT_ROOT=%MCP_RUN_DIR%\scv"
    if not exist "%MCP_RUN_DIR%\scv\" mkdir "%MCP_RUN_DIR%\scv" 2>nul
)
set "MCP_LOG=%MCP_RUN_DIR%\stderr.log"
echo simple_mcp_server: no admitted native exe; serving src\app\mcp\main.spl on %SIMPLE_RUNTIME% 1>>"%MCP_LOG%"
"%SIMPLE_RUNTIME%" run "%~dp0..\src\app\mcp\main.spl" %* 2>>"%MCP_LOG%"
set "MCP_RC=%ERRORLEVEL%"
rem Startup errors live in the log, so name it on stderr when the server fails.
rem Never write a JSON-RPC frame here: a response with "id":null answers no
rem request, MCP clients reject it as a schema error and hide the real exit.
rem stdout stays protocol-clean; stderr + a non-zero exit is the dead-server signal.
if "%MCP_RC%"=="0" exit /b 0
1>&2 echo simple_mcp_server: exited %MCP_RC%; stderr log: %MCP_LOG%
1>&2 powershell -NoProfile -Command "Get-Content -LiteralPath $env:MCP_LOG -Tail 5" 2>nul
exit /b %MCP_RC%
