@echo off
setlocal
if not [%2]==[] goto :after_fast_options
if "%~1"=="--version" (
    echo simple-lsp-mcp-server 0.9.8
    exit /b 0
)
if "%~1"=="-v" (
    echo simple-lsp-mcp-server 0.9.8
    exit /b 0
)
if "%~1"=="--help" (
    echo simple-lsp-mcp-server 0.9.8
    echo Usage: simple_lsp_mcp_server
    echo        simple_lsp_mcp_server --version
    exit /b 0
)
if "%~1"=="-h" (
    echo simple-lsp-mcp-server 0.9.8
    echo Usage: simple_lsp_mcp_server
    echo        simple_lsp_mcp_server --version
    exit /b 0
)
:after_fast_options
rem The native simple_lsp_mcp_server.exe fails every tools/call ("Missing tool
rem name", AOT arg-extraction codegen bug). Default to source mode: 10/11 LSP
rem tools work; lsp_diagnostics is gated off and returns a message. Opt into
rem native with SIMPLE_LSP_MCP_PREFER_NATIVE=1 once a real tools/call probe passes.
if not "%SIMPLE_LSP_MCP_PREFER_NATIVE%"=="1" goto :source

set "REL=%~dp0release\x86_64-pc-windows-msvc"
rem Default Windows lane is llvm-mingw (gnu triple); deploy-gh-rc-local.shs installs there.
if exist "%~dp0release\x86_64-pc-windows-gnu\simple_lsp_mcp_server.exe" set "REL=%~dp0release\x86_64-pc-windows-gnu"
set "EXE=%REL%\simple_lsp_mcp_server.exe"
if not "%SIMPLE_LSP_MCP_NATIVE%"=="" set "EXE=%SIMPLE_LSP_MCP_NATIVE%"
if not exist "%EXE%" goto :no_native_exe
rem Single-line ifs and gotos only below: a ")" in %EXE% (e.g. under
rem "Program Files (x86)") closes a parenthesized block early (see #17755).
if not exist "%EXE%.sha256" goto :no_sidecar
set "EXPECTED="
set /p EXPECTED=<"%EXE%.sha256"
for /f "tokens=1" %%h in ("%EXPECTED%") do set "EXPECTED=%%h"
set "ACTUAL="
for /f "skip=1 tokens=1" %%h in ('certutil -hashfile "%EXE%" SHA256') do if not defined ACTUAL set "ACTUAL=%%h"
if /i not "%ACTUAL%"=="%EXPECTED%" goto :sha_mismatch
"%EXE%" %*
exit /b %ERRORLEVEL%

:no_sidecar
1>&2 echo error: %EXE% has no .sha256 sidecar; refusing an unadmitted native server
exit /b 2

:sha_mismatch
1>&2 echo error: sha256 mismatch for %EXE%
1>&2 echo   expected %EXPECTED%
1>&2 echo   actual   %ACTUAL%
exit /b 2

:no_native_exe
if not "%SIMPLE_LSP_MCP_NATIVE%"=="" goto :native_missing
call "%REL%\simple_lsp_mcp_server.cmd" %*
goto :done

:native_missing
1>&2 echo error: SIMPLE_LSP_MCP_NATIVE not found: %SIMPLE_LSP_MCP_NATIVE%
exit /b 127

:source
if "%SIMPLE_LIB%"=="" set "SIMPLE_LIB=%~dp0..\src"
if "%SIMPLE_LOG%"=="" set "SIMPLE_LOG=error"
if "%RUST_LOG%"=="" set "RUST_LOG=error"
if "%SIMPLE_EXECUTION_MODE%"=="" set "SIMPLE_EXECUTION_MODE=interpreter"
call "%~dp0simple.cmd" run "%~dp0..\src\app\simple_lsp_mcp\main.spl" %*
set "LSP_MCP_RC=%ERRORLEVEL%"
rem Never write a JSON-RPC frame here: "id":null answers no request and MCP
rem clients reject it as a schema error. stderr + non-zero exit signals death.
if not "%LSP_MCP_RC%"=="0" 1>&2 echo simple_lsp_mcp_server: exited %LSP_MCP_RC%
exit /b %LSP_MCP_RC%

:done
exit /b %ERRORLEVEL%
