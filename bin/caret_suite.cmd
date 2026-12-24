@echo off
rem caret_suite - unified Caret Suite workbench (Windows).
rem Prefers a cached native caret_suite.exe or cs.exe binary; falls back to simple.cmd.
rem cs enforces no restriction option: refuse as bin/caret does. cmd.exe splits
rem --opt=value itself; for /f does it for a quoted word. No call here: it would
rem take a /? among the words for itself.
:restriction_next
if [%1]==[] goto restriction_done
for /f "tokens=1 delims==" %%A in ("%~1") do (
    for %%S in (--ctl --monitor --screen) do if "%%A"=="%%S" goto restriction_done
    for %%O in (--sandbox --no-network --time-limit --memory-limit --fd-limit --thread-limit --network-allow --network-block --read-only --read-write) do if "%%A"=="%%O" (
        >&2 echo error: %%A is not enforced by this binary; refusing to run the program unrestricted. Use operating system restrictions, or pass program arguments after `--`.
        exit /b 2
    )
)
shift /1
goto restriction_next
:restriction_done
if defined SIMPLE_CARET_SUITE_NATIVE (
    if exist "%SIMPLE_CARET_SUITE_NATIVE%" (
        "%SIMPLE_CARET_SUITE_NATIVE%" %*
        exit /b %ERRORLEVEL%
    )
)
if defined SIMPLE_CS_NATIVE (
    if exist "%SIMPLE_CS_NATIVE%" (
        "%SIMPLE_CS_NATIVE%" %*
        exit /b %ERRORLEVEL%
    )
)
if exist "%~dp0..\build\bootstrap\caret-package\caret_suite.exe" (
    "%~dp0..\build\bootstrap\caret-package\caret_suite.exe" %*
    exit /b %ERRORLEVEL%
)
if exist "%~dp0..\build\bootstrap\caret-package\cs.exe" (
    "%~dp0..\build\bootstrap\caret-package\cs.exe" %*
    exit /b %ERRORLEVEL%
)
if exist "%~dp0release\x86_64-pc-windows-msvc\caret_suite.exe" (
    "%~dp0release\x86_64-pc-windows-msvc\caret_suite.exe" %*
    exit /b %ERRORLEVEL%
)
if exist "%~dp0release\x86_64-pc-windows-msvc\cs.exe" (
    "%~dp0release\x86_64-pc-windows-msvc\cs.exe" %*
    exit /b %ERRORLEVEL%
)
if exist "%~dp0release\x86_64-pc-windows-gnu\caret_suite.exe" (
    "%~dp0release\x86_64-pc-windows-gnu\caret_suite.exe" %*
    exit /b %ERRORLEVEL%
)
if exist "%~dp0release\x86_64-pc-windows-gnu\cs.exe" (
    "%~dp0release\x86_64-pc-windows-gnu\cs.exe" %*
    exit /b %ERRORLEVEL%
)
call "%~dp0simple.cmd" "%~dp0..\src\app\llm_caret\cs_main.spl" %*
exit /b %ERRORLEVEL%
