# Orphaned simple-mcp servers survive a dead client on Windows (P1)

**Status:** fix-implemented-verification-pending (P1)

Observed 2026-12-16 on the Windows host: 17 `bin\release\x86_64-pc-windows-msvc\simple.exe run src\app\mcp\main.spl`
processes whose parent PIDs no longer existed, spawned roughly every 2-15 min from 07:28 to 09:28, each with a
3.7-3.9 GB working set (about 55 GB total). They starved a bootstrap. They never exited.

## EOF-path analysis (source read, not a repro)
The server's stdin EOF handling is correct on paper:
- native: `rt_stdin_read_line_text` (src/runtime/runtime_native.c) returns an empty string on EOF/error.
- interpreter: `mcp_fallback_read_line` (src/app/mcp/main_stdio_fallback.spl) breaks on `rt_stdin_read_byte() < 0`.
- `_mcp_read_message` returns "" on EOF, `_mcp_serve_one_iteration` returns false, `main` exits.
So a closed stdin ends the server. A closed-stdin spec would pass on today's code; it is not a failing test.

## Hypothesis (UNCONFIRMED)
stdin never reaches EOF. `bin/simple_mcp_server.cmd` runs the server as a child of `cmd.exe`. When the client kills the
wrapper, `simple.exe` is orphaned; if any other process (a sibling MCP server or the wrapper chain) inherited the
pipe's write handle, stdin stays open and the blocking read never returns. Orphans could keep each other alive.
To confirm: list the holders of an orphan's stdin pipe (handle.exe) before killing it.
A server blocked inside a long tools/call also cannot notice EOF until the call returns.

## Fix options
1. Parent-alive backstop: add an `rt_getppid` extern (Rust seed interpreter_extern + runtime sffi, C runtime, and
   `src/app/io/minimal_runtime_ops.spl`) and a bounded-poll stdin read that distinguishes timeout from EOF
   (`rt_stdin_read_timeout_v1` returns an empty array for both today). Server exits when the parent is gone.
   Needs a seed redeploy.
2. Wrapper-level: stop interposing `cmd.exe` (generate a direct launch in the `scripts/setup/setup.shs` wrapper
   generator) or run the server in a Windows job object with kill-on-close so killing the wrapper kills the server.

Related: the multi-GB RSS is tracked in 2026-12-16_mcp_run_main_spl_triggers_scv_source_closure_build_multi_gb_rss.
