# Orphaned simple-mcp servers survive a dead client on Windows (P1)

**Status:** CLOSED (P1 — fixed and empirically verified on Windows x86_64, 2026-12-19)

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

## 2026-12-18 qsw-w3 Windows x86_64 Verification

- Source `73f0988046b5c4aefeb3a17ef86b062f875af4df` (rebased onto `4dfa6b982382`).
- `src/runtime/test/parent_watch_selfcheck.c` compiled with `x86_64-w64-mingw32-clang`: `PASS parent_watch_selfcheck` (`exit 0`).
- `test/01_unit/app/mcp/parent_watch_spec.spl`: `4 total, 4 passed, 0 failed` via `simple_test_runner.exe --mode=interpreter` on tip Rust seed (`f42cbb8e6bfcac002087a7c9af7877e548cb461d6b88d327e52dd08405d49943`); Stage-4 `rc-1.0.0-rc.71` `simple.exe run` passed 3/4 and failed the 4th (`invalid operands for >`).
- Deployed `tools-1.0.0-rc.76.1` `simple_mcp_server.exe` and `simple_lsp_mcp_server.exe` both survived >8s in a live pipe-held dead-parent test (`exited_on_dead_parent=False`); kept `verification_pending` per `blk_win_rebuilt_mcp_binary`.

## 2026-12-19 W3A/W3AB Closure Verification

- `src/runtime/test/parent_watch_selfcheck.c` (`clang-cl /W4` at `22b8113dd4ddacc01ceaccce039876822335e7b0`): `PASS` (`exit 0`).
- `test/01_unit/app/mcp/parent_watch_spec.spl` (`4/4 PASS`) & `test/01_unit/app/simple_lsp_mcp/lsp_parent_watch_wiring_spec.spl` (`4/4 PASS`) via `dx_bootstrap` (`84a3d6579e0acfd7b412b7993f60fc8873661731`, SHA-256 `6df37eac93b5f219834dd5070cfe3b6a89ef5554ae8105c580acf7ce14485f33`).
- Deployed `bin/release/x86_64-pc-windows-msvc/simple_mcp_server.exe` (SHA-256 `9af14a5c21859eccd34ac6d19937926e51bf5f61753a94e620a5a8c512bd7c5d`) & `simple_lsp_mcp_server.exe` (SHA-256 `95ae833dcbe27edae090816d9640753f61ac77da3aba77657dd656508f21b196`): live dead-parent test with stdin write pipe kept open exited in `0.63s` / `0.59s` (`SIMPLE_MCP_PARENT_WATCH=0` opt-out remained alive `>2.98s` / `>2.69s`).
