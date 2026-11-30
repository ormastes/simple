# MCP lazy query tools: client `query`/`file`/`requester` spliced into shell commands

- **ID:** mcp_lazy_query_tools_shell_injection_2026-11-30
- **Severity:** P2 (security — command injection across the MCP trust boundary)
- **Status:** fix-implemented-verification-pending (partial: see Remaining sites)
- **Created:** 2026-11-30
- **File:** `src/lib/nogc_async_mut/mcp/main_lazy_query_tools.spl`
- **Reachable via:** `src/lib/nogc_async_mut/mcp/main_lazy.spl:67` (`use lazy ... main_lazy_query_tools`)

## Defect

`_simple_pipe_search_text` (rg), `_simple_pipe_workspace_symbols` (`simple run
src/app/cli/query.spl lsp-workspace-symbols-json`) and `handle_simple_search`
(grep, reachable from `simple_pipe surface=search`) built shell strings by
concatenating the raw MCP `query`, `file` and `requester` fields and ran them
through `shell_cmd`. MCP tool arguments are client-controlled, so a query such
as `needle'; touch PWNED; '` executed an arbitrary command.

Reproduction of the old command shape (Git Bash, 2026-11-30):

```
q="needle'; touch simple_mcpq_demo_PWNED; '"
sh -c "timeout 10 rg -n '$q' simple_mcpq_fixture.spl 2>/dev/null | head -51"
ls simple_mcpq_demo_PWNED      # -> exists: injected command ran
```

The sibling copy `src/app/mcp/main_lazy_query_tools.spl` was already migrated
to literal argv (`mcp_run_argv`); its two remaining `shell_cmd` calls (194, 200)
use constant commands with no client field.

## Fix

The three functions now pass client fields as single literal argv elements via
the typed std wrapper `process_run_bounded` (`std.nogc_async_mut.io.process_ops`,
re-exporting `std.nogc_sync_mut.io.process_ops`), with `--` before the pattern
so a query cannot become an rg/grep option. Patterns, the file-scoped raw-query
behaviour, stdout-only search output and the 51/50-line caps (`| head -N`) are
preserved; argv is built by `_simple_pipe_search_argv`,
`_simple_search_grep_argv` and `_simple_pipe_workspace_symbols_argv`.

Behaviour deltas: a workspace-symbols timeout now reports the bounded runner's
code (-1) instead of `timeout`'s 124. On Windows, `process_run_bounded` spawns
via native argv (`rt_process_run_bounded`). **Residual (Windows, native C
runtime):** `win_cmd_build_line` (`windows_command_line_private.h:140`) quotes
an argument only for space/tab/`"` and has no batch-file escaping, so if `rg`,
`grep` or `simple` resolves to a `.cmd`/`.bat` shim, `&|^%` in a query reach
`cmd.exe` again; `_windows_resolve_cmd` also searches the current directory
first, so a planted `rg.bat` would win. The `process_ops.spl:1964-1969`
"safe argument escaping" docstring is false for the C runtime. Not exploitable
on the 2026-11-30 host (all three resolve to PE `.exe`); the Rust seed path
(`std::process::Command`) does escape batch arguments.

## Verification

`C:/dev/keep/seeds/simple-local-20261127l.exe test
test/01_unit/lib/nogc_async_mut/mcp/lazy_query_argv_injection_spec.spl` →
3 passed, 0 failed. The spec checks that each payload (single-quote break-out,
`$(...)`, backticks, newlines) is exactly one unchanged argv element, that a
normal query still finds a literal hit (positive control), and that running the
hostile queries creates no sentinel file and returns an empty (literal-miss)
result.

## Remaining sites (same class, NOT fixed here)

Other `shell_cmd` calls in the same file still interpolate client `file`,
`line`, `rev`, `query` or `requester` values: lines 94, 113, 132, 154, 173,
190, 196, 200, 243, 246, 265, 635, 654, 670,
689 (lsp workspace_symbols query/requester), 708, 727, 743, 759, 775, 784, 804, 820, 836, 845, 868 (ast-query), 887
(sem-query), 899. Sibling lib files `main_lazy_diag_tools.spl`,
`main_lazy_cli_tools.spl`, `main_lazy_vcs_tools.spl`,
`main_lazy_power_tools.spl` have the same pattern. They need the same argv
migration before this bug can be closed.
