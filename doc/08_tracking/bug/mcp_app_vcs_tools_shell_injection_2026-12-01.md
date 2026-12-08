# MCP app VCS tools: client fields spliced into jj/sj shell commands

- **ID:** mcp_app_vcs_tools_shell_injection_2026-12-01
- **Severity:** P2 (security — command injection across the MCP trust boundary)
- **Status:** FIXED — verified 2026-12-08 on ARM64 Linux (VCS file via `mcp_run_argv`; `cli_passthrough.spl` converted to argv by #13179; `vcs_tools_argv_injection_spec.spl` 5/5 PASS, `mcp_cli_argv_passthrough_contract_spec.spl` 7/7 PASS, `mcp_argv_vcs_contract_spec.spl` 1/1 PASS, `cli_passthrough_spec.spl` 14/14 PASS, `cli_passthrough_argv_regression_spec.spl` 4/4 PASS)
- **Created:** 2026-12-01
- **File:** `src/app/mcp/main_lazy_vcs_tools.spl`
- **Reachable via:** `src/app/mcp/main_dispatch.spl:345` (`_dispatch_vcs`, `use app.mcp.main_lazy_vcs_tools`)
- **Related:** `mcp_lazy_query_tools_shell_injection_2026-11-30` (the `src/lib` copy, fixed by PR #13130)

## Defect

The copy of the VCS handlers the MCP server actually loads built jj/sj
commands as shell strings and ran them through the shell helper:

- `simple_diff`: `revision` and comma-split `paths` concatenated unquoted.
- `simple_log`: `revsets` concatenated unquoted.
- `simple_squash`, `simple_new`: `revision` unquoted; `message` wrapped in
  single quotes with no escaping.
- `simple_commit`: `message` single-quoted without escaping.
- `simple_rebase`: `revision`, `destination` unquoted.
- `simple_push`: `bookmark`, `revision` unquoted into `simple sj bookmark set ...`.

MCP tool arguments are client-controlled. Reproduced at the pre-fix tip on
this Windows host (Git Bash `sh`, `jj` not installed — the shell runs the
payload regardless): `handle_simple_log` with
`{"revsets":"@;touch build/mcp_vcs_red_probe_marker"}` created the file.

## Fix

Every spawn now uses `mcp_run_argv` (`process_run_bounded`, literal argv,
stdout+stderr concatenated, timeout mapped to 124). Values travel in attached
long form — `--revisions=<v>` (diff/log), `--revision=<v>`
(squash/rebase/bookmark set), `--message=<v>`, `--destination=<v>` — and
positionals (diff paths, `new` revision, bookmark) follow `--`. A leading `-`
or NUL byte is refused with `-32602` (`mcp_is_safe_operand`, added to
`src/app/mcp/main_lazy_json.spl`). `sj` re-splits its translated jj command on
whitespace (`sj_daemon/request_handler.spl` `_split_words`), so push operands
are additionally refused when they contain whitespace. Constant commands
(`log -r @`, `sj raw jj git fetch`, `sj raw jj rebase -d main@origin`) are
spawned the same way.

## Verification

`C:/dev/keep/seeds/simple-local-20261127l.exe test`:

- `test/01_unit/app/mcp/vcs_tools_argv_injection_spec.spl` — 4/4 pass (argv
  shapes for `'; touch X; '`, `;`, `$(...)`, backticks, newline; real handler
  spawns create no sentinel; leading `-` / NUL / whitespace rejected).
- `test/01_unit/app/mcp_unit/mcp_argv_vcs_contract_spec.spl` — 1/1 pass.
- `test/01_unit/app/mcp_shell_injection_migration_guard_spec.spl` — still red
  on assertions about `main_lazy_json.spl` (`strip_ansi` CSI handling and a
  process-owner text check), unrelated to this file; its
  `vcs.contains("shell_cmd(")` assertion is now satisfied.

Pending: a real `jj` run (not installed on this host) to confirm the
attached-form flags behave identically for normal inputs.

## Audit of other `src/app/mcp/*.spl` shell sites

| Site | Client value? | Verdict |
|---|---|---|
| `cli_passthrough.spl:69` (`handle_cli_passthrough_direct`, via `main_dispatch.spl` `_dispatch_cli_direct`) | yes — ~25 fields (`path`, `filter`, `target`, `query`, `files`, `format`, `package`, `version`, `name`, `action`, `task_id`, `pattern`, `since_id`, `entry_type`, `max_results`, ...) appended unquoted by `_append_cli_args_for_name`; `query` single-quoted unescaped | **Injection closed 2026-12-01:** every interpolated value is single-quoted (`_q`) and option-like positionals (`path`, `query`, `files` pieces, `kind`, `package`, `name`, `action`, `task_id`) are refused by `_cli_unsafe_field`; pinned by `test/01_unit/app/mcp/cli_passthrough_spec.spl` (13/13). **Still open (design, not injection):** the full argv conversion the argv conversion `test/01_unit/app/mcp_unit/mcp_cli_argv_passthrough_contract_spec.spl` already describes (`_cli_args_for_name -> [text]`, `_cli_positional_error`), reconciled with `cli_passthrough_spec.spl`, while keeping the temp-file redirect that avoids the detached-child pipe hang |
| `main_lazy_diag_tools.spl:329` | no (constant `jj diff -r @ --stat`) | may stay |
| `main_lazy_protocol.spl:77` | no (`pwd`) | may stay |
| `main_lazy_query_tools.spl:194`, `:200` | no (constant grep/sort pipelines) | may stay (pinned by the migration guard spec) |
| `main_lazy_json.spl:367` | no (`echo ok` shell probe) | may stay |
| `main_lazy_json.spl:444-449` (`shell_cmd` itself) | carrier only | remove once `cli_passthrough` is converted |
