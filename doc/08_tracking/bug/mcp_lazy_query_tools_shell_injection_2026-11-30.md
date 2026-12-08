# MCP lazy query tools: client `query`/`file`/`requester` spliced into shell commands

- **ID:** mcp_lazy_query_tools_shell_injection_2026-11-30
- **Severity:** P2 (security — command injection across the MCP trust boundary)
- **Status:** wait-verify (2026-12-08 ARM64 Linux: fixed `std.nogc_sync_mut.env.variables` `sffi_env_get` alias lookup broken by `67da73ebaaa`; `lazy_tools_argv_injection_spec.spl` 8/8 PASS, `lazy_handler_argv_smoke_spec.spl` 3/3 PASS, `lazy_query_argv_injection_spec.spl` 4/5 PASS [positive control requires `rg`]; Windows C-runtime batch-shim verification pending)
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

## Follow-up: remaining sites converted (2026-11-30)

Every `shell_cmd` site that carried a client field in
`src/lib/nogc_async_mut/mcp/main_lazy_{query,diag,cli,vcs,power}_tools.spl`
now spawns with a literal argv (`process_run_bounded`, or `process_run` for
the previously unbounded `relay_execute`). Pipelines are done in Simple, never
re-quoted into a shell string:

- **query** — the 22 `simple query <sub>` handlers (definition, references,
  hover, completions, type-at, signature-help, rename, code-actions,
  workspace-symbols, call/type-hierarchy, semantic-tokens, inlay-hints,
  selection-range, document-formatting, document-highlight, type-definition,
  implementation, folding-range, ast-query, sem-query, query-schema) build an
  argv for `_lazy_query_cli`. `simple_dependencies`: `grep -n` on the file and
  `echo | sed` module naming are Simple; reverse deps are an argv `grep` with
  `--`, capped at 30 lines. `simple_api_diff`: current/previous API lines are
  filtered in Simple from `file_read` and an argv `git show --end-of-options
  <rev>:<file>` (a `--output=...` revision cannot become an option); the
  `diff <(..) <(..)` process substitution is now two private temp files and an
  argv `diff` spawn.
- **diag** — `check`, `symbols`, `status` per-file checks, `run` (path +
  whitespace-split `args`) and `api` use argv; `find | sort | head -30` and
  `find -path | head -5 | xargs grep | head -50` use `dir_walk` + filters + a
  line cap. A bounded-runner timeout (-1) is treated like `timeout`'s 124.
- **cli** — test/build/fmt/lint/fix/doc-coverage argv builders.
- **vcs** — jj diff/log/squash/new argv, `--` before positional
  revisions/paths.
- **power** — `relay_execute` runs `script_path` (the tool's purpose) with
  whitespace-split `command` words as literal argv.

Behaviour deltas (hostile or shell-dependent input only): quoted words inside
`args`/`command` are no longer shell-unquoted; `$VAR`, globs and pipes in
client fields are literal; timeouts report -1; `simple_api module=` picks the
first 5 matches in sorted rather than `find` order; output is capped at 4 MiB
(was unbounded).

Verification (`C:/dev/keep/seeds/simple-local-20261127l.exe test`):
`test/01_unit/lib/nogc_async_mut/mcp/lazy_query_argv_injection_spec.spl` 5/5,
`test/01_unit/lib/nogc_async_mut/mcp/lazy_tools_argv_injection_spec.spl` 7/7,
`test/01_unit/lib/nogc_async_mut/mcp/lazy_handler_argv_smoke_spec.spl` 3/3 (runs the
rewritten `simple_api_diff`, `simple_dependencies` and `simple_api` handler
bodies end to end with hostile bodies, incl. revision `--output=<sentinel>`).
Each converted file has a hostile case that spawns the built argv for real
(as `grep` operands, or `git show` for the `--output=` revision) and asserts
no sentinel file appears. Not run: the 22 `simple query` handlers, diag `check`/`symbols`/`run` and the
CLI/VCS/relay handler bodies (only their argv builders are exercised), a live
MCP server, and `jj` (not installed on the verifying host, so the VCS spawn
path and `--` placement are unverified). The `simple` child gets no `--`
before `path`/`file` (its CLI has no documented `--`), so an option-shaped
value still reaches its own flag parser — no shell, but not option-proof.

**Perf note:** `_diag_spl_files("src/", N)` walks, canonicalises and sorts
the whole tree before capping: 4.3-6.6 s on the 2026-11-30 Windows host
(seed interpreter), with no timeout (the old `find` had 10-15 s). Hit by
`simple_status` fallback and `simple_api module=`. Follow-up: an
early-exit/filtered walk.

## Remaining sites

None carry a client field. Constant commands left as `shell_cmd`:
`main_lazy_query_tools.spl` project-wide dependency summary (2 pipelines,
`file == ""` branch), `main_lazy_diag_tools.spl` `jj diff -r @ --stat`,
`main_lazy_vcs_tools.spl` post-`new` `jj log -r @ --limit 1`. The Windows
batch-shim residual above (C runtime `win_cmd_build_line`) still applies to
every argv spawn and is the remaining reason this stays
verification-pending.

## Follow-ups from the 2026-11-30 security review (not fixed here)

- `main_lazy_query_tools.spl` `_lazy_query_api_line_diff` writes predictable temp files under `/tmp` (symlink attack on Linux) — use a private temp dir or diff in memory.
- VCS tools pass `-r`/`-m` values as separate argv elements; use the attached form (`--revisions=<v>`) so a value starting with `-` can never be read as a jj flag such as `--config`.
- `relay_execute` still has no timeout or output cap.
- `simple_status` with a client-supplied `directory` (e.g. `/`) walks the whole tree before the 30-file cap, with no timeout.

## Windows native C runtime batch-file gate (2026-12-01)

- `src/runtime/platform/windows_batch_args_private.h`: when the resolved target
  ends in `.bat`/`.cmd` (any case, trailing dots/spaces stripped), a target or
  argument holding `&|<>^%!"` or CR/LF is refused rather than escaped —
  `win_cmd_build_line` returns NULL and the owned bounded/async spawns fail with
  EINVAL. Exploit confirmed before the gate: argument
  `x" & echo PWNED > <sentinel> & rem` against a probe `.cmd` created the sentinel.
- `rt_process_run_inherit` used `_spawnvp`, which searched the current
  directory, tried `.bat/.cmd` itself and joined argv unquoted (review repro:
  cwd `probe.bat` + `x&echo INJECTED` ran). `platform/windows_program_resolve_private.h`
  `win_run_inherit` resolves over PATH+PATHEXT without the current/application
  directory, then quotes and gates the RESOLVED program via `win_cmd_build_line`
  + `CreateProcessW`; `process_run_inherit` also resolves Simple-side.
- Owned bounded/async spawns resolve a bare name over PATH only (`.EXE;.COM`),
  with no `CreateProcessW`/`SearchPathW` fallback (both search the current
  directory). `_windows_resolve_cmd` no longer searches `.` before PATH.
- Pinned by `src/runtime/test/rt_windows_command_line_quoting_selfcheck.c`
  (`PASS: 105 check(s)`, llvm-mingw clang 23; real `CommandLineToArgvW`, real
  `.cmd`/`.bat` spawns, inherit bypass) and
  `test/01_unit/lib/nogc_sync_mut/io/process_resolve_windows_cwd_spec.spl`.
- Residuals: a symlinked middle folder in `simple_status` `directory`; absolute
  `directory` values are not confined (only leading `-`/NUL refused).
