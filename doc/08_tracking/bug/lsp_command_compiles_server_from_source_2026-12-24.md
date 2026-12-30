# `simple lsp` compiles the language server from source on every start

- Status: verification_pending
- Severity: P2
- Owner: `src/app/io/_CliCommands/run_commands.spl` (`cli_run_lsp`), release packaging

## Symptom

With `simple-bootstrap-1.0.0-rc.83-linux-x86_64.spk` on a GitHub `ubuntu-24.04`
runner, Neovim starts `simple lsp` and gets no `initialize` reply within the
20 s the `simple.nvim` smoke test allows
(https://github.com/ormastes/simple.nvim/actions/runs/51581878978).

Sending one `initialize` request straight to `simple lsp` on the same package:

| Run | Limit | Result |
|---|---|---|
| https://github.com/ormastes/simple.nvim/actions/runs/51584929658 | 120 s | no stdout, killed by the limit |
| https://github.com/ormastes/simple.nvim/actions/runs/51586799406 | 360 s | no stdout, killed by the limit |

At the end of the second run stderr was at
`phase=hir ... done=445 total=784 ... task_done=2 task_total=6 elapsed_ms=358872`.
Resident memory was 2,710,460 KiB after 100 s. There was no error or crash, only
steady progress. Whether the server answers once compiled is not known.

## Cause

`cli_run_lsp` calls `cli_run_file("src/app/lsp/main.spl", ...)`, so the server and
everything it imports is compiled before `main` runs. The closure is 784 modules
and includes HIR lowering and lint modules of the compiler itself. Which import
under `src/app/lsp` brings those in has not been traced. Direct compiler and CLI
imports are in `nogc_sync_mut/lsp_comment_extract.spl`, `lsp_dsl_service.spl`,
`lsp_query.spl`, the `handlers/` files and `visibility_provider_v1.spl`.

No published package offers a compiled server: the rc.83 package has only
`bin/simple` and `bin/simple-runtime` (its `ESSENTIALS` says `phase 1 is below 3`),
and neither `tools-1.0.0-rc.82` nor the `sdk-1.0.0-rc.1` inventory lists one.

## Fix direction

Ship a compiled language server and let `simple lsp` start it. Trimming the
imports helps too (PR #7874 did that for `query.spl`), but the measured rate was
roughly one module a second in `phase=hir`, so trimming alone is unlikely to
bring the start under 20 s.

## Fix landed (2026-12-26)

1. **CLI prebuilt binary dispatch (`src/app/io/_CliCommands/lsp_binary_dispatch.spl`, `src/app/io/_CliCommands/run_commands.spl`):**
   `cli_run_lsp` now checks `SIMPLE_LSP_BIN` (via `app.io.env_ops.env_get`) and
   prebuilt sibling binaries (`simple-lsp`, `simple_lsp_server`, with `.exe` on
   Windows) beside the active `simple` executable (`cli_current_exe_path()`),
   running the resolved server directly with inherited stdio
   (`process_run_inherit`) before falling back to
   `cli_run_file("src/app/lsp/main.spl", run_args, false, false)`.
2. **Release / tools packaging (`scripts/release/`):**
   - `scripts/release/cross-compile-platform-tools.shs` and
     `scripts/release/publish-local-tools-rc.shs` build and package
     `simple-lsp` (`src/app/lsp/main.spl`, `TOOL_KIND=lsp`) in both `core` and
     `all` tool sets across all target platforms.
   - `scripts/release/assemble-sdk-spk.shs` bundles `bin/simple-lsp[.exe]` (and
     `simple_lsp_server[.exe]` if present) from `--tools-dir` / `--compiler-dir`
     beside `bin/simple` in assembled `simple-sdk-*.spk` archives.
   - `scripts/release/deploy-gh-rc-local.shs` harvests optional `simple-lsp`
     (with `.sha256` sidecar) into `bin/release/<triple>/` when present in an RC.
3. **Unit verification:**
   `test/01_unit/app/io/cli_lsp_prebuilt_dispatch_spec.spl` covers
   `SIMPLE_LSP_BIN` override, sibling binary priority, `.exe` suffix handling,
   self/source rejection, inherited execution with argument/exit-code forwarding,
   and source fallback.

## Retest (`verification_pending`)

Status remains `verification_pending` until a published RC / tools / SDK release
ships the compiled `simple-lsp` binary and `ormastes/simple.nvim` PR #14 passes
the job "Manifest, Plugin Syntax & SDK Version" with the 20 s handshake limit
unchanged.
