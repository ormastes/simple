<!-- codex-research -->

# Workspace Root Write Guard - Detailed Implementation Plan

> **Superseded / consolidated into:** [Simple Workspace, Directory, and Release Architecture](../workspace/workspace_directory_release_architecture.md) (2026-11-30, implemented on `release/1.0.0` 2026-12-02).

Status: **Hardened (G01–G10 fixed; shared policy under `config/workspace/policy.sdn` and `src/lib/*/workspace_policy/`)** (updated 2026-12-02)

## Phase 1 - Policy and Audit — ✅ Hardened

`scripts/check-workspace-root-guard.shs` compiles `FILE.md` (column-1-only table
parsing, G03), linked child manifests (cycle/escape/missing-manifest fail-closed,
G04), and `config/workspace/policy.sdn` in a single pass. Enforces root membership
before mutable-subtree rules (G05), validates every governed ancestor edge (G01),
removes the implicit tracked-file waiver (G02), handles NUL-delimited Git records
and dangling symlinks (G08), and eliminates unconditional `git ls-files` loading
(G10). Measured p95 = 113.8 ms on a 200-boundary / 10,000-declaration / 1,000-path
fixture with 20,000 unrelated files.

## Phase 2 - Fix/Quarantine — ✅ Hardened

`fix` mode moves violations to `.scv/quarantine/root/<timestamp>/` (not the
obsolete `build/workspace_quarantine/` path) with a structured manifest. `--dry-run`
makes zero persistent mutations (G06), and policy/infrastructure errors abort
with exit 2 and zero moves (G07).

## Phase 3 - Lint Integration — ✅ Complete

`src/app/io/cli_ops.spl` defines `_cli_run_workspace_root_guard()` which shells
out to the guard script with `audit --staged`. Both `cli_lint_commands.spl` and
`lint_entry.spl` call it before normal lint. `scripts/check/check-repo-hygiene.shs`
also delegates to `audit --staged`.

## Phase 4 - Commit Hook — ✅ Complete

`scripts/hooks/pre-commit` exists and delegates to
`sh scripts/check-workspace-root-guard.shs audit --staged`. Install via
`git config core.hooksPath scripts/hooks`.

## Phase 5 - Lock/Unlock — ✅ Complete

`lock` mode prints platform-specific commands (Unix chmod / Windows icacls) by
default. `--apply` mutates permissions with a restore manifest saved to
`build/workspace_quarantine/`. `unlock --apply` restores from manifest.

## Phase 6 - Tool-Server Protection — ✅ Complete

`src/lib/nogc_async_mut/mcp/fileio_protection.spl` implements rule-based file
I/O access control with Deny/Protect/Redirect/Atomic/Allow actions, glob/regex
pattern matching, and read/write/delete/rename operation types.

## Bug Fixes (2026-05-29)

- Fixed `policy_tmp_dir()`: replaced manual `mkdir -p` with `mktemp -d` to
  handle non-existent `$TMPDIR` parent directories.
- Fixed 30s+ hang: eliminated unconditional `find -maxdepth 2 | git check-ignore
  --stdin` pipeline (53K+ paths from `.tmp*` worktree dirs). Now only runs
  `git check-ignore` for `--path-file` mode; `--staged` and full audit modes use
  empty ignored list since `git ls-files --others --exclude-standard` already
  excludes ignored paths.
