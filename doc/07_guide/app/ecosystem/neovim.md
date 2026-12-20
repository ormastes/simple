# Neovim Plugin (simple.nvim)

Pointer doc. The canonical standalone Neovim plugin repository is
[ormastes/simple.nvim](https://github.com/ormastes/simple.nvim); this page links
to the repository, Simply catalog entry, Phase 1 handoff ledger, and the
embedded plugin review status.

## Canonical repository & catalog links

- Repo: https://github.com/ormastes/simple.nvim (default branch `main`)
- Inspected commit / tag: `8c79c19bc34c6f9832621a479cc4ab2118f73132` (`v0.1.0-alpha.1`,
  2026-03-15, "feat: initial release of simple.nvim (alpha)")
- Simply catalog entry: https://ormastes.github.io/simply/projects/simple.nvim/
- Phase 1 handoff ledger:
  [repo_split_cohort1_handoff_2026-12-16.sdn](../../../03_plan/infra/ecosystem_presentation/repo_split_cohort1_handoff_2026-12-16.sdn)
- The standalone repo currently has no GitHub binary release; pin `v0.1.0-alpha.1`
  or commit `8c79c19bc34c6f9832621a479cc4ab2118f73132` in your Neovim plugin manager.

## Install guide

- Standalone install snippet (`lazy.nvim`, `packer.nvim`) and configuration:
  [ormastes/simple.nvim README](https://github.com/ormastes/simple.nvim/blob/main/README.md)
  and the local reference in [src/app/nvim_plugin/README.md](../../../../src/app/nvim_plugin/README.md).
- Requirements: Neovim >= 0.9 (0.11+ recommended), and a full Simple CLI (`simple`
  / `bin/simple`) for LSP and test/build commands.

## LSP compatibility & embedded plugin review

- **LSP command contract:** `simple.nvim` (`lua/simple/lsp.lua`) launches
  `bin/simple lsp` (or `simple lsp` on `PATH`), which matches the CLI dispatch in
  `src/app/cli/_CliMain/main_and_help.spl` (`cli_run_lsp`) and `src/app/lsp/`.
- **Embedded tree vs standalone delta (`2026-12-16`):** `ormastes/simple.nvim`
  (`8c79c19bc34c6f9832621a479cc4ab2118f73132`) has 13 files; in-tree
  `src/app/nvim_plugin/` has 16 files (`+ lua/simple/markers.lua`,
  `lua/simple/test_lens.lua`, `lua/simple/test_workspace.lua`, plus updates in
  shared Lua modules such as `lua/simple/lsp.lua`).
- **Review status:** Per the two-phase repository split plan, `src/app/nvim_plugin/`
  remains in-tree and **unfrozen** under separate embedded-plugin review until those
  three extra modules and shared Lua updates are reconciled into `ormastes/simple.nvim`.
- **Host smoke status:** `nvim` is absent on the `linux-aarch64` verification host,
  so live headless `scripts/smoke/nvim_plugin_smoke.spl` /
  `test/03_system/tools/nvim_plugin_live_spec.spl` execution runs on a Neovim-equipped
  host; the existing Simply PTY capture receipt for `simple.nvim` at `8c79c19bc34c6f9832621a479cc4ab2118f73132`
  remains active.

## In-tree sources

- Embedded plugin tree (under separate review): `src/app/nvim_plugin/` (`after/`, `ftdetect/`, `ftplugin/`, `lua/`, `plugin/`).
- Language server it drives: `src/app/lsp/`.
