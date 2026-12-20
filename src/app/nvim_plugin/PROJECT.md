# Simple Neovim Plugin (`src/app/nvim_plugin/`) — Phase 1 Split Status

- **Canonical repository:** https://github.com/ormastes/simple.nvim (`main` at `786d8cc7eebb3bf4262662abfd5c734fe9eb8295`, PR `#1`)
- **Donor baseline:** `ormastes/simple` `release/1.0.0` at `e4b3a8fa0fbc2dae61c081ce1db44860a0d17571` (16 files)
- **Catalog entry:** `simple.nvim` in `ormastes/simply` (`PR #15`, `24bad8f2ca0f9a5b197aecab071b197c9fcd6dc8`)
- **Package manifest in destination:** `package.sdn` (`id: simple.nvim`, `name: simple.nvim`)
- **CI freeze gate:** `phase1_frozen` (`simple.nvim`) in `config/check/frozen_migrated_sources.sdn`
- **Reconciliation & verification notes:** All 3 previously in-tree-only Lua modules (`markers.lua`, `test_lens.lua`, `test_workspace.lua`) and shared Lua/query changes are merged in `ormastes/simple.nvim`. Host lacks `luac`/`nvim`; headless Neovim smoke awaits a Neovim-equipped runner in Phase 2.
