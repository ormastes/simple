# Neovim Plugin (simple.nvim)

Pointer doc. The plugin is a separate public repository; this page only says
where it lives, how to install it, and which commit was inspected.

## Canonical repository

- Repo: https://github.com/ormastes/simple.nvim (default branch `main`)
- Inspected commit (`gh api repos/ormastes/simple.nvim/commits/HEAD`):
  `8c79c19bc34c6f9832621a479cc4ab2118f73132`
  (2026-03-15, "feat: initial release of simple.nvim (alpha)")
- The repo has no GitHub releases; pin by commit sha.

## Install guide

- In-tree install guide: [src/app/nvim_plugin/README.md](../../../../src/app/nvim_plugin/README.md)
  (lazy.nvim, packer.nvim and manual install, configuration, commands, keymaps).
- Requirements: Neovim >= 0.9 (0.11+ recommended), and the Simple compiler
  (`bin/simple`) for LSP and test/build commands.
- Note: the in-tree README's install snippets name `nicholasgasior/simple.nvim`.
  The canonical owner is `ormastes/simple.nvim`; use that owner in lazy/packer specs.

## In-tree sources

- Plugin tree: `src/app/nvim_plugin/` (`after/`, `ftdetect/`, `ftplugin/`, `lua/`, `plugin/`).
- Language server it drives: `src/app/lsp/`.
