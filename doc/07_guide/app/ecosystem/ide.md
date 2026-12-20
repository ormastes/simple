# IDE (Simple IDE)

Pointer doc. The IDE has a public satellite repository and in-tree sources.

## Public satellite repository

- Repo: https://github.com/ormastes/simple-ide (default branch `main`)
- Inspected commit (`gh api repos/ormastes/simple-ide/commits/HEAD`):
  `bc7110fce667ab91eab3095e6b78bb013df034dd`
  (2026-06-07, "chore: sync example content from simple")
- The repo has no GitHub releases; pin by commit sha.
- In this repo it is wired as the submodule `examples/10_tooling/simple_ide`
  (see `.gitmodules`); the submodule is not checked out in a bare worktree.

## In-tree sources

- IDE app: `src/app/ide/` (sanity and showcase entries, `EVIDENCE_SHOWCASE.md`, `gui_native_host.spl`, `main.spl`)
- Office and plugin suite guide: [doc/07_guide/app/ide_office_plugin_suite.md](../ide_office_plugin_suite.md)
- LLM integration guide: [doc/07_guide/app/ide_llm_integration_guide.md](../ide_llm_integration_guide.md)
- Extension authoring: [doc/07_guide/app/ide/extension_authoring.md](../ide/extension_authoring.md)
- Terminal editor: [doc/07_guide/app/editor_tui.md](../editor_tui.md)
