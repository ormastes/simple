# MCP and LSP Feature Expert

## Role

Maintain feature-specific process knowledge for MCP and LSP. Use this skill when work touches this feature area and keep it current as the project process produces new artifacts.

## Pipeline Links

- [research](../skill_command/skills/pipe/research/skill.md)
- [design](../skill_command/skills/pipe/design/skill.md)
- [impl](../skill_command/skills/pipe/impl/skill.md)
- [verify](../skill_command/skills/pipe/verify/skill.md)
- [release](../skill_command/skills/pipe/release/skill.md)

## Feature Links

- [MCP guide](../../07_guide/tooling/ai_cli_registration.md)
- [MCP package](../../../tools/mcp-registry/)
- [Tooling source](../../../src/tooling/)
- [MCP notes](../../04_architecture/kairos_like_simple_mcp_llm_dashboard.md)
- `scripts/check/check-lsp-native-smoke.shs <server>`: talks to a built language server and requires a definition at the right line; works on Windows. `check-mcp-native-smoke.shs` covers only the MCP servers
- [MDSOC+ session view](../../05_design/app/source_view/public_view_by_feature_layer.md) — `simple_set_visibility`, auto-revert after 3 requests

- A tree handler collects with a loop over `tree_node_ids` (`src/app/lsp/nogc_sync_mut/handlers/tree_walk.spl`), never with a nested `fn` that pushes into an enclosing array: a closure captures by value and the list stays empty. Nothing in `src` calls these handlers yet: `lsp_tree_handlers_unreached_undeclared_types_2026-12-23`.

## Update Rule

2026-10-25 native Windows investigation: see the
[byte-transport design](../../../05_design/lsp_mcp_windows_byte_transport.md) and
[phase 3 matrix](../../../08_tracking/bug/tooling_phase3_matrix_2026_10_25.md).
LLVM stdio smoke passes, including Content-Type-first headers and Unicode IDs;
Cranelift body writes and actual definition/hover still fail. The native SSpec
runner builds but its Windows temporary-root admission prevents test compilation.
No release PASS or merged PR. Preserve the exhausted six-build LSP repair budget.

After research, requirements, architecture, design, implementation, verification, or release work changes this feature area, add or refresh links here so the next agent can start from the current project state.

Template: [feature_skill.md](../../template/feature_skill.md)
