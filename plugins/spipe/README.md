# SPipe Plugin for Antigravity (`agy`)

Adds SPipe skills (`spipe`, `spipe-loop`, `spipe-research`, `sp-dev`, `sstack`) to Antigravity (`agy`), together with the `spipe`, `simple-mcp` and `simple-lsp-mcp` MCP servers.

## Contents

| Path | Purpose |
|---|---|
| `plugin.json` | Plugin manifest |
| `skills/` | SPipe skill definitions |
| `assets/` | Plugin assets |

## Install

Install through the repository MCP installer:

```bash
sh config/mcp/install.shs
```

Or install directly with the Antigravity CLI:

```bash
agy plugin validate --strict plugins/spipe
agy plugin install plugins/spipe
```

See also: [MCP guide](../../doc/07_guide/app/mcp/mcp.md).
