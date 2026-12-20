# Simple LSP MCP Server

npm package `@simple-lang/lsp-mcp-server`: a native-first launcher for the Simple language server (LSP) through MCP. See the [MCP guide](../../doc/07_guide/app/mcp/mcp.md) for the tool surface.

## Usage

```bash
npx @simple-lang/lsp-mcp-server
```

## Binary selection

The package embeds the Linux x64 `simple_lsp_mcp_server` binary. To use a local binary instead, set `SIMPLE_LSP_MCP_SERVER=/path/to/simple_lsp_mcp_server`.

## Package files

- `package.json`: npm package metadata
- `server.json`: MCP registry manifest
