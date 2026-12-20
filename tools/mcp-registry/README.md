# Simple MCP Server

npm package `@simple-lang/mcp-server`: a native-first launcher for the Simple compiler MCP server. See the [MCP guide](../../doc/07_guide/app/mcp/mcp.md) for the tool surface.

## Usage

```bash
npx @simple-lang/mcp-server
```

## Binary selection

The package embeds the Linux x64 `simple_mcp_server` binary. To use a local binary instead, set `SIMPLE_MCP_SERVER=/path/to/simple_mcp_server`.

## Package files

- `package.json`: npm package metadata
- `server.json`: MCP registry manifest
