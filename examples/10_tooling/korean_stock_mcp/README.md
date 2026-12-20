<p align="center"><img src="https://raw.githubusercontent.com/ormastes/simple/release/1.0.0/assets/brand/simple-iceman.svg" width="72" alt="Simple"></p>

# korean_stock_mcp

> In-tree copy of [ormastes/korean_stock_mcp](https://github.com/ormastes/korean_stock_mcp); the standalone repository is the source of truth.

An MCP server, written entirely in [Simple](https://github.com/ormastes/simple), that gives LLM clients Korean stock market data: prices, indices, company financials and news. It makes direct HTTP calls and has no Python dependencies.

Part of the Simple ecosystem: language and toolchain at [ormastes/simple](https://github.com/ormastes/simple), project catalog at [ormastes/simply](https://github.com/ormastes/simply).

## Data sources

| Source | Provides | Credentials |
|--------|----------|-------------|
| KRX (Korea Exchange) | stock price, OHLCV, search, market index, market cap, sector performance | optional `KRX_API_KEY` |
| DART (Financial Supervisory Service) | company info, financial statements | `DART_API_KEY` |
| Google News RSS | market and per-stock news | none |

Keys are read from environment variables (`utils/config.spl`).

## Quick start

The server speaks JSON-RPC 2.0 over stdio and auto-detects Content-Length framing or JSON Lines. From `examples/10_tooling/korean_stock_mcp`:

```bash
export DART_API_KEY=your-key   # needed for DART tools
simple run main.spl
```

Register it with an MCP client, for example Claude Code:

```bash
claude mcp add korean-stock -- simple run /path/to/korean_stock_mcp/main.spl
```

## Layout

```
main.spl          entry point and server loop
protocol.spl      stdio framing, initialize, tools/list schemas
tools.spl         tool dispatch and handlers
json_helpers.spl  JSON building and extraction
sources/          krx_source, dart_source, news_source
utils/            cache (TTL), config (env), formatting
doc/              design notes and known limitations
```

See [`doc/design/korean_stock_mcp.md`](doc/design/korean_stock_mcp.md) for the architecture and [`doc/bug/korean_stock_mcp_limitations.md`](doc/bug/korean_stock_mcp_limitations.md) for known limitations.

## License

No license file is included in this directory; it is distributed with the [Simple](https://github.com/ormastes/simple) project.
