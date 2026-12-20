# LSP MCP coordinate parsing and query failure envelope observations

Status: source observation; native reproduction UNRUN. This note records existing behavior for acceptance design, not a product repair or a strict coordinate policy decision. No fixing claim is requested because this lane changes only the acceptance checker and does not repair either observed owner.

Source: `08350265b7b7edbc573e919a147ab929d1a8d0a0`.

## Coordinate parsing

`src/app/simple_lsp_mcp/tools.spl:303` (`arg_int_field`) optionally skips an opening quote, accumulates decimal digits, then stops at the first non-digit. It requires at least one digit but does not validate the remainder or JSON value type. Consequently quoted numeric values and numeric prefixes such as `"4oops"` are accepted as coordinate 4 by source inspection. The position handler at `tools.spl:525` rejects absent, initially nonnumeric, or negative values through the `line0 < 0 or char0 < 0` guard and emits `Missing required argument: file/line/character` with `isError: true`.

The advertised position schema in `src/app/simple_lsp_mcp/main.spl` specifies integer coordinates. Strict rejection of all string or fractional values is not established as current executable behavior. The acceptance extension therefore tests a negative line and a wholly nonnumeric character, without asserting unsupported strictness or silently changing parser behavior.

## Query failure envelopes

`src/app/simple_lsp_mcp/lsp_query_inproc.spl:91` declines an unreadable file to the bounded worker. The CLI owner `src/lib/nogc_sync_mut/lsp/lsp_query.spl` returns exit 1 and `No symbol found at FILE:LINE` when it cannot resolve a symbol. `tools.spl:34` converts nonzero worker exits to `command failed with exit code N: ...` text. `tools.spl:464` (`command_result`) makes a JSON-RPC error only for the timeout prefix; other command failures are passed to `make_tool_result` as ordinary successful MCP envelopes. Similarly, `lsp_query_inproc.spl:95` returns code 1 for an empty symbol and `lsp_query_inproc_command_text_v1` renders it as command-failure text.

A client inspecting only MCP `isError` can therefore miss a query failure. The LSP missing-file acceptance case is BLOCKED until a qualified query worker is explicitly pinned. An unreadable path declines the in-process owner, and the checker currently inherits ambient environment; executing that case could select an unrelated runtime. This extension omits that worker-dependent case and does not pretend that current owners set an error flag. The separate source_open missing-path check reads through its own bounded file owner and remains enabled.

## Verification boundary

These are source-backed observations, not runtime-confirmed bug fixes. No native server was dispatched for this note. Root integration must execute the source_open missing-path, local malformed-position, and same-file rewrite/requery acceptance checks against qualified full native binaries before reporting product PASS. LSP missing-file acceptance additionally requires explicit qualified worker identity and remains BLOCKED. Any later parser or envelope repair needs its own scoped claim, implementation, and regression evidence.