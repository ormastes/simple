# LSP MCP Non-Position Timeout Envelope Prevention Spec

Prevention guard for `lsp_mcp_nonposition_timeout_success_2026_11_03`, ensuring non-position LSP MCP tool wrappers never classify timeout sentinels as JSON-RPC success results.

## Scenarios
1. `view_result` and `command_result` emit JSON-RPC error `-32001` on timeout prefixes.
2. `lsp_diagnostics_output` and `diagnostics_result` normalize killed-process timeout markers to `-32001` while keeping normal results intact.
