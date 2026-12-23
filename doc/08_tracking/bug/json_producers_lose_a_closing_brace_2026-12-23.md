# Sixteen files wrote JSON without its last braces

**Status:** FIXED 2026-12-23 (P2). Tests: see `test_json_texts_lose_a_closing_brace_2026-12-23`.

`}}` in a text literal is one brace (`string_literal_double_brace_collapse_2026-06-16.md`). These literals ended a nested object that way, so
their output was no JSON:

| file | output |
|---|---|
| `src/app/mcp/nogc_async_mut/error_handler.spl`, `schema.spl` | MCP error with data; tool schema |
| `src/app/mcp/{nogc_async_mut,nogc_sync_mut}/handlers/api_handler.spl` | "Unknown tool" answer |
| `src/app/cli/query_check.spl` (now `query_related_information_json` in `query_rich_common.spl`) | `relatedInformation` of a diagnostic |
| `src/app/cli/riscv_gen2_qualification_receipt_contract.spl` | receipt, 4 places |
| `src/app/editor/debug_process_launch_smoke.spl` | DAP launch request |
| `src/lib/nogc_sync_mut/replay/vm/qemu_bridge.spl`, `replay/adapters/qemu_replay_adapter.spl` | QMP `savevm`, `loadvm` |
| `src/lib/nogc_sync_mut/web_framework/tracing.spl` | OTLP span attributes |
| `src/lib/hardware/fpga_linux/fpga_linux_manifest.spl` | FPGA manifest |
| `scripts/check/first_available_iphone_simulator.spl`, `mcp_cmdline_probe_debug.spl`, `scripts/smoke/simple_lsp_protocol_smoke.spl`, `spipe_mcp_protocol_smoke.spl` | requests and a fixture |

Each literal was judged by the text it gives, not by its source: the seed and rc.78 (native) print the same. `"{}}"` and raw `"""` texts
keep every brace and are right. The repair is `...}" + "}"`. No reader was found that was made tolerant to a missing brace.

## Frozen files with the same loss, not changed

- `src/app/llm_caret/messaging/adapter/agent/hook_response.spl:17`
- `src/app/llm_caret/messaging/adapter/chat/teams.spl:55`
- `src/lib/nogc_async_mut/payment/src/gateway/btcpay_connector.spl:50`
- `src/lib/nogc_async_mut/payment/src/gateway/paypal_connector.spl:59` and `:83`

## Seen and not changed

`qemu_bridge.spl` calls `shell` without importing it.

## Runs

Rust seed 21c05364c248, interpreter. `json_producers_balanced_spec` (strict parser): 0 of 6 on the old literals, 6 of 6 now.
`riscv_gen2_qualification_receipt_spec` (the receipt is parsed now): 6 of 7 on the old source, 7 of 7 now. The specs of the changed files pass;
none of them had the short text as its expected value. The two smoke scripts need deployed servers and were not run.
