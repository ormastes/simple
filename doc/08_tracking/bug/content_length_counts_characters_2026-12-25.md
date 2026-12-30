# Content-Length written with `text.len()`: a body with an umlaut is cut

**Status:** open. Repaired here on 2026-12-25 except in the frozen copies below.

`text.len()` and `text.length()` count characters; Content-Length counts bytes.
"Grüße" was announced with 5 and sent with 7 bytes, so a client that takes what
was announced loses the end of the body. The same in the interpreter, the JIT
and native code.

## Repaired

| Kind | Files |
|---|---|
| UI servers and clients | `src/app/ui.tui_web/server.spl`, `src/app/ui.test_api/mount.spl`, `src/app/ui/live_access_main.spl` |
| HTTP library | `src/lib/web/http/server.spl`, `http/response.spl` in three tiers, `gc_async_mut/http_server/response.spl`, `net/pure_server.spl` in two tiers, `web_framework/controller.spl`, the mock answer in `browser_engine/net/h1_client.spl` |
| MCP, LSP and debugger frames | `mcp_sdk/transport/stdio.spl`, `spipe_mcp`, `simple_dap_main`, `lldb_dap`, `lsp/nogc_sync_mut/main_wasi.spl`, `src/app/editor/debug_process_*.spl`, `editor/services/debug_session_dap_protocol.spl`, six tools in `examples/10_tooling` |
| STOMP | `nogc_sync_mut/stomp/frame.spl` |

Two readers counted characters as well: the frame parser of the editor's
debugger, which mixed `buf[i:j]` (characters) with `slice` (bytes), and the
WASI language server.

Specs: `test/01_unit/lib/http/declared_body_length_spec.spl` and
`test/02_integration/app/app_declared_body_length_spec.spl`.

Changed by reading only: `gc_async_mut/http_server/response.spl` and
`stomp/frame.spl`, whose builders cannot be called at all today (they use
functions they do not import), the mock answer, `spipe_mcp`, `main_wasi`,
`src/app/editor` and the example tools.

## Still open

- Frozen copies, to be repaired in their own repositories:
  `src/app/devhub/gui_server.spl:61` and `src/app/llm_caret/main.spl:1070`
  (ormastes/simple-caret-suite);
  `src/app/office/sheets/calc_gui_host.spl` and `calc_access_session_host.spl`
  (ormastes/simple-ide).
- `src/app/ui.web/ui_routes.spl:384` is repaired on its own branch.
- `src/compiler_rust/lib/std/src/mcp/core/transport.spl`, four places, in the
  seed's old library. Not examined further.

Not a fault: `src/app/devhub/adapter_minio.spl:861` and
`browser_engine/net/h1_client.spl:529` count byte lists.
