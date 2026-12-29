# Fresh Stage-5 `P4b` Native MCP/LSP Endurance & Closure Evidence — Batch T8 (2026-12-29)

- **Host:** Linux `x86_64` (`linux_x86_64`)
- **Compiler (`P4b`):** `bin/simple` (`sha256=0cab0412b8886e9ccb4e320bea38ee8e56e44a77e63d925c07504747406108b1`, `54,234,432` bytes)
- **Stage-5 Native `simple_mcp_server`:** `2,763,120` bytes, `sha256=c0028c2ad89fb7e9b1f06c758d04637a5a15c553e58622ab5d38e1edcd1cc11e`
- **Stage-5 Native `simple_lsp_mcp_server`:** `1,110,640` bytes, `sha256=7c296a8c81c820c32969c4cb84784bc1abeea6607407ddc279885e69ed1c13f3`

## Closed P1 TODO (1)

### TODO `#790` (P1, `mcp`, `common`, `reviewed`) — `mcp-lsp-native-endurance`
- `scripts/check/check-mcp-wrapper-contract.shs`: **PASS** (`mcp_wrapper_source_contract=pass`, `mcp_wrapper_native_contract=pass`, `mcp_config_cached_artifact_contract=pass configs=4`, `t32_wrapper_native_contract=pass wrappers=2`).
- `test/01_unit/app/mcp/health_tools_spec.spl`: **4/4 PASS** (`rc=0`, `1105ms`).
- `scripts/check/check-mcp-lsp-endurance.shs --mcp-bin $ESS/simple_mcp_server --lsp-bin $ESS/simple_lsp_mcp_server`: **PASS** (`rc=0`, `endurance_status=pass`):
  - `sessions=5`, `requests_per_session=10` (50 requests per server)
  - `simple_mcp_server`: `mcp_sessions_ok=5`, `mcp_errors=0`, `mcp_startup_max_ms=0`, `mcp_req_p95_ms=20`, `mcp_req_max_ms=20`, `mcp_rss_max_kib=5960` (`5.82 MiB`), `mcp_fd_max=6`, `mcp_orphans=0`
  - `simple_lsp_mcp_server`: `lsp_sessions_ok=5`, `lsp_errors=0`, `lsp_startup_max_ms=10`, `lsp_req_p95_ms=10`, `lsp_req_max_ms=10`, `lsp_rss_max_kib=3948` (`3.86 MiB`), `lsp_fd_max=6`, `lsp_orphans=0`
