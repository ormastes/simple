# M5 Shared Compiler & LSP Language Services Inventory (2026-12-02)

Plan: `doc/03_plan/compiler/frontend/dsl_frontend_backend_plugin_plan.md` §M5 & §12 (`LSP-01..10`).
Scope: `src/app/lsp*`, `src/app/simple_lsp_mcp/*`, `src/lib/nogc_sync_mut/lsp/*`, `src/app/cli/query*.spl`.

## 1. Where LSP Lives Today

| Surface | Entry / Owner | Responsibility |
|---|---|---|
| LSP stdio server | `src/app/lsp/main.spl` -> `src/lib/nogc_sync_mut/lsp/main.spl` | JSON-RPC loop; installs `visibility_provider_v1` |
| Document & request handlers | `src/lib/nogc_sync_mut/lsp/{server,lsp_document_sync,lsp_handlers}.spl` | Overlays (`overlay_generation`), push/pull diagnostics (`LspCheckBatchV1`), formatting, rename |
| Fast query child | `src/app/lsp/lsp_query.spl` -> `src/lib/nogc_sync_mut/lsp/lsp_query.spl` | Child queries: `definition`, `references`, `hover`, `completions`, `symbols`, `folding-range`, call hierarchy |
| LSP MCP server | `src/app/simple_lsp_mcp/{main,tools,lsp_query_inproc,lsp_diagnostics_structured_v1}.spl` | In-proc `query_engine` dispatch + structured diagnostics envelope |
| Query & visibility engines | `src/app/cli/{query,query_check,query_engine,query_outline}.spl`, `_QueryVisibility/{query_commands,symbol_resolution}.spl` | Heuristic outline parser, visibility filtering, `check --format=json` |
| Legacy/WASM handler stubs | `src/lib/nogc_sync_mut/lsp/handlers/*.spl`, `parser_adapter.spl` | Tree-sitter stubs; `ParserAdapter.parse_with_core` only counts `()`/`[]` |

## 2. How Operations Work Today

- **Diagnostics**: `lsp_handlers.spl` stages unsaved `.spl` overlays (`LspDiagnosticsSourceV1`) and spawns `src/app/cli/query.spl check <file> --format json` (`query_check.spl` -> `driver.check_file`), decoding into `LspCheckBatchV1` (`valid`, `status`, `incomplete_reason`). Timeouts (`124`), malformed JSON, and stale revisions are rejected (no false `diagnostics: []`). `simple_lsp_mcp` gates `clean` on `status=="complete" && completeness=="pass" && count==0`.
- **Definition / References / Call Hierarchy / Folding**: `lsp_query.spl` and `lsp_query_inproc.spl` call `app.cli.query_engine` (`query_outline.spl` line parser) + `lsp_bounded_search.spl`.
- **Hover / Completions / Semantic Tokens / Workspace Symbols**: `lsp_handlers.spl` spawns `src/app/cli/query_visibility.spl` (`_QueryVisibility/query_commands.spl`); `documentSymbol` calls in-process `LSP_VISIBILITY_QUERY_PROVIDER_V1`.
- **Formatting / Refactor**: `lsp_handlers.spl` spawns `90.tools/formatter/main.spl` on staged overlays or `code_entry.spl` (`simple/refactor/closure`, `simple/ast/views`).

## 3. Hardcoded DSL Assumptions & M5 Gaps

| Location | Hardcoded Assumption / Gap |
|---|---|
| `src/app/cli/query_outline.spl:156` `_domain_block_kind` | Hardcodes 8 names (`schema style ui music bim cad city rtl`); ignores `arch/config/metadata`, `sql/sh/re/json/md/m/loss/nograd`, and catalog aliases. |
| `src/app/cli/_QueryVisibility/query_commands.spl:1254` `domain_block_kind` | Same 8-name hardcoded copy; misses inline `alias{...}` blocks and `SessionBlockCatalog` bindings. |
| `src/compiler/10.frontend/treesitter/outline_lexer.spl:15,112` | Uses static `is_custom_block_kind` (19 names in `region_kinds.spl`) + eager `block_registry()`, not `SessionBlockCatalog`. |
| `src/lib/nogc_sync_mut/lsp/parser_adapter.spl:83-149` | `TreeSitter` arm returns empty `success: true`; `CoreParser` arm only checks unmatched `()`/`[]`. |
| `lsp_handlers.spl` / `lsp_query.spl` / `simple_lsp_mcp` | **Zero** use of `SessionBlockCatalog`, `BlockDefinition` hooks (`completions`, `hover`, `highlight`, `validate`), or `sql_query_profile` (inline `sql{...}` / external `.sql`). |
| Snapshots & completeness | `LspServer` tracks `doc_versions`/`overlay_generation`, but lacks shared `(doc, catalog, provider)` generation tuples and explicit `Complete`/`Partial`/`Unavailable`/`Failed` language-service status. |
| External `.sql` & extraction | No LSP routing/diagnostics/hover/completion for external `.sql` overlays (`LSP-10`), no passive block-to-file extract preview, no explicit passive-only / lazy-analysis contract. |
