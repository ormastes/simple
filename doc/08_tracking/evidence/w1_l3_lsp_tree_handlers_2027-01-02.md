# Wave 1 Lane 3 Evidence: LSP Tree Handlers Declared Types & Server Wiring

- **Bug ID:** `lsp_tree_handlers_unreached_undeclared_types_2026-12-23`
- **Date:** 2027-01-02
- **Base SHA:** `d85c5b8fe8e8d3ddbf35ef41de50a3d0044a5583` (`origin/release/1.0.0`)
- **Code SHA:** `11fb074f861ae743c7d08dc03fcdd7a586804b9b`
- **Environment:** `linux-x86_64`, bootstrap seed sha256 `f5759b5390cac7bf523b2a1b638534b2963557b3fa79345469507da34bb6bb90`

## Decision & Root Fix

Retained and completed the LSP tree-handler subsystem (active unit specs and closed-bug acceptance receipts for `lsp_tree_handlers_drop_nodes_found_in_closure_2026-12-23` and `protocol_and_async_lsp_hardening_spec.spl` depend on these modules):

1. **Canonical syntax-tree types declared** in `src/app/lsp/nogc_sync_mut/handlers/tree_walk.spl`:
   `NodeId`, `Span`, `Node`, `Tree`, `QueryCapture`, `QueryMatch`, `Query` (fail-closed `Err` while tree-sitter query SFFI is unavailable), and `QueryCursor`.
2. **Imported across all handler modules and `utils.spl`** in `nogc_sync_mut`, `gc_async_mut`, and `nogc_async_mut` (`references.spl`, `completion.spl`, `verification.spl`, `diagnostics.spl`, `definition.spl`, `hover.spl`, `semantic_tokens.spl`, `utils.spl`), and marked handler entrypoints `pub fn` plus `transport.spl` logging helpers `pub fn` (fixing `log_error` to use `eprint` instead of missing `stdio.write_stderr`).
3. **Connected to `LspServer`** across `src/app/lsp/{nogc_sync_mut,gc_async_mut,nogc_async_mut}/server.spl` via `tree_references`, `tree_completion`, `tree_definition`, `tree_hover`, `tree_diagnostics`, `tree_verification_diagnostics`, and `tree_semantic_tokens`.
4. **Pure-Simple parser & CCU hygiene:** converted legacy `var fn` builder/mutator methods in `definition.spl` and `verification.spl` to `fn`/`me`, fixed stray `source=source` argument in `nogc_sync_mut/handlers/definition.spl`, replaced Rust-style closure sort in `semantic_tokens.spl` with pure-Simple `_sort_semantic_tokens`, and removed the 9 now-passing entries from `scripts/check/pure_simple_parse_tree_baseline.txt` and 6 stale entries from `scripts/check/called_but_undefined_functions_baseline.txt`.
5. **Removed local struct shims** in `test/01_unit/app/lsp/handler_tree_walk_spec.spl` and `test/01_unit/app/lsp/handler_tree_walk_async_variants_spec.spl` so they directly import `Span`, `Node`, `Tree` from `tree_walk.spl`.

## Verification Results

- Pure-Simple parser (`parse_tree_main.spl` over all 105 files in `src/app/lsp/**`): **105/105 PASS** (`PARSE-DONE 105`, 0 failures, down from 9).
- `test/01_unit/app/lsp/handler_tree_types_and_server_wiring_spec.spl`: **4/4 PASS**
- `test/01_unit/app/lsp/handler_tree_walk_spec.spl`: **5/5 PASS**
- `test/01_unit/app/lsp/handler_tree_walk_async_variants_spec.spl`: **6/6 PASS**
- `test/01_unit/app/protocol_and_async_lsp_hardening_spec.spl`: **23/23 PASS**
- `test/01_unit/app/lsp_handlers_spec.spl`: **8/8 PASS**
- `test/01_unit/lib/nogc_sync_mut/lsp/lsp_fast_query_entry_spec.spl`: **4/4 PASS**
- Broader LSP unit specs (`lsp_call_edges`, `lsp_core_hardening`, `lsp_location`, `lsp_reference_role`, `lsp_symbol_key`, `lsp_dsl_routing`, `lsp_visibility_support`): **81/81 PASS**
