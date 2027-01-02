# LSP tree handlers: unreached, with undeclared types

Status: closed.

- No file in `src` outside `src/app/lsp/*/handlers` imports `references.spl`,
  `completion.spl` or `verification.spl` there. Inside, `definition.spl`,
  `hover.spl` and `diagnostics.spl` import `verification`, and the
  `gc_sync_mut` facades re-export; `server.spl` imports no handler. Specs import only the compiler-output half of `diagnostics.spl`.
- `Tree`, `Node` and `NodeId` in their signatures are not declared in any module
  they import. The interpreter does not notice until a call; a spec has to
  declare structs of the same names to run them.

To decide: connect them to the server with declared types, or delete them.
Found on 2026-12-23 while repairing
`lsp_tree_handlers_drop_nodes_found_in_closure_2026-12-23.md`.

## Resolution (2027-01-02)

Status: closed. Evidence: `doc/08_tracking/evidence/w1_l3_lsp_tree_handlers_2027-01-02.md`.

- Declared canonical `NodeId`, `Span`, `Node`, `Tree`, `QueryCapture`,
  `QueryMatch`, `Query`, and `QueryCursor` in
  `src/app/lsp/nogc_sync_mut/handlers/tree_walk.spl` and imported them across
  all handler modules and `utils.spl` in `nogc_sync_mut`, `gc_async_mut`, and
  `nogc_async_mut`.
- Connected all seven tree handlers to `LspServer` in
  `src/app/lsp/{nogc_sync_mut,gc_async_mut,nogc_async_mut}/server.spl` and
  fixed legacy `var fn` / closure syntax so all 105 files under `src/app/lsp/**`
  parse cleanly with the pure-Simple parser.
- Updated `handler_tree_walk_spec.spl` and
  `handler_tree_walk_async_variants_spec.spl` to import canonical types directly
  without local struct shims, and added
  `test/01_unit/app/lsp/handler_tree_types_and_server_wiring_spec.spl`.
