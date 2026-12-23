# LSP tree handlers: unreached, with undeclared types

Status: open.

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
