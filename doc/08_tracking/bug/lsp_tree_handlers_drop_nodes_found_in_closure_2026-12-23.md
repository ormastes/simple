# LSP tree handlers return an empty list

**Status:** CLOSED (2026-12-23): fixed and verified. Evidence: `doc/08_tracking/evidence/vpclean_l4_2026-12-23.md`

Five handler functions collected nodes with a nested `fn traverse` that pushed
into an array of the enclosing function: `find_all_references`,
`collect_symbols`, `find_verified_symbols`, `find_io_calls_in_symbol` and
`find_error_nodes`. A closure captures by value, so the push changed a copy and
the function returned an empty list. 22 such writes stood in 10 files under
`src/app/lsp/{gc_async_mut,nogc_async_mut,nogc_sync_mut}/handlers`.

They now loop over `tree_node_ids(tree)` (`nogc_sync_mut/handlers/tree_walk.spl`),
which lists the ids in the same order as the old recursion.

Spec: `test/01_unit/app/lsp/handler_tree_walk_spec.spl`. Before the repair
every example written at that point failed with an empty list; after it 5 of 5
pass.

No code in `src` calls these functions, so no running server showed the fault:
see `lsp_tree_handlers_unreached_undeclared_types_2026-12-23.md`.
