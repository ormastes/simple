# After a refused flat pool the next parse in the same process crashes

- **Id:** refused_flat_pool_breaks_next_parse_2026-12-30
- **Severity:** P2
- **Status:** closed (2026-12-31, linux-aarch64; first closed 2026-12-30, linux-x86_64)

`build_module_from_flat_pool_blob` returns nil for a blob with the right codec line and a damaged body, but the restore has
already emptied parser state that every parse expects to hold one element (`par_text_slot` and others in `parser.spl`, and
slots in `_Ast/decl_nodes.spl`). The next parse stops with "array index out of bounds: index is 0 but length is 0".

A cache cell is checked by digest before this, so it needs a cell that was written damaged.

The test for it exists and does not reach the fault: "should reject digest-valid but malformed pools and allow the next real
parse" in `test/03_system/app/compiler/feature/shared_parse_cache_boundary_spec.spl` has the codec text `spl-flatpool-v7`
typed in, today's codec is `spl-flatpool-v21-join-point-names-v1`, so it fails one step earlier. Put `FLAT_POOL_CODEC_VERSION` there to
reproduce: that example and the four after it then fail (5 of 13).

Repair: make the restore all or nothing (check the whole blob first, or reset the parser state on refusal). A length
test at single slots is not enough: with three slots in `parser_init_with_path` guarded the crash moved to `decl_nodes.spl:2795`.

## Reopened and closed again (2026-12-31)

After the first repair the next parse no longer crashed, but it could still be wrong. New expression nodes start from the
shared lists `expr_empty_i64` and `expr_empty_text`. A restore fills them in place and nothing emptied them, so a blob cut
inside that list gave the next module type arguments that its source does not have. `expr_reset`
(`_AstExpr/nodes.spl`) empties both now, as it does with its other pools.
