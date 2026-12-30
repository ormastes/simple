# A line starting with `.` after a block value changed one branch only

- **ID:** `leading_dot_after_block_value_joins_last_branch_2026-12-30`
- **Severity:** P1 (silent wrong value)
- **Status:** fixed in the self-hosted parser, verification pending (no self-hosted run yet)

```simple
val at = if e > 0:
    "a  "
else:
    "b  "
.trim()
```

The self-hosted lexer joined `.trim()` to the last line of the last branch, so
`at` was `"a  "` for `e = 1`. The seed trims both branches. After
`if c: at = ".."` (a statement) or a `for`, the same line changed the last
statement of the block; the seed refuses that program.

Now a line that leaves the block ends the block first, and the dot belongs to
the value of the whole block (`leading_dot_continues` in `lexer_struct.spl`,
the postfix loops in `parser_expr.spl`). After a statement block it is a parse
error, as in the seed. None of the 57,030 `.spl` files in the checkout had this
form (3,263 tracked files were not checked out and not scanned).

Spec: `test/01_unit/compiler/20.hir/leading_dot_after_block_value_spec.spl`;
5 of its 8 cases fail without the change.

## The report behind it

rc.89 read `(true, at)` below `val at = if ..` as a call of the block's value
("unresolved name: at", `std.oauth2`). That is already repaired on
`release/1.0.0` by `8b4d68d9236`, which rc.89 does not contain
(`hir_val_from_multiline_if_blocks_is_unresolved_2026-12-24`). `(`, `[`, `-`
and `- ` after `if`, `elif`, `if val`, `match`, lambda and `return if` blocks
were checked on the tip: each starts a new statement.

Programs of ours that rc.89 reads wrongly because a `(` line follows an `if`
value: `src/lib/nogc_sync_mut/oauth2.spl:78`, `src/lib/nogc_async_mut/oauth2.spl:83`,
`src/lib/nogc_sync_mut/fuzz.spl:24`, `src/os/apps/sshd/ssh_server_transport_send.spl:88`,
`src/app/simple_lsp_mcp/lsp_query_owned_process_v1.spl:260`,
`src/compiler/80.driver/cache/execution_cache_adapter_v1.spl:748` (by the shape;
not each built with rc.89). They need no change on the tip.
