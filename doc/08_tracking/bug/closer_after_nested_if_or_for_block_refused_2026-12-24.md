# The closing parenthesis after a nested `if` or `for` block is refused

**Status:** CLOSED

```simple
val out = apply("f", fn(item: text) -> text:
    if item == "":
        "none"
    else:
        item)
```

- Seed: `Unexpected token: expected expression, found RParen`.
- Self-hosted parser: `unexpected token in expression: )`.

A nested `match` in the same place works in both parsers
(seed_parser_anonymous_fn_same_line_closer_leaks_indent_2026-11-07). A nested `for` is refused as well.

Workaround: put the parenthesis on a line of its own, or bind the value first and end the block with the name.

Resolution:
- Self-hosted parser (`src/compiler/10.frontend/core/parser_stmts.spl`): closes nested indented blocks at `,`/`)`/`]`/`}` when entered inside enclosing brackets (verified by `test/01_unit/compiler/parser/parser_anonymous_fn_block_call_arg_spec.spl` and `S2_V4` `run` + `native-build`).
- Rust seed parser (`src/compiler_rust/parser/src/lexer/mod.rs`, `src/compiler_rust/parser/src/parser_impl/core.rs`, `src/compiler_rust/parser/src/expressions/helpers.rs`, `src/compiler_rust/parser/src/stmt_parsing/control_flow.rs`): closes nested indented blocks (`if`/`elif`/`else`, `for`, `while`, `loop`, `if`-expr, `match`) on `,`/`)`/`]`/`}` when `Lexer::has_enclosing_forced_brackets()` is true, pops only that block's indent, and still rejects stray top-level closing brackets. Verified by `anonymous_fn_closer_boundaries.rs` (13/13), `seed_closer_after_nested_if_or_for_repro_spec.spl` (3/3), `seed_closer_after_nested_if_or_for_prevention_spec.spl` (3/3), and `doc/08_tracking/evidence/wave5f115_seed_parser_trio_2027-01-01.md`.
