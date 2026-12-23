# The closing parenthesis after a nested `if` or `for` block is refused

**Status:** OPEN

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
