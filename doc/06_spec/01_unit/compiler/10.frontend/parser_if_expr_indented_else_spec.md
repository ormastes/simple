# Parser Parity: Indented `else:` in `if`-Expressions (Reproducer)

**Source Spec:** [parser_if_expr_indented_else_spec.spl](../../../../../../test/01_unit/compiler/10.frontend/parser_if_expr_indented_else_spec.spl)
**Covers:** `src/compiler/10.frontend/core/parser_stmts.spl`
**Tracks:** `parser_parity_if_expression_else_indent_2026-11-15`

## Overview

Validates that the pure-Simple frontend parser accepts `if`-expressions bound inside `val` statements when `else:` or `elif` is indented under the binding column.

## Scenarios

1. **Bug-Report Form:** `val evidence = if capture:\n    Some(1)\n    else: nil` parses and lowers through `HirLowering` with `0` errors.
2. **Indented Multi-Line `else:`:** `else:\n    20` under the `if`-branch parses cleanly.
3. **Indented `elif` + `else:` Chain:** Multi-arm indented continuation chain parses and lowers cleanly.
