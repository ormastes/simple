# Parser Parity: Indented `else:` in `if val`/`if var` Expressions (Prevention)

**Source Spec:** [parser_if_expr_indented_else_prevention_spec.spl](../../../../../../test/01_unit/compiler/10.frontend/parser_if_expr_indented_else_prevention_spec.spl)
**Covers:** `src/compiler/10.frontend/core/parser_stmts.spl`
**Tracks:** `parser_parity_if_expression_else_indent_2026-11-15`

## Overview

Prevents `form == 3` (`if val` / `if var`) inside `parse_if_expr` from diverging from `form == 0` when an `else:` arm is indented under the binding statement, while preserving aligned `else:` blocks and error diagnostics on invalid syntax.

## Scenarios

1. **`if val` Indented `else:`:** `if val x = opt:\n    x + 1\n    else: 0` parses and lowers cleanly.
2. **`if var` Multi-Line Indented `else:`:** `if var x = opt:\n    ...\n    else:\n        5` parses and lowers cleanly.
3. **Aligned Regression & Negative Control:** Aligned `else:` remains valid and malformed bodies still trigger parser errors.
