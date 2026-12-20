# `std.common.parser` expression and declaration defects (`std_common_parser_defects_2026_12_11`)

**Status:** IN PROGRESS (P2) ? projected from the recorded legacy `fixing` tracker state. Existing claim ownership and acceptance are unchanged.

- Severity: P2
- Owner lane: Subsystem plan 1, Lane 3 (`kimi-win-rel100-sub1-lane3`)
- Base: `origin/release/1.0.0` (`ef352ebf18e`)
- Spec: `test/01_unit/std/parser/treesitter_facade_compat_spec.spl`

## Root causes and fixes (2026-12-11)

The sibling lexer/operator/`let` defects (`1_000`, `0x10`, `and`/`or`/`not`,
`1.foo`, `pub` misparse, `Let` mutability) were already fixed on
`release/1.0.0` by `std_common_parser_lexer_operator_let_defects_2026-12-11`.
The remaining six defects reproduced on `ef352ebf18e` and were fixed as follows:

1. **`~` parsed as logical `Not`** (`parser_expr.spl`, `parse_unary`): `~` mapped
   to `UnaryOp.Not`, silently turning bitwise-not into boolean-not. Added
   `UnaryOp.BitNot` to `src/lib/common/parser/ast.spl`, mapped `~` to it, and
   wired `ast_unary_bitnot` in the interpreter AST converter
   (`test/01_unit/app/interpreter/support/`). This also turns the pinned
   `~1 -> BitNot` case in `ast_convert_expr_spec.spl` green. `simple_common`
   bumped `1.27.0 -> 1.28.0` (ABI `1.27 -> 1.28`, on top of `release/1.0.0`'s
   `1.27.0`) for the additive enum variant.
2. **Bare `return` before a newline failed**: `parse_return` (and `return` in
   `parse_primary`) tested `self.check("\n")`, which only matches keyword or
   operator tokens, never `TokenKind.Newline` (or `Dedent` at EOF without a
   trailing newline). Replaced with `Parser.at_newline_or_end()`.
3. **Unclosed delimiters were accepted** (`(1 + 2`, `a[0` parsed as `Slice`,
   `a[0:1`, call/method `)` and lambda `:`/`)`): `consume_operator(...)` return
   values were ignored. Added `Parser.expect_operator(...) -> Result<(), ParseError>`
   and checked every closing delimiter (plus `fn` `(`, `,`, `)`, `:`, `let` `=`,
   `while`/`for` `:`, `for` `in`, and import `}`).
4. **`parse_expr` ignored trailing tokens**: `parse_expr` returned after the
   first expression without checking the remaining token stream. It now skips
   trailing `Newline` tokens and rejects any leftover token with
   `Unexpected trailing token after expression`.
5. **Statement-level `fn(a, b): 1`**: `parse_statement` routed every `fn` to
   `parse_function` (which demanded a name). `fn` followed by `(` now falls
   through to expression parsing (`Expr.Lambda`), while `fn name(...)` still
   parses as `Stmt.Function`.
6. **Struct/enum bodies were not parsed**: `parse_struct` and `parse_enum`
   returned empty field/variant lists and left body lines to be misparsed as
   top-level statements. Both now parse their indented bodies (`pass`
   placeholders supported), including `Name<T>`, `[T]`, and tuple types in
   `parse_type`, and positional payload types on enum variants. Struct methods
   are explicitly rejected because `Stmt.Struct` has no methods slot.

## Verification receipt (2026-12-11, Windows, Rust seed interpreter)

- `test/01_unit/std/parser/treesitter_facade_compat_spec.spl`: 19 executed,
  15 passed, 4 failed — all 6 new `std_common_parser_defects_2026_12_11`
  regression cases pass; the 4 failures are the pre-existing pinned RED cases
  for `parser_pure_gap_statements_2026_12_11` (`import`, `pub`, `class`, `trait`).
- `test/01_unit/lib/common/parser/common_parser_reported_defects_spec.spl`:
  6/6 passed.
- `test/01_unit/lib/common/parser/common_parser_lexical_contract_spec.spl`:
  10/10 passed.
- `test/01_unit/app/interpreter/ast_convert_expr_spec.spl`: `recognizes bitwise
  not operator` (`~1 -> BitNot`) passes (53/63; remaining 10 are pre-existing
  pinned expression gaps outside this bug).
