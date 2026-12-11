# Compiler frontend accepts malformed expression runs (`compiler_parser_accepts_malformed_expression_runs_2026_12_11`)

**Status:** IN PROGRESS (P2) ? projected from the recorded legacy `fixing` tracker state. Existing claim ownership and acceptance are unchanged.

- Severity: P2
- Owner lane: Subsystem plan 1, Lane 3 (`kimi-win-rel100-sub1-lane3`)
- Base: `origin/release/1.0.0` (`ef352ebf18e`)
- Spec: `test/03_system/feature/features/treesitter/treesitter_parser_spec.spl`

## Root causes and fixes (2026-12-11)

Both reported symptoms reproduced on `ef352ebf18e`; they had two distinct root
causes (one syntactic, one in HM type inference):

1. **`42 43 44` parsed as three expression statements (syntax bug)**:
   `parse_block_lexical_body` (`src/compiler/10.frontend/core/parser_stmts.spl`)
   and `parse_module_body`
   (`src/compiler/10.frontend/core/_ParserDecls/enum_module_body.spl`) called
   `parser_skip_newlines_and_semicolons()` after each statement. When no
   separator was present that skipped zero tokens and immediately parsed the
   next literal as another statement (`val a = 1 val b = 2` likewise split
   into two module bindings).
   - Fix: added private `parser_require_statement_boundary(stmt_start_line)`
     and `module_require_statement_boundary(stmt_start_line)` (no new module
     exports). After a statement, the current token must be a separator
     (`Newline`, `;`, `Dedent`, `Eof`), a trailing `else:`/`elif`, an
     enclosing list delimiter (`,`, `)`, `]`, `}` — an inline
     `f(x, if v: 1 else: 0, y)` body ends there), or sit on a later line than
     the statement's start. The later-line allowance is required because the
     Simple lexer emits `Newline` *before* `Dedent`, so a compound block
     (`if`/`for`/`while`/`fn`/`match`) consumes the line break before its
     `Dedent` and leaves the next line's first token already current.
   - Verified against a corpus of `src/compiler/10.frontend/core/**`,
     `src/compiler/30.types/type_infer/**`, and `src/lib/common/parser/**` to
     confirm valid multi-line blocks and inline `if`/`else` arguments are not
     rejected.

2. **`1 + * 2` accepted (HM type-inference bug, not a syntax bug)**:
   Prefix `*x` is unary pointer dereference in the canonical seed grammar
   (`src/compiler_rust/parser/src/expressions/binary.rs:581`, pinned by
   `test_parse_unary_deref` in `src/compiler_rust/test/unit/parser_tests.rs`).
   Both the seed and pure-Simple parsers therefore correctly parse `1 + * 2`
   as `1 + (*2)`; rejecting prefix `*` after a binary operator syntactically
   would also reject valid `1 + *p`.
   The defect was in `HmInferContext.infer_unary_op`
   (`src/compiler/30.types/type_infer/inference_expr_ops.spl`): `case Deref`
   fell through to `Ok(self.fresh_var(span))` for every non-pointer operand,
   silently typing `*2` as `i64` and accepting `1 + * 2` with zero errors.
   - Fix: `case Deref` now rejects concrete non-pointer scalar operands
     (`Int`, `Float`, `Bool`, `Str`, `Char`, `Unit`) with
     `cannot dereference non-pointer operand of type '...'`, while keeping
     `Infer`/`Any`/type-parameter operands lenient for untyped/generic code.

## Verification receipt (2026-12-11, Windows, Rust seed interpreter)

- `test/03_system/feature/features/treesitter/treesitter_parser_spec.spl`:
  40/40 passed (includes new reproducers for fn-body, nested-block, top-level,
  and `val` runs; valid `;`/newline/inline-`else` separators; unary-deref AST
  parity for `1 + * 2`; and `@cfg(not(...))` parse acceptance).
- `test/01_unit/compiler/30.types/match_literal_and_deref_inference_spec.spl`:
  8/8 passed (covers `i32`/`u8` match literal arms, typed match tails,
  out-of-range literal rejection, non-pub `val` constant patterns, HM
  rejection of `1 + * 2`, and acceptance of `1 + *p` over `&i64`).
- Existing regression suites (all `--force-rebuild`, interpreter mode):
  `common_mistake_error_hint_spec.spl` 11/11,
  `paren_tail_after_block_match_val_parity_spec.spl` 4/4,
  `cfg_false_multiline_skip_spec.spl` 4/4,
  `text_arith_infer_spec.spl` 4/4,
  `cfg_decl_check_spec.spl` 18/18,
  `negative_integer_match_pattern_spec.spl` 5/5.
- Real-source corpus check (`parse_module_silent` over 130 compiler/lib
  files): initial boundary check without the enclosing-delimiter allowance
  rejected 16 files, every one on an inline `if c: a else: b` expression
  ending at `)` or `,` inside call arguments; after admitting those four
  closing delimiters, a targeted re-parse of all 16 previously failing files
  plus the 3 modified parser files passes 19/19.
