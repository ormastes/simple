// Helper functions for expression parsing - lambdas, colon blocks, if expressions, and arguments

use crate::ast::{Argument, Expr, LambdaParam, MacroArg, MoveMode, Pattern};
use crate::Span;
use crate::error::ParseError;
use crate::parser_impl::core::Parser;
use crate::token::TokenKind;

impl<'a> Parser<'a> {
    /// `allow_types`: whether an optional `: Type` may follow each parameter
    /// name. Only true for the pipe-lambda form (`|x, y: i64|`); the
    /// backslash-lambda form (`\x, y: body`) uses a bare trailing `:` to end
    /// the parameter list and start the body, so a per-param `: Type` there
    /// would be ambiguous with that terminator and must stay disabled.
    pub(super) fn parse_remaining_lambda_params(
        &mut self,
        params: &mut Vec<LambdaParam>,
        allow_types: bool,
    ) -> Result<(), ParseError> {
        while self.check(&TokenKind::Comma) {
            self.advance();
            // Support wildcard parameter: \x, _: or |x, _|
            let param_span = self.current.span;
            let name = if self.check(&TokenKind::Underscore) {
                self.advance();
                "_".to_string()
            } else {
                self.expect_identifier()?
            };
            if Self::is_reserved_parameter_name(name.as_str()) {
                return Err(ParseError::syntax_error_with_span(
                    format!("reserved keyword '{}' cannot be used as a parameter name", name),
                    param_span,
                ));
            }
            let ty = if allow_types && self.check(&TokenKind::Colon) {
                self.advance();
                // Use parse_single_type, not parse_type: parse_type continues
                // through `|` to build a union type, which would swallow the
                // pipe-lambda's own closing `|`.
                Some(self.parse_single_type()?)
            } else {
                None
            };
            let default = self.parse_lambda_param_default(allow_types)?;
            params.push(LambdaParam { name, ty, default });
        }
        Ok(())
    }

    /// Optional `= expr` after a lambda parameter. In the pipe form
    /// (`|x = 1| x`) a top-level `|` closes the parameter list, so the default
    /// stops below bitwise-or there; parenthesize one that needs it.
    pub(super) fn parse_lambda_param_default(&mut self, in_pipes: bool) -> Result<Option<Expr>, ParseError> {
        if !self.check(&TokenKind::Assign) {
            return Ok(None);
        }
        self.advance();
        let default = if in_pipes {
            self.parse_bitwise_xor()?
        } else {
            self.parse_expression()?
        };
        Ok(Some(default))
    }

    /// Try to parse a colon-block as a trailing lambda.
    ///
    /// Syntax:
    /// ```text
    /// func arg:
    ///     statement1
    ///     statement2
    /// ```
    ///
    /// This is parsed as `func(arg, fn(): statement1; statement2)`.
    ///
    /// Returns `Some(lambda)` if we see `:` followed by newline and indent,
    /// `None` if this doesn't look like a colon-block.
    pub(super) fn try_parse_colon_block(&mut self) -> Result<Option<Expr>, ParseError> {
        // Must be at a colon
        if !self.check(&TokenKind::Colon) {
            return Ok(None);
        }

        // Peek ahead to see if this is a colon-block
        // We need: colon, newline, indent
        // Since we can't easily peek multiple tokens, we'll consume and check
        self.advance(); // consume ':'

        // Skip any newlines after the colon
        while self.check(&TokenKind::Newline) {
            self.advance();
        }

        // Must have indent for a block
        if !self.check(&TokenKind::Indent) {
            // Check for empty block: colon followed by dedent (comment-only or empty body)
            if self.check(&TokenKind::Dedent) || self.check(&TokenKind::Eof) {
                // Empty colon block — return empty lambda
                return Ok(Some(Expr::Lambda {
                    params: vec![],
                    body: Box::new(Expr::Tuple(vec![])),
                    move_mode: MoveMode::ColonBlock,
                    capture_all: false,
                    return_type: None,
                }));
            }
            // Not a colon-block, but we already consumed the colon
            // This is an error state - colon without proper block
            return Err(ParseError::unexpected_token(
                "indented block after ':'",
                format!("{:?}", self.current.kind),
                self.current.span,
            ));
        }

        self.advance(); // consume Indent

        // Check for immediately empty block (Indent followed by Dedent)
        if self.check(&TokenKind::Dedent) {
            self.advance(); // consume Dedent
            return Ok(Some(Expr::Lambda {
                params: vec![],
                body: Box::new(Expr::Tuple(vec![])),
                move_mode: MoveMode::ColonBlock,
                capture_all: false,
                return_type: None,
            }));
        }

        // Parse statements until dedent
        let mut statements = Vec::new();
        while !self.check(&TokenKind::Dedent) && !self.check(&TokenKind::Eof) {
            // Skip newlines between statements
            while self.check(&TokenKind::Newline) {
                self.advance();
            }

            if self.check(&TokenKind::Dedent) || self.check(&TokenKind::Eof) {
                break;
            }

            let stmt = self.parse_item()?;
            statements.push(stmt);

            // Skip trailing newlines
            while self.check(&TokenKind::Newline) {
                self.advance();
            }
        }

        // Consume dedent if present
        if self.check(&TokenKind::Dedent) {
            self.advance();
        }

        // Wrap statements in a DoBlock expression, then in a Lambda
        let block_expr = Expr::DoBlock(statements);

        Ok(Some(Expr::Lambda {
            params: vec![],
            body: Box::new(block_expr),
            move_mode: MoveMode::ColonBlock,
            capture_all: false, // Do-block wrapping doesn't auto-capture
            return_type: None,
        }))
    }

    /// Parse a curly-brace delimited block as an expression: { stmt; stmt; expr }
    fn parse_brace_block_expr(&mut self) -> Result<Expr, ParseError> {
        self.expect(&TokenKind::LBrace)?;
        // Skip newlines after opening brace
        while self.check(&TokenKind::Newline) || self.check(&TokenKind::Indent) || self.check(&TokenKind::Dedent) {
            self.advance();
        }
        if self.check(&TokenKind::RBrace) {
            self.advance();
            return Ok(Expr::DoBlock(Vec::new()));
        }
        // For simple single-expression blocks like { "alive" }
        let expr = self.parse_expression()?;
        // Skip newlines before closing brace
        while self.check(&TokenKind::Newline) || self.check(&TokenKind::Indent) || self.check(&TokenKind::Dedent) {
            self.advance();
        }
        self.expect(&TokenKind::RBrace)?;
        Ok(expr)
    }

    /// Run `f` with the `as T else:` cast-fallback suffix disabled, restoring
    /// the previous setting afterwards (also on error). Used for the THEN arm
    /// of an inline `if`, whose `else` belongs to the `if`: without this,
    /// `if c: x as i64 else: 7` parsed as `if c: (x as i64 else: 7)` and the
    /// else arm was silently lost.
    pub(crate) fn parse_without_cast_else<T>(
        &mut self,
        f: impl FnOnce(&mut Self) -> Result<T, ParseError>,
    ) -> Result<T, ParseError> {
        let old = self.inline_if_then_call_depth;
        self.inline_if_then_call_depth = Some(self.call_arg_depth);
        let result = f(self);
        self.inline_if_then_call_depth = old;
        result
    }

    /// Parse an if/elif expression (expression position: `skip` is not accepted
    /// as a standalone no-op statement because the expression must yield a value).
    pub(crate) fn parse_if_expr(&mut self) -> Result<Expr, ParseError> {
        self.parse_if_expr_with_skip_stmt(false)
    }

    /// Parse an `elif`/`else if` continuation reached from statement-position
    /// `parse_if` after an inline expression then-branch: here `skip` (when
    /// unbound) is a legal no-op statement in `elif b: skip` and `else: skip`.
    pub(crate) fn parse_if_expr_in_stmt(&mut self) -> Result<Expr, ParseError> {
        self.parse_if_expr_with_skip_stmt(true)
    }

    fn parse_if_expr_with_skip_stmt(&mut self, allow_skip_stmt: bool) -> Result<Expr, ParseError> {
        self.in_if_scope(|p| p.parse_if_expr_inner(allow_skip_stmt))
    }

    fn parse_if_expr_inner(&mut self, allow_skip_stmt: bool) -> Result<Expr, ParseError> {
        // Temporarily disable brace postfix to prevent { body } from being consumed as method call
        let old_no_brace = self.no_brace_postfix;
        self.no_brace_postfix = true;
        let (let_pattern, condition) = self.parse_optional_let_pattern()?;
        self.no_brace_postfix = old_no_brace;

        // Support colon, 'then', or curly brace syntax:
        //   if cond: body
        //   if cond then body else other
        //   if cond { body } else { other }
        let use_braces = self.check(&TokenKind::LBrace);
        if !use_braces {
            // Accept either ':' or 'then' keyword
            if self.check(&TokenKind::Then) {
                self.advance(); // consume 'then'
            } else {
                self.expect(&TokenKind::Colon)?;
            }
        }

        // Support both inline and block-form syntax for then branch
        // Set when a block-form then-arm ends with a same-line trailing
        // `else:`/`elif` so its still-open Indent can be closed by the Dedent
        // that trails the else/elif arm once the whole chain is parsed.
        let mut then_arm_indent_unclosed = false;
        let then_branch = if use_braces {
            // Curly brace form: if cond { body } else { body }
            self.parse_brace_block_expr()?
        } else if self.check(&TokenKind::Newline) {
            // Block-form: parse as DoBlock expression
            self.advance(); // consume Newline

            // A multi-line condition (`if a == x and\n        b == y:`) leaves
            // a compensating DEDENT queued when the continuation column is
            // deeper than the body column — exactly the "Deep" case described
            // on drain_available_deferred_dedents. The statement-form `if`
            // already drains here; without the same drain this expression form
            // hit the DEDENT where it wanted the body's INDENT and failed with
            // "expected Indent, found Dedent", so `val x = if <multi-line
            // cond>:` could not be written at all.
            self.drain_available_deferred_dedents();
            let deferred_before = self.deferred_dedent_count;
            self.deferred_dedent_count = 0;

            // Empty then-branch: `if cond:\nelse: ...` or `if cond:\nelif ...:`
            if self.check(&TokenKind::Else) || self.check(&TokenKind::Elif) {
                // Nothing was consumed on behalf of the pending dedent(s);
                // put them back for whatever parses the else/elif next.
                self.deferred_dedent_count = deferred_before;
                Expr::Tuple(vec![]) // unit value
            } else {
                // Equal-column shape (see `parse_condition_block` /
                // `header_continuation_is_equal_column`): when the
                // condition's trailing-operator continuation line sits at
                // the SAME column as this body, the lexer emits no fresh
                // `Indent` here — the continuation's pseudo-INDENT already
                // opened this level. `expect(Indent)` then failed outright
                // ("expected Indent, found <first body token>"), so
                // `val x = if <multi-line cond>:\n    body` (continuation
                // and body columns equal) could never be written as an
                // if-EXPRESSION even though the equivalent `if` STATEMENT
                // already handles this shape via `parse_condition_block`.
                // See doc/08_tracking/bug/
                // backslash_lambda_multiline_inline_body_dedent_2026-08-28.md.
                let equal_column = self.header_continuation_is_equal_column(deferred_before);
                if !equal_column {
                    self.expect(&TokenKind::Indent)?;
                }

                let in_enclosing_brackets = self.lexer.has_enclosing_forced_brackets();
                let mut statements = Vec::new();
                let mut ended_on_enclosing_delimiter = false;
                // A then-arm may be followed by a same-line trailing `else:`
                // / `elif ...:` at the arm's own column (no Dedent in between)
                // — e.g. `if c:\n    "a" else: "b"`. The self-hosted grammar
                // accepts that form; without the Else/Elif break below the
                // loop fed the `else` to `parse_item` and died with
                // "expected expression, found Else". Mirrors the empty
                // then-branch check above, which already treats a bare
                // Else/Elif as this if-expression's own continuation.
                // See doc/08_tracking/bug/
                // riscv_scalar_product_vhdl_else_parse_2026-08-12.md.
                while !self.check(&TokenKind::Dedent) && !self.is_at_end() {
                    // Skip empty lines and same-line statement separators.
                    while self.check(&TokenKind::Newline) || self.check(&TokenKind::Semicolon) {
                        self.advance();
                    }
                    if self.check(&TokenKind::Dedent)
                        || self.is_at_end()
                        || self.check(&TokenKind::Else)
                        || self.check(&TokenKind::Elif)
                    {
                        break;
                    }
                    if in_enclosing_brackets
                        && !statements.is_empty()
                        && matches!(
                            self.current.kind,
                            TokenKind::RParen | TokenKind::RBracket | TokenKind::RBrace | TokenKind::Comma
                        )
                    {
                        ended_on_enclosing_delimiter = true;
                        break;
                    }

                    statements.push(self.parse_item()?);

                    // Consume one separator after the statement if present.
                    if self.check(&TokenKind::Newline) || self.check(&TokenKind::Semicolon) {
                        self.advance();
                    }
                }

                // When the loop above broke on a same-line trailing
                // Else/Elif instead of the arm's closing Dedent, the arm's
                // Indent stays open: its Dedent is only emitted after the
                // trailing else/elif arm's line ends. Remember this so the
                // Dedent can be consumed once the whole if/elif/else chain
                // has been parsed (see below, next to the
                // continuation_indents reconciliation).
                then_arm_indent_unclosed = self.check(&TokenKind::Else) || self.check(&TokenKind::Elif);

                if self.check(&TokenKind::Dedent) {
                    self.advance();
                } else if ended_on_enclosing_delimiter {
                    self.lexer.pop_indent();
                }

                // Equal-column shape: the terminating Dedent just consumed
                // above IS the continuation's compensating one, so it must
                // not be counted again — mirrors
                // `header_continuation_dedents_to_reconcile`'s
                // `saturating_sub(1)`.
                let deferred = if equal_column {
                    deferred_before.saturating_sub(1)
                } else {
                    deferred_before
                };
                self.deferred_dedent_count += deferred;

                Expr::DoBlock(statements)
            } // close else for empty-then-branch check
        } else if self.check(&TokenKind::Return)
            || self.check(&TokenKind::Break)
            || self.check(&TokenKind::Continue)
            || (allow_skip_stmt && self.check(&TokenKind::Skip) && !self.skip_is_name)
        {
            // Diverging statement (or no-op `skip` in statement-position elif):
            // `if cond: return val`, `elif cond: skip`
            let stmt = self.parse_without_cast_else(|p| p.parse_item())?;
            self.reconcile_inline_body_deferred_dedents();
            Expr::DoBlock(vec![stmt])
        } else if allow_skip_stmt {
            // Statement-position elif continuation: allow no-paren calls and
            // assignments just like inline statement `if` and `else:` arms.
            let node = self.parse_without_cast_else(|p| p.parse_expression_or_assignment())?;
            self.reconcile_inline_body_deferred_dedents();
            match node {
                crate::Node::Expression(expr) => expr,
                stmt => Expr::DoBlock(vec![stmt]),
            }
        } else {
            // Inline form: parse as expression. A trailing `as T` must not
            // claim this if's `else:` as its cast-fallback suffix.
            let expr = self.parse_without_cast_else(|p| p.parse_expression())?;
            // A multi-line CONDITION's trailing-operator continuation
            // (`if a == x and\n    b == y: ...`) can leave a compensating
            // pseudo-DEDENT queued in `deferred_dedent_count` (see
            // `drain_available_deferred_dedents` above). The block-form
            // then-branch drains it via that call; an INLINE then-branch
            // never introduces a competing Indent of its own, so the
            // deferred dedent is still pending right here and must be
            // reconciled the same way `parse_inline_or_block` does for the
            // statement-form `if`, or the next thing this expression-form
            // `if` returns to sees an orphaned Dedent it never expects.
            // See doc/08_tracking/bug/
            // backslash_lambda_multiline_inline_body_dedent_2026-08-28.md.
            self.reconcile_inline_body_deferred_dedents();
            expr
        };

        // Peek through newlines/indents to check for elif/else continuation.
        // Handles multi-line if-expressions like:
        //   val kind = if cond: ValueA
        //              else: ValueB
        // Only consume newlines/indents if elif/else actually follows,
        // otherwise leave them for the outer parser.
        // Track indent count to consume matching Dedent tokens after parsing else.
        let mut continuation_indents = 0;
        if self.check(&TokenKind::Newline) || self.check(&TokenKind::Indent) {
            let has_elif_or_else = self.peek_through_newlines_and_indents_is(&TokenKind::Elif)
                || self.peek_through_newlines_and_indents_is(&TokenKind::Else);
            if has_elif_or_else {
                while self.check(&TokenKind::Newline) || self.check(&TokenKind::Indent) {
                    if self.check(&TokenKind::Indent) {
                        continuation_indents += 1;
                    }
                    self.advance();
                }
            }
        }

        let else_branch = if self.check(&TokenKind::Elif) {
            self.next_if_arm();
            Some(Box::new(self.parse_if_expr_with_skip_stmt(allow_skip_stmt)?))
        } else if self.check(&TokenKind::Else) {
            self.next_if_arm();
            // Support both 'else if' and 'else:' syntax (matching statement parser)
            if self.check(&TokenKind::If) {
                // This is 'else if', treat it as elif
                self.advance(); // consume 'if'
                Some(Box::new(self.parse_if_expr_with_skip_stmt(allow_skip_stmt)?))
            } else if self.check(&TokenKind::LBrace) {
                // Curly brace form: else { body }
                Some(Box::new(self.parse_brace_block_expr()?))
            } else {
                // Accept ':' after else, or skip it for 'then...else...' form
                // (if then was used instead of colon, else doesn't need colon either)
                if self.check(&TokenKind::Colon) {
                    self.advance();
                }

                // Support both inline and block-form syntax for else branch
                let else_expr = if self.check(&TokenKind::Newline) {
                    // Block-form: parse as DoBlock expression
                    self.advance(); // consume Newline
                    self.expect(&TokenKind::Indent)?;

                    let in_enclosing_brackets = self.lexer.has_enclosing_forced_brackets();
                    let mut statements = Vec::new();
                    let mut ended_on_enclosing_delimiter = false;
                    while !self.check(&TokenKind::Dedent) && !self.is_at_end() {
                        // Skip empty lines
                        while self.check(&TokenKind::Newline) {
                            self.advance();
                        }
                        if self.check(&TokenKind::Dedent) || self.is_at_end() {
                            break;
                        }
                        if in_enclosing_brackets
                            && !statements.is_empty()
                            && matches!(
                                self.current.kind,
                                TokenKind::RParen | TokenKind::RBracket | TokenKind::RBrace | TokenKind::Comma
                            )
                        {
                            ended_on_enclosing_delimiter = true;
                            break;
                        }

                        statements.push(self.parse_item()?);

                        // Consume newline after statement if present
                        if self.check(&TokenKind::Newline) {
                            self.advance();
                        }
                    }

                    if self.check(&TokenKind::Dedent) {
                        self.advance();
                    } else if ended_on_enclosing_delimiter {
                        self.lexer.pop_indent();
                    }

                    Expr::DoBlock(statements)
                } else if self.check(&TokenKind::Return)
                    || self.check(&TokenKind::Break)
                    || self.check(&TokenKind::Continue)
                    || (allow_skip_stmt && self.check(&TokenKind::Skip) && !self.skip_is_name)
                {
                    // Diverging statement (or no-op `skip` in statement-position else):
                    // `else: return nil`, `else: skip`
                    let stmt = self.parse_item()?;
                    self.reconcile_inline_body_deferred_dedents();
                    Expr::DoBlock(vec![stmt])
                } else if allow_skip_stmt {
                    // Statement-position else after elif: allow no-paren calls
                    // and assignments uniformly with direct `else:` arms.
                    let node = self.parse_expression_or_assignment()?;
                    self.reconcile_inline_body_deferred_dedents();
                    match node {
                        crate::Node::Expression(e) => e,
                        stmt => Expr::DoBlock(vec![stmt]),
                    }
                } else {
                    // Inline form: parse as expression
                    let e = self.parse_expression()?;
                    // Same reconciliation as the inline then-branch above: the
                    // condition's deferred pseudo-dedent may still be pending
                    // here (an inline then-branch followed immediately by
                    // `else:` on the same source line never gave the earlier
                    // reconcile call a Dedent to consume — `else` was the
                    // next token, not a Newline/Dedent). Reconcile again now
                    // that the whole inline if/else expression is done, or
                    // the leftover dedent surfaces as an orphaned Dedent in
                    // whatever follows this expression.
                    self.reconcile_inline_body_deferred_dedents();
                    e
                };

                Some(Box::new(else_expr))
            }
        } else {
            None
        };

        // Consume Dedent tokens matching the Indent tokens we consumed
        // when peeking through for continuation elif/else.
        // After parsing the else-branch, the token stream has: Newline Dedent
        // We need to consume both to balance the Indent we consumed earlier.
        // If we don't, the block parser will see the Dedent and think the
        // block ended prematurely.
        if continuation_indents > 0 {
            for _ in 0..continuation_indents {
                // Skip the trailing Newline to reach the Dedent
                if self.check(&TokenKind::Newline) {
                    // Peek to see if Dedent follows
                    let next = self.peek_next();
                    if matches!(next.kind, TokenKind::Dedent) {
                        self.advance(); // consume Newline
                        self.advance(); // consume Dedent
                    }
                } else if self.check(&TokenKind::Dedent) {
                    self.advance(); // consume Dedent
                }
            }
        }

        // Close a block-form then-arm Indent left open by a same-line
        // trailing else:/elif. The matching Dedent trails the else/elif arm:
        // consume an optional Newline followed by the Dedent (or a bare
        // Dedent). Defensive — if the tokens are not there (e.g. the else
        // arm already consumed the level), leave the stream untouched.
        // See doc/08_tracking/bug/
        // riscv_scalar_product_vhdl_else_parse_2026-08-12.md.
        if then_arm_indent_unclosed {
            if self.check(&TokenKind::Newline) && matches!(self.peek_next().kind, TokenKind::Dedent) {
                self.advance(); // consume Newline
                self.advance(); // consume Dedent
            } else if self.check(&TokenKind::Dedent) {
                self.advance(); // consume Dedent
            }
        }

        Ok(Expr::If {
            let_pattern,
            condition: Box::new(condition),
            then_branch: Box::new(then_branch),
            else_branch,
        })
    }

    pub(crate) fn parse_arguments(&mut self) -> Result<Vec<Argument>, ParseError> {
        let args_are_higher_order = std::mem::take(&mut self.next_args_higher_order);
        self.expect(&TokenKind::LParen)?;
        let mut args = Vec::new();

        // Skip newlines, indent, and doc comments after opening paren (for multi-line argument lists)
        while self.check(&TokenKind::Newline)
            || self.check(&TokenKind::Indent)
            || matches!(&self.current.kind, TokenKind::DocComment(_))
        {
            self.advance();
        }

        while !self.check(&TokenKind::RParen) && !self.check(&TokenKind::Eof) {
            // Skip any stray whitespace and doc comment tokens at the start of each argument
            while self.check(&TokenKind::Newline)
                || self.check(&TokenKind::Indent)
                || self.check(&TokenKind::Dedent)
                || matches!(&self.current.kind, TokenKind::DocComment(_))
            {
                self.advance();
            }
            if self.check(&TokenKind::RParen) {
                break;
            }

            // Record start position for span
            let arg_start = self.current.span;

            // ROOT FIX (bug struct_spread_paren_form_parses_as_range_2026-08-30):
            // PAREN-form struct spread `S(..base, field: v)`.
            //
            // Before this, `..` here fell through to `parse_expression` ->
            // `parse_range`, producing `Expr::Range { start: None, end: base }`
            // which lowers to `rt_range(0, <tagged object pointer>)` — a range
            // of billions of elements, i.e. a compiler/runtime HANG. All 110
            // spread sites in `src/` use this form; zero use the brace form the
            // parser half-supported.
            //
            // Containment: this is the ONLY place prefix `..` is reinterpreted.
            // `parse_range` is untouched, so `a..b`, `0..n`, `arr[..n]`, `x..`,
            // `for i in 0..n` and `f(1..5)` all still parse as ranges. A bare
            // `f(..)` (full range) and `f(..=x)` also still reach `parse_range`,
            // because we only fire when `..` is followed by a token that can
            // actually start an expression.
            //
            // A genuine prefix-range ARGUMENT (`f(..n)`) is the one shape this
            // reinterprets; HIR rejects `StructSpread` in a non-constructor call
            // with a hard error, so that case becomes a loud diagnostic rather
            // than silent wrongness.
            let is_struct_spread = self.check(&TokenKind::DoubleDot)
                && !matches!(
                    self.peek_next().kind,
                    TokenKind::RParen
                        | TokenKind::RBracket
                        | TokenKind::RBrace
                        | TokenKind::Comma
                        | TokenKind::Colon
                        | TokenKind::Semicolon
                        | TokenKind::Newline
                        | TokenKind::Dedent
                        | TokenKind::Eof
                );
            if is_struct_spread {
                self.advance(); // consume '..'
            }

            // Check for named argument with '=' or ':' syntax
            // Also support keywords as named argument names (e.g., type="model", default=true)
            let mut name = None;
            let maybe_name = if is_struct_spread {
                None
            } else {
                match &self.current.kind {
                    TokenKind::Identifier { name: id, .. } => Some(id.clone()),
                    // Allow keywords as named argument names
                    TokenKind::Type => Some("type".to_string()),
                    TokenKind::Default => Some("default".to_string()),
                    TokenKind::Result => Some("result".to_string()),
                    TokenKind::From => Some("from".to_string()),
                    TokenKind::To => Some("to".to_string()),
                    TokenKind::In => Some("in".to_string()),
                    TokenKind::Is => Some("is".to_string()),
                    TokenKind::As => Some("as".to_string()),
                    TokenKind::Match => Some("match".to_string()),
                    TokenKind::Use => Some("use".to_string()),
                    TokenKind::Alias => Some("alias".to_string()),
                    TokenKind::Bounds => Some("bounds".to_string()),
                    TokenKind::Outline => Some("outline".to_string()),
                    TokenKind::By => Some("by".to_string()),
                    TokenKind::Into => Some("into".to_string()),
                    TokenKind::Onto => Some("onto".to_string()),
                    TokenKind::With => Some("with".to_string()),
                    // Additional keywords used as named argument names in Simple source
                    TokenKind::Loop => Some("loop".to_string()),
                    TokenKind::Unit => Some("unit".to_string()),
                    TokenKind::Sync => Some("sync".to_string()),
                    TokenKind::Async => Some("async".to_string()),
                    TokenKind::Kernel => Some("kernel".to_string()),
                    TokenKind::Val => Some("val".to_string()),
                    TokenKind::Literal => Some("literal".to_string()),
                    TokenKind::Repr => Some("repr".to_string()),
                    TokenKind::Extern => Some("extern".to_string()),
                    TokenKind::Static => Some("static".to_string()),
                    TokenKind::Const => Some("const".to_string()),
                    TokenKind::Shared => Some("shared".to_string()),
                    TokenKind::Dyn => Some("dyn".to_string()),
                    TokenKind::Macro => Some("macro".to_string()),
                    TokenKind::Mixin => Some("mixin".to_string()),
                    TokenKind::Actor => Some("actor".to_string()),
                    TokenKind::Ghost => Some("ghost".to_string()),
                    TokenKind::Gen => Some("gen".to_string()),
                    TokenKind::Impl => Some("impl".to_string()),
                    TokenKind::Gpu => Some("gpu".to_string()),
                    // FR-DRIVER-0001: `class` is reserved but must work as a
                    // named-arg inside @driver(class = DriverClass.Block, ...).
                    TokenKind::Class => Some("class".to_string()),
                    TokenKind::Vec => Some("vec".to_string()),
                    TokenKind::Context => Some("context".to_string()),
                    TokenKind::Feature => Some("feature".to_string()),
                    TokenKind::Scenario => Some("scenario".to_string()),
                    TokenKind::Given => Some("given".to_string()),
                    TokenKind::When => Some("when".to_string()),
                    TokenKind::Then => Some("then".to_string()),
                    TokenKind::On => Some("on".to_string()),
                    TokenKind::Bind => Some("bind".to_string()),
                    TokenKind::New => Some("new".to_string()),
                    TokenKind::Old => Some("old".to_string()),
                    TokenKind::Out => Some("out".to_string()),
                    TokenKind::Var => Some("var".to_string()),
                    TokenKind::Lazy => Some("lazy".to_string()),
                    TokenKind::Skip => Some("skip".to_string()),
                    TokenKind::Move => Some("move".to_string()),
                    TokenKind::Exists => Some("exists".to_string()),
                    // Grid is a keyword for 2D matrix literals, but must be usable as a
                    // named constructor/function argument (e.g., P(grid: 0), LaunchShape(grid: ..., block: ...)).
                    // expect_identifier already handles TokenKind::Grid for field access (p.grid).
                    TokenKind::Grid => Some("grid".to_string()),
                    // `examples` is a Gherkin data-table soft keyword; it must still
                    // work as a named-arg/field label (e.g. K(examples: "ok")).
                    TokenKind::Examples => Some("examples".to_string()),
                    // `and_then` is a Gherkin chained-step soft keyword; same rule
                    // as `examples` — it must still work as a named-arg/field label
                    // (e.g. K(and_then: "ok")).
                    TokenKind::AndThen => Some("and_then".to_string()),
                    // `auto` is a hard keyword (auto modules); it must still work as a
                    // named-arg/field label (e.g. FrontendOffloadSwitch(auto: true)).
                    TokenKind::Auto => Some("auto".to_string()),
                    // Soft keywords that are already legal field names (see
                    // `keyword_name`) must also work as named-arg labels, e.g.
                    // `S(flat: 1, base: 2)`. `flat`/`slice` stay real keywords
                    // in tensor literals; this only affects `<kw> :|=` in args.
                    TokenKind::Flat => Some("flat".to_string()),
                    TokenKind::Slice => Some("slice".to_string()),
                    TokenKind::Common => Some("common".to_string()),
                    TokenKind::Comptime => Some("comptime".to_string()),
                    TokenKind::Newtype => Some("newtype".to_string()),
                    TokenKind::Bitfield => Some("bitfield".to_string()),
                    TokenKind::Extend => Some("extend".to_string()),
                    TokenKind::Asm => Some("asm".to_string()),
                    TokenKind::OutErr => Some("out_err".to_string()),
                    // `spawn` is a soft keyword (actor spawn expr); it must still
                    // work as a named-arg label, e.g. R(spawn: X.Rejected("..")).
                    TokenKind::Spawn => Some("spawn".to_string()),
                    TokenKind::Admit => Some("admit".to_string()),
                    TokenKind::Assume => Some("assume".to_string()),
                    _ => None,
                }
            };
            if let Some(id_clone) = maybe_name {
                // Peek ahead for '=' or ':' without consuming the stream
                let next = self.peek_next();
                if next.kind == TokenKind::Assign {
                    name = Some(id_clone);
                    self.advance(); // consume identifier/keyword
                    self.expect(&TokenKind::Assign)?; // consume '='
                } else if next.kind == TokenKind::Colon {
                    // Support colon syntax: name: value
                    name = Some(id_clone);
                    self.advance(); // consume identifier/keyword
                    self.expect(&TokenKind::Colon)?; // consume ':'
                }
                // else leave current untouched; pending_tokens already holds the peeked token
            }

            self.call_arg_depth += 1;
            self.ho_arg_depth += usize::from(args_are_higher_order);
            let parsed_value = self.parse_expression();
            self.ho_arg_depth -= usize::from(args_are_higher_order);
            self.call_arg_depth -= 1;
            let mut value = parsed_value?;

            // Check for spread operator: args...
            // This enables spreading variadic parameters in function calls
            // Example: wrapper(args...) where args is a variadic parameter
            if self.check(&TokenKind::Ellipsis) {
                self.advance(); // consume ...
                value = Expr::Spread(Box::new(value));
            }

            if is_struct_spread {
                value = Expr::StructSpread(Box::new(value));
            }

            // Create span from start to current position
            let arg_end = self.previous.span;
            let arg_span = Span::new(arg_start.start, arg_end.end, arg_start.line, arg_start.column);

            // Check for call-site label keyword after value (e.g., `src to,`)
            let label = if self.check(&TokenKind::To) {
                self.advance();
                Some("to".to_string())
            } else if self.check(&TokenKind::From) {
                self.advance();
                Some("from".to_string())
            } else if self.check(&TokenKind::By) {
                self.advance();
                Some("by".to_string())
            } else if self.check(&TokenKind::Into) {
                self.advance();
                Some("into".to_string())
            } else if self.check(&TokenKind::Onto) {
                self.advance();
                Some("onto".to_string())
            } else if self.check(&TokenKind::With) {
                self.advance();
                Some("with".to_string())
            } else {
                None
            };

            args.push(Argument {
                name,
                value,
                span: arg_span,
                label,
            });

            // Skip newlines, indent, dedent, and doc comments after argument (for multi-line argument lists)
            // DocComment tokens may appear from desugared code (e.g., "DESUGARED: field: nil")
            while self.check(&TokenKind::Newline)
                || self.check(&TokenKind::Indent)
                || self.check(&TokenKind::Dedent)
                || matches!(&self.current.kind, TokenKind::DocComment(_))
            {
                self.advance();
            }

            if !self.check(&TokenKind::RParen) {
                // Check if we found another identifier (possibly starting a named argument)
                // This catches: func(a: 1 b: 2) where comma is missing
                let is_likely_named_arg = matches!(
                    &self.current.kind,
                    TokenKind::Identifier { .. }
                        | TokenKind::Type
                        | TokenKind::Default
                        | TokenKind::Result
                        | TokenKind::From
                        | TokenKind::To
                        | TokenKind::In
                        | TokenKind::Is
                        | TokenKind::As
                        | TokenKind::Match
                        | TokenKind::Use
                        | TokenKind::Alias
                        | TokenKind::Bounds
                        | TokenKind::By
                        | TokenKind::Into
                        | TokenKind::Onto
                        | TokenKind::With
                        | TokenKind::Loop
                        | TokenKind::Unit
                        | TokenKind::Sync
                        | TokenKind::Async
                        | TokenKind::Kernel
                        | TokenKind::Val
                        | TokenKind::Literal
                        | TokenKind::Repr
                        | TokenKind::Extern
                        | TokenKind::Static
                        | TokenKind::Const
                        | TokenKind::Shared
                        | TokenKind::Dyn
                        | TokenKind::Macro
                        | TokenKind::Mixin
                        | TokenKind::Actor
                        | TokenKind::Ghost
                        | TokenKind::Gen
                        | TokenKind::Impl
                        | TokenKind::Gpu
                        | TokenKind::Vec
                        | TokenKind::Context
                        | TokenKind::Feature
                        | TokenKind::Scenario
                        | TokenKind::Given
                        | TokenKind::When
                        | TokenKind::Then
                        | TokenKind::On
                        | TokenKind::Bind
                        | TokenKind::New
                        | TokenKind::Old
                        | TokenKind::Out
                        | TokenKind::Var
                        // Soft keywords accepted as named-arg labels above must
                        // also be recognised here, or a missing comma before one
                        // of them reports a confusing generic error instead of
                        // "expected comma before argument '<name>'".
                        | TokenKind::Examples
                        | TokenKind::AndThen
                        | TokenKind::Auto
                        | TokenKind::Grid
                        | TokenKind::Outline
                        | TokenKind::Class
                        | TokenKind::Lazy
                        | TokenKind::Skip
                        | TokenKind::Move
                        | TokenKind::Exists
                        | TokenKind::Flat
                        | TokenKind::Slice
                        | TokenKind::Common
                        | TokenKind::Comptime
                        | TokenKind::Newtype
                        | TokenKind::Bitfield
                        | TokenKind::Extend
                        | TokenKind::Asm
                        | TokenKind::OutErr
                        | TokenKind::Spawn
                        | TokenKind::Admit
                        | TokenKind::Assume
                );

                if is_likely_named_arg {
                    // Peek ahead to see if there's a colon or equals after this identifier
                    let next = self.pending_tokens.front().cloned().unwrap_or_else(|| {
                        let tok = self.lexer.next_token();
                        self.pending_tokens.push_back(tok.clone());
                        tok
                    });

                    if matches!(next.kind, TokenKind::Colon | TokenKind::Assign) {
                        // This is definitely a missing comma before a named argument
                        return Err(ParseError::contextual_error_with_help(
                            "function arguments",
                            format!(
                                "expected comma before argument '{}', found identifier",
                                self.current.lexeme
                            ),
                            self.current.span,
                            Some(format!("Insert comma before '{}'", self.current.lexeme)),
                            "Missing comma between function arguments. Use: func(a: 1, b: 2)",
                        ));
                    }
                }

                self.expect_with_context(
                    &TokenKind::Comma,
                    "function arguments",
                    Some("Insert comma between arguments".to_string()),
                )?;
                // Skip newlines, indent, dedent after comma
                while self.check(&TokenKind::Newline)
                    || self.check(&TokenKind::Indent)
                    || self.check(&TokenKind::Dedent)
                {
                    self.advance();
                }
            }
        }

        self.expect(&TokenKind::RParen)?;
        Ok(args)
    }

    /// Parse macro invocation arguments: !(args) or !{args} or ![args]
    pub(crate) fn parse_macro_args(&mut self) -> Result<Vec<MacroArg>, ParseError> {
        // Macros can use (), {}, or [] for their arguments
        let (_open, close) = if self.check(&TokenKind::LParen) {
            (TokenKind::LParen, TokenKind::RParen)
        } else if self.check(&TokenKind::LBrace) {
            (TokenKind::LBrace, TokenKind::RBrace)
        } else if self.check(&TokenKind::LBracket) {
            (TokenKind::LBracket, TokenKind::RBracket)
        } else {
            return Err(ParseError::unexpected_token(
                "'(', '{', or '['",
                format!("{:?}", self.current.kind),
                self.current.span,
            ));
        };

        self.advance(); // consume opening delimiter
        let mut args = Vec::new();

        while !self.check(&close) {
            // Try to parse as expression
            let expr = self.parse_expression()?;
            args.push(MacroArg::Expr(expr));

            if !self.check(&close) {
                // Allow comma or semicolon as separator
                if self.check(&TokenKind::Comma) || self.check(&TokenKind::Semicolon) {
                    self.advance();
                }
            }
        }

        self.expect(&close)?;
        Ok(args)
    }

    /// Parse comprehension clause: `for pattern in iterable [if condition]`
    /// Returns (pattern, iterable, condition)
    pub(super) fn parse_comprehension_clause(&mut self) -> Result<(Pattern, Expr, Option<Box<Expr>>), ParseError> {
        let pattern = self.parse_pattern()?;
        self.expect(&TokenKind::In)?;
        // Use parse_pipe() instead of parse_expression() to avoid consuming
        // the comprehension's `if` filter as a postfix ternary operator.
        let iterable = self.parse_pipe()?;
        let condition = if self.check(&TokenKind::If) {
            self.advance();
            Some(Box::new(self.parse_expression()?))
        } else {
            None
        };
        Ok((pattern, iterable, condition))
    }

    /// Parse lambda body (params, colon, expression or block) with given move mode
    pub(super) fn parse_lambda_body(&mut self, move_mode: MoveMode) -> Result<Expr, ParseError> {
        let (params, capture_all) = self.parse_lambda_params()?;
        // Enable forced indentation BEFORE consuming colon, so the newline after colon is preserved
        // This handles lambda expressions inside function call arguments where newlines would be suppressed
        self.lexer.enable_forced_indentation();
        self.expect(&TokenKind::Colon)?;

        // Check if body is an indented block or inline expression
        let body = if self.check(&TokenKind::Newline) {
            // Consume the newline
            self.advance();

            // Check if we have an indent (block body)
            if self.check(&TokenKind::Indent) {
                self.advance(); // consume Indent

                // Parse statements until dedent
                let mut statements = Vec::new();
                while !self.check(&TokenKind::Dedent) && !self.check(&TokenKind::Eof) {
                    // Skip newlines between statements
                    while self.check(&TokenKind::Newline) {
                        self.advance();
                    }

                    if self.check(&TokenKind::Dedent) || self.check(&TokenKind::Eof) {
                        break;
                    }

                    // Stop at closing brackets or comma when the lambda body is inside a call/collection.
                    // Example: items.filter(\d:\n    not done.contains(d)).len()
                    // The `)` or `,` that closes .filter(...) or a struct field terminates the lambda body.
                    if matches!(
                        self.current.kind,
                        TokenKind::RParen | TokenKind::RBracket | TokenKind::RBrace
                    ) || (!statements.is_empty() && self.check(&TokenKind::Comma))
                    {
                        break;
                    }

                    let stmt = self.parse_item()?;
                    statements.push(stmt);

                    // Skip trailing newlines
                    while self.check(&TokenKind::Newline) {
                        self.advance();
                    }
                }

                // Consume dedent if present.
                // If we broke at a closing bracket/comma, the dedent may come
                // later as the enclosing construct closes. Pop the lexer's indent stack to stay in sync.
                if self.check(&TokenKind::Dedent) {
                    self.advance();
                } else if matches!(
                    self.current.kind,
                    TokenKind::RParen | TokenKind::RBracket | TokenKind::RBrace
                ) || (!statements.is_empty() && self.check(&TokenKind::Comma))
                {
                    // Lambda body ended at a closing bracket or comma without a Dedent.
                    // Pop the indent stack to keep it in sync.
                    self.lexer.pop_indent();
                }

                // Disable forced indentation after lambda body
                self.lexer.disable_forced_indentation();

                Expr::DoBlock(statements)
            } else {
                // Disable forced indentation - not a block
                self.lexer.disable_forced_indentation();

                // Just a newline, parse next expression
                self.parse_expression()?
            }
        } else if self.check(&TokenKind::LBrace) && self.peek_brace_is_lambda_block() {
            // Brace-delimited block body: \x: { var acc = ...; for item in data: ... }
            // Enable forced indentation BEFORE consuming { so the lexer generates
            // proper Newline/Indent/Dedent tokens inside the brace block.
            // bracket_depth is already at inside-brace level (lexer incremented when scanning {).
            self.lexer.enable_forced_indentation();
            self.advance(); // consume { — next token from lexer has proper indentation
                            // Skip newlines/indents inside brace block
            while matches!(
                self.current.kind,
                TokenKind::Newline | TokenKind::Indent | TokenKind::Dedent
            ) {
                self.advance();
            }
            let mut statements = Vec::new();
            while !self.check(&TokenKind::RBrace) && !self.check(&TokenKind::Eof) {
                while matches!(
                    self.current.kind,
                    TokenKind::Newline | TokenKind::Indent | TokenKind::Dedent
                ) {
                    self.advance();
                }
                if self.check(&TokenKind::RBrace) || self.check(&TokenKind::Eof) {
                    break;
                }
                let stmt = self.parse_item()?;
                statements.push(stmt);
                while matches!(
                    self.current.kind,
                    TokenKind::Newline | TokenKind::Indent | TokenKind::Dedent
                ) {
                    self.advance();
                }
            }
            // Disable inner forced indentation before consuming }
            self.lexer.disable_forced_indentation();
            self.expect(&TokenKind::RBrace)?;
            // Disable outer forced indentation (from before the colon at line 648)
            self.lexer.disable_forced_indentation();
            Expr::DoBlock(statements)
        } else {
            // Inline expression (body starts on the same line as the colon, e.g.
            // `\row: row == 1 and\n    row == 2`). Forced indentation was enabled
            // above only so a genuine block body gets real Indent/Dedent tokens;
            // an inline expression that merely *continues* onto later lines (a
            // trailing binary operator such as `and`/`or`) is not a block and
            // must NOT see Indent/Dedent tokens for its continuation lines --
            // normal bracket-depth newline suppression already keeps it on one
            // logical line. Disabling forced indentation must happen BEFORE
            // parsing, not after: parse_expression() itself consumes the
            // continuation lines, so disabling afterward is too late and the
            // lexer emits an Indent/Dedent pair mid-expression, which
            // parse_expression() cannot consume, surfacing as "Unexpected
            // token: expected expression, found Dedent" at the caller's
            // closing bracket. See doc/08_tracking/bug/
            // backslash_lambda_multiline_inline_body_dedent_2026-08-28.md
            self.lexer.disable_forced_indentation();
            let expr = self.parse_expression()?;
            expr
        };

        Ok(Expr::Lambda {
            params,
            body: Box::new(body),
            move_mode,
            capture_all,
            return_type: None,
        })
    }
}
