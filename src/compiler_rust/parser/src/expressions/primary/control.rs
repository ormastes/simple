use crate::ast::{Block, Expr, MatchArm, Node, PointerKind};
use crate::error::ParseError;
use crate::parser_impl::core::Parser;
use crate::token::TokenKind;

impl<'a> Parser<'a> {
    pub(super) fn parse_primary_control(&mut self) -> Result<Expr, ParseError> {
        match &self.current.kind {
            TokenKind::Old => self.parse_contract_old(),
            TokenKind::Forall => self.parse_forall(),
            TokenKind::Exists => self.parse_exists(),
            TokenKind::If | TokenKind::Elif => {
                self.advance();
                self.parse_if_expr()
            }
            TokenKind::Match => self.parse_match_expr(),
            TokenKind::Spawn => self.parse_spawn_expr(),
            TokenKind::Go => self.parse_go_expr(),
            TokenKind::New => self.parse_new_expr(),
            TokenKind::Dollar => self.parse_dollar_identifier(),
            _ => Err(ParseError::unexpected_token(
                "control expression",
                format!("{:?}", self.current.kind),
                self.current.span,
            )),
        }
    }

    fn parse_contract_old(&mut self) -> Result<Expr, ParseError> {
        self.advance();
        self.expect(&TokenKind::LParen)?;
        let expr = self.parse_expression()?;
        self.expect(&TokenKind::RParen)?;
        Ok(Expr::ContractOld(Box::new(expr)))
    }

    /// Parse universal quantifier: forall x in range: predicate (VER-030)
    fn parse_forall(&mut self) -> Result<Expr, ParseError> {
        self.advance(); // consume 'forall'

        // Parse pattern (variable binding)
        let pattern = self.parse_pattern()?;

        // Expect 'in'
        self.expect(&TokenKind::In)?;

        // Parse range expression
        let range = Box::new(self.parse_expression()?);

        // Expect colon
        self.expect(&TokenKind::Colon)?;

        // Parse predicate
        let predicate = Box::new(self.parse_expression()?);

        Ok(Expr::Forall {
            pattern,
            range,
            predicate,
        })
    }

    /// Parse existential quantifier: exists x in range: predicate (VER-030)
    fn parse_exists(&mut self) -> Result<Expr, ParseError> {
        self.advance(); // consume 'exists'

        // Parse pattern (variable binding)
        let pattern = self.parse_pattern()?;

        // Expect 'in'
        self.expect(&TokenKind::In)?;

        // Parse range expression
        let range = Box::new(self.parse_expression()?);

        // Expect colon
        self.expect(&TokenKind::Colon)?;

        // Parse predicate
        let predicate = Box::new(self.parse_expression()?);

        Ok(Expr::Exists {
            pattern,
            range,
            predicate,
        })
    }

    fn parse_match_expr(&mut self) -> Result<Expr, ParseError> {
        self.advance();
        let subject = self.parse_expression()?;
        // Enable forced indentation BEFORE consuming colon, so the newline after colon is preserved
        // This handles match expressions inside lambdas/parens where newlines would be suppressed
        self.lexer.enable_forced_indentation();
        self.expect(&TokenKind::Colon)?;
        if self.check(&TokenKind::Newline) {
            self.advance();
            self.expect(&TokenKind::Indent)?;
            let mut arms = Vec::new();
            // `=>` inside an arm list is the arm separator, not a TypeScript
            // arrow function -- see is_spurious_match_arm_fat_arrow.
            self.match_arm_depth += 1;
            while !self.check(&TokenKind::Dedent) && !self.is_at_end() {
                while self.check(&TokenKind::Newline) {
                    self.advance();
                }
                if self.check(&TokenKind::Dedent) {
                    break;
                }
                // A `match` used as a VALUE ends at the ENCLOSING list's
                // closer, which shares the last arm's line so no Dedent has
                // been flushed yet. Leave the closer for the enclosing parser
                // and resync the lexer's indent stack, since the Indent this
                // loop consumed will never get its matching Dedent.
                if self.at_enclosing_list_terminator() {
                    self.lexer.pop_indent();
                    break;
                }
                let arm = match self.parse_match_arm_expr() {
                    Ok(arm) => arm,
                    Err(e) => {
                        self.match_arm_depth -= 1;
                        return Err(e);
                    }
                };
                arms.push(arm);
                // `,` after an arm BODY separates arms (`0 => 10, 1 => 20`) or
                // trails the last one; the multi-pattern comma (`case 1, 2:`)
                // was already consumed by parse_pattern. See
                // consume_match_arm_separator_comma in
                // stmt_parsing/control_flow.rs. Inside an enclosing bracket
                // list the comma is that list's separator instead, and is
                // left unconsumed.
                if !self.consume_match_arm_separator_comma() {
                    self.lexer.pop_indent();
                    break;
                }
            }
            self.match_arm_depth -= 1;
            if self.check(&TokenKind::Dedent) {
                self.advance();
            }
            // Disable forced indentation after match body
            self.lexer.disable_forced_indentation();
            Ok(Expr::Match {
                subject: Box::new(subject),
                arms,
            })
        } else {
            // Inline match expression: `match self: case X: expr; case Y: expr`
            self.lexer.disable_forced_indentation();
            let mut arms = Vec::new();
            self.match_arm_depth += 1;
            loop {
                if self.check(&TokenKind::Case) || self.check(&TokenKind::Pipe) {
                    let arm = match self.parse_match_arm_expr() {
                        Ok(arm) => arm,
                        Err(e) => {
                            self.match_arm_depth -= 1;
                            return Err(e);
                        }
                    };
                    arms.push(arm);
                } else {
                    break;
                }
                // Consume semicolons between inline arms
                if self.check(&TokenKind::Semicolon) {
                    self.advance();
                } else {
                    break;
                }
            }
            self.match_arm_depth -= 1;
            Ok(Expr::Match {
                subject: Box::new(subject),
                arms,
            })
        }
    }

    fn parse_spawn_expr(&mut self) -> Result<Expr, ParseError> {
        self.advance();
        let expr = self.parse_expression()?;
        Ok(Expr::Spawn(Box::new(expr)))
    }

    fn parse_go_expr(&mut self) -> Result<Expr, ParseError> {
        self.advance(); // consume 'go'

        // Parse arguments: go(x, y) or go() or go
        let args = if self.check(&TokenKind::LParen) {
            self.advance(); // consume '('

            if self.check(&TokenKind::RParen) {
                // Empty parens: go() \ *: - capture all form
                self.advance();
                Vec::new()
            } else {
                // Parse argument expressions: go(x, y) \a, b: or go(x, y) \ *:
                let mut args = Vec::new();
                loop {
                    args.push(self.parse_expression()?);
                    if self.check(&TokenKind::Comma) {
                        self.advance();
                    } else {
                        break;
                    }
                }
                self.expect(&TokenKind::RParen)?;
                args
            }
        } else if self.check(&TokenKind::Backslash) {
            // Shorthand: go \ *: means capture all
            Vec::new()
        } else {
            return Err(ParseError::unexpected_token(
                "( or \\ after go",
                format!("{:?}", self.current.kind),
                self.current.span,
            ));
        };

        // Parse backslash
        self.expect(&TokenKind::Backslash)?;

        // Parse parameters or * for capture-all
        let mut params = Vec::new();
        if self.check(&TokenKind::Star) {
            // \ *: means capture all immutables
            self.advance();
        } else if !self.check(&TokenKind::Colon) {
            // Parse parameter list: \a, b, c:
            loop {
                params.push(self.expect_identifier()?);
                if self.check(&TokenKind::Comma) {
                    self.advance();
                } else {
                    break;
                }
            }
        }
        // else: empty \: also means capture all (no * needed)

        // Parse colon
        self.expect(&TokenKind::Colon)?;

        // Parse body expression
        let body = Box::new(self.parse_expression()?);

        Ok(Expr::Go { args, params, body })
    }

    fn parse_new_expr(&mut self) -> Result<Expr, ParseError> {
        self.advance();

        // Three forms:
        //   new expr           — default allocator (Shared)
        //   new() expr         — type pool (Unique)
        //   new(alloc) expr    — explicit allocator (Handle, alloc expr ignored in Phase 1)
        let bare = !matches!(
            self.current.kind,
            TokenKind::LParen | TokenKind::Ampersand | TokenKind::Star | TokenKind::Minus | TokenKind::Plus
        );
        let kind = match &self.current.kind {
            TokenKind::LParen => {
                self.advance();
                let paren_sigil = match self.current.kind {
                    TokenKind::Ampersand => Some(PointerKind::Unique),
                    TokenKind::Star => Some(PointerKind::Shared),
                    TokenKind::Minus => Some(PointerKind::Weak),
                    TokenKind::Plus => Some(PointerKind::Handle),
                    _ => None,
                };
                if matches!(self.current.kind, TokenKind::RParen) {
                    // new() — type pool form
                    self.advance();
                    PointerKind::Unique
                } else if let (Some(kind), TokenKind::RParen) = (paren_sigil, &self.peek_next().kind) {
                    // new(&) / new(*) / new(-) / new(+) — canonical memory.md
                    // spelling; `new& X` etc. below are sugar for the same kind.
                    self.advance();
                    self.advance();
                    kind
                } else {
                    // new(alloc_expr) — explicit allocator form
                    // Parse and discard the allocator expression (Phase 1 stub)
                    let _alloc_expr = self.parse_expression()?;
                    self.expect(&TokenKind::RParen)?;
                    PointerKind::Handle
                }
            }
            TokenKind::Ampersand => {
                self.advance();
                PointerKind::Unique
            }
            TokenKind::Star => {
                self.advance();
                PointerKind::Shared
            }
            TokenKind::Minus => {
                self.advance();
                PointerKind::Weak
            }
            TokenKind::Plus => {
                self.advance();
                PointerKind::Handle
            }
            _ => PointerKind::Shared, // default: new expr
        };
        let explicit_sigil = !(kind == PointerKind::Shared && bare);
        let expr = self.parse_postfix()?;
        Ok(Expr::New {
            kind,
            expr: Box::new(expr),
            explicit_sigil,
        })
    }

    fn parse_dollar_identifier(&mut self) -> Result<Expr, ParseError> {
        self.advance();
        let name = self.expect_identifier()?;
        Ok(Expr::Identifier(format!("${}", name)))
    }

    fn parse_match_arm_expr(&mut self) -> Result<MatchArm, ParseError> {
        let enclosing_column = self.match_arm_column.replace(self.current.span.column);
        let result = self.in_name_scope(Self::parse_match_arm_expr_body);
        self.match_arm_column = enclosing_column;
        result
    }

    fn parse_match_arm_expr_body(&mut self) -> Result<MatchArm, ParseError> {
        use crate::token::Span;
        let start_span = self.current.span;

        // Support both syntaxes:
        // - `case pattern:` or `case pattern ->`  (traditional)
        // - `| pattern ->`  (Erlang-style, preferred)
        let is_pipe_syntax = self.check(&TokenKind::Pipe);
        if is_pipe_syntax {
            self.advance(); // consume `|`
        } else if self.check(&TokenKind::Case) {
            self.advance();
        }

        // Reset pattern indent count before parsing pattern, matching
        // `parse_match_arm_body` so multi-line or-patterns inside expression
        // matches (`return match e:`, `val x = match e:`) reconcile their
        // continuation DEDENT instead of closing the enclosing match early.
        self.pattern_indent_count = 0;
        let pattern = self.parse_pattern()?;
        let pattern_indents = self.pattern_indent_count;
        self.pattern_indent_count = 0;
        let guard = if self.check(&TokenKind::If) {
            self.advance();
            // Traditional case-colon guards retain their functional-update
            // grammar. Only pipe arms require an unparenthesized arrow delimiter.
            let enclosing_depth = self.match_guard_arrow_depth;
            if is_pipe_syntax {
                self.match_guard_arrow_depth = Some(self.parse_recursion_depth + 1);
            }
            let result = self.parse_expression();
            self.match_guard_arrow_depth = enclosing_depth;
            Some(result?)
        } else {
            None
        };

        // For `| pattern ->` syntax, only accept `->`
        // For `case pattern:` syntax, accept `->`, `=>`, or `:`
        let valid_separator = if is_pipe_syntax {
            self.check(&TokenKind::Arrow)
        } else {
            self.check(&TokenKind::Arrow) || self.check(&TokenKind::FatArrow) || self.check(&TokenKind::Colon)
        };

        if !valid_separator {
            let expected = if is_pipe_syntax { "->" } else { "-> or => or :" };
            return Err(ParseError::unexpected_token(
                expected,
                format!("{:?}", self.current.kind),
                self.current.span,
            ));
        }
        self.deferred_dedent_count += pattern_indents;
        self.advance();
        let body = if self.check(&TokenKind::Newline) {
            self.parse_condition_block_allowing_empty(true)?
        } else if self.check(&TokenKind::Return) || self.check(&TokenKind::Break) || self.check(&TokenKind::Continue) {
            // Allow return/break/continue as match arm bodies (diverging arms)
            let stmt = self.parse_item()?;
            let block = Block {
                span: self.previous.span,
                statements: vec![stmt],
            };
            self.reconcile_inline_body_deferred_dedents();
            block
        } else {
            let expr = self.parse_expression()?;
            let block = Block {
                span: self.previous.span,
                statements: vec![Node::Expression(expr)],
            };
            self.reconcile_inline_body_deferred_dedents();
            block
        };
        Ok(MatchArm {
            span: Span::new(
                start_span.start,
                self.previous.span.end,
                start_span.line,
                start_span.column,
            ),
            pattern,
            guard,
            body,
        })
    }
}
