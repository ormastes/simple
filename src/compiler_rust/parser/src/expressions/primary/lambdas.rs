use crate::ast::{Expr, MoveMode};
use crate::error::ParseError;
use crate::parser_impl::core::Parser;
use crate::token::TokenKind;

impl<'a> Parser<'a> {
    pub(super) fn parse_primary_lambda(&mut self) -> Result<Expr, ParseError> {
        self.in_name_scope(Self::parse_primary_lambda_inner)
    }

    fn parse_primary_lambda_inner(&mut self) -> Result<Expr, ParseError> {
        match &self.current.kind {
            TokenKind::Backslash => {
                // Lambda: \x: expr or \x, y: expr or \: expr
                self.advance();
                self.parse_lambda_body(MoveMode::Copy)
            }
            TokenKind::Fn => {
                // Lambda: fn(): expr or fn(x, y): expr or fn(p: text) -> i64: expr
                // Supports optional type annotations on params and optional return type
                self.advance();
                self.expect(&TokenKind::LParen)?;
                // Parse parameters with optional type annotations
                let params = if self.check(&TokenKind::RParen) {
                    vec![]
                } else {
                    let mut params = Vec::new();
                    loop {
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
                        // Optional type annotation: name: Type
                        let ty = if self.check(&TokenKind::Colon) {
                            self.advance();
                            Some(self.parse_type()?)
                        } else {
                            None
                        };
                        let default = self.parse_lambda_param_default(false)?;
                        params.push(crate::ast::LambdaParam { name, ty, default });
                        if !self.check(&TokenKind::Comma) {
                            break;
                        }
                        self.advance(); // consume comma
                    }
                    params
                };
                self.expect(&TokenKind::RParen)?;
                self.skip_is_name |= params.iter().any(|p| p.name == "skip");
                // Optional return type annotation: fn() -> Type: expr
                let explicit_ret_ty = if self.check(&TokenKind::Arrow) {
                    self.advance();
                    Some(self.parse_type()?)
                } else {
                    None
                };
                // Enable forced indentation BEFORE consuming colon, so the newline after colon is preserved
                // This handles lambda expressions inside function call arguments where newlines would be suppressed
                self.lexer.enable_forced_indentation();
                self.expect(&TokenKind::Colon)?;

                // Parse body - can be inline expression or indented block
                let body = if self.check(&TokenKind::Newline) {
                    self.advance(); // consume newline

                    if self.check(&TokenKind::Indent) {
                        // Block body
                        self.advance(); // consume Indent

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

                        // A closer on the last body line has not emitted a
                        // Dedent. Release only this lambda's consumed Indent,
                        // leaving the closer for its enclosing list parser.
                        // Match parse_lambda_body's backslash-lambda cleanup.
                        if self.check(&TokenKind::Dedent) {
                            self.advance();
                        } else if matches!(
                            self.current.kind,
                            TokenKind::RParen | TokenKind::RBracket | TokenKind::RBrace
                        ) || (!statements.is_empty() && self.check(&TokenKind::Comma))
                        {
                            self.lexer.pop_indent();
                        }

                        // Disable forced indentation after lambda body
                        self.lexer.disable_forced_indentation();

                        Expr::DoBlock(statements)
                    } else {
                        // Disable forced indentation - not a block
                        self.lexer.disable_forced_indentation();

                        // Single expression after newline
                        self.parse_expression()?
                    }
                } else {
                    // Inline expression continuing onto later lines (e.g. a
                    // trailing `and`/`or`) must not see forced Indent/Dedent
                    // tokens for its continuation -- disable BEFORE parsing,
                    // not after. See the matching fix + comment in
                    // parse_lambda_body (expressions/helpers.rs) and
                    // doc/08_tracking/bug/
                    // backslash_lambda_multiline_inline_body_dedent_2026-08-28.md
                    self.lexer.disable_forced_indentation();
                    let expr = self.parse_expression()?;
                    expr
                };

                Ok(Expr::Lambda {
                    params,
                    body: Box::new(body),
                    move_mode: MoveMode::Copy,
                    capture_all: false,
                    return_type: explicit_ret_ty.map(Box::new),
                })
            }
            TokenKind::Pipe => {
                // Lambda: |x| body or |x, y| body (Ruby/Rust style)
                // Also supports brace block: |x| { stmt; stmt; expr }
                self.advance();
                let params = self.parse_pipe_lambda_params()?;
                self.expect(&TokenKind::Pipe)?;

                // Check for brace-delimited block body: |x| { ... }
                let body = if self.check(&TokenKind::LBrace) && self.peek_brace_is_lambda_block() {
                    self.advance(); // consume {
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
                    self.expect(&TokenKind::RBrace)?;
                    Expr::DoBlock(statements)
                } else {
                    self.parse_expression()?
                };

                Ok(Expr::Lambda {
                    params,
                    body: Box::new(body),
                    move_mode: MoveMode::Copy,
                    capture_all: false, // Pipe syntax doesn't support capture-all
                    return_type: None,
                })
            }
            TokenKind::Move => {
                // Move closure: move \x: expr
                self.advance();
                if !self.check(&TokenKind::Backslash) {
                    return Err(ParseError::unexpected_token(
                        "'\\'",
                        format!("{:?}", self.current.kind),
                        self.current.span,
                    ));
                }
                self.advance();
                self.parse_lambda_body(MoveMode::Move)
            }
            _ => Err(ParseError::unexpected_token(
                "lambda",
                format!("{:?}", self.current.kind),
                self.current.span,
            )),
        }
    }
}
