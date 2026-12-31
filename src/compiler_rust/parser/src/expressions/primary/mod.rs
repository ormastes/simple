use crate::ast::*;
use crate::error::ParseError;
use crate::parser_impl::core::Parser;
use crate::token::TokenKind;

mod collections;
mod control;
mod i18n;
mod identifiers;
mod lambdas;
mod literals;
mod math;

impl<'a> Parser<'a> {
    pub(crate) fn unsafe_block_header_is_valid(&mut self) -> bool {
        if !self.peek_is(&TokenKind::LParen) {
            return false;
        }
        let mut offset = 2usize;
        if self.peek_nth(offset).kind == TokenKind::RParen {
            return self.peek_nth(offset + 1).kind == TokenKind::Colon;
        }
        loop {
            let argument = match self.peek_nth(offset).kind {
                TokenKind::Identifier { name, .. } if name == "reason" || name == "capabilities" => name,
                _ => return false,
            };
            offset += 1;
            if self.peek_nth(offset).kind != TokenKind::Colon {
                return false;
            }
            offset += 1;
            if argument == "reason" {
                if !matches!(
                    self.peek_nth(offset).kind,
                    TokenKind::String(_) | TokenKind::FString(_) | TokenKind::RawString(_)
                ) {
                    return false;
                }
                offset += 1;
            } else {
                if self.peek_nth(offset).kind != TokenKind::LBracket {
                    return false;
                }
                offset += 1;
                if self.peek_nth(offset).kind != TokenKind::RBracket {
                    loop {
                        if !matches!(self.peek_nth(offset).kind, TokenKind::Identifier { .. }) {
                            return false;
                        }
                        offset += 1;
                        if self.peek_nth(offset).kind == TokenKind::RBracket {
                            break;
                        }
                        if self.peek_nth(offset).kind != TokenKind::Comma {
                            return false;
                        }
                        offset += 1;
                        if self.peek_nth(offset).kind == TokenKind::RBracket {
                            break;
                        }
                    }
                }
                offset += 1;
            }
            if self.peek_nth(offset).kind == TokenKind::RParen {
                return self.peek_nth(offset + 1).kind == TokenKind::Colon;
            }
            if self.peek_nth(offset).kind != TokenKind::Comma {
                return false;
            }
            offset += 1;
            if self.peek_nth(offset).kind == TokenKind::RParen {
                return self.peek_nth(offset + 1).kind == TokenKind::Colon;
            }
        }
    }

    /// Expression-position `unsafe(...)` / `danger(...)` block, e.g.
    /// `val v = unsafe(capabilities: [ffi]):`.
    ///
    /// Deliberately does NOT accept the bare `unsafe:` form here. A bare
    /// `unsafe:` block is a STATEMENT (parser_impl/core.rs), and accepting it
    /// in expression position makes any ordinary variable named `unsafe`
    /// swallow the enclosing block header's colon:
    /// `for e in unsafe:` / `while unsafe:` / `if unsafe:` then fail with
    /// "expected Colon, found If". See
    /// doc/08_tracking/bug/seed_redeploy_breaks_test_runner_accessor_rewrite_parse_2026-08-25.md
    pub(crate) fn parse_unsafe_block_primary(&mut self) -> Result<Expr, ParseError> {
        self.advance();
        self.expect(&TokenKind::LParen)?;
        let mut depth = 1usize;
        let mut capabilities = Vec::new();
        let mut capability_key_seen = false;
        let mut in_capability_list = false;
        while depth > 0 {
            match &self.current.kind {
                TokenKind::LParen => depth += 1,
                TokenKind::RParen => depth -= 1,
                TokenKind::LBracket if capability_key_seen => {
                    in_capability_list = true;
                }
                TokenKind::RBracket if in_capability_list => {
                    in_capability_list = false;
                    capability_key_seen = false;
                }
                TokenKind::Identifier { name, .. } if in_capability_list => {
                    capabilities.push(name.clone());
                }
                TokenKind::Identifier { name, .. } if depth == 1 && name == "capabilities" => {
                    capability_key_seen = true;
                }
                TokenKind::Eof => {
                    return Err(ParseError::unexpected_token(
                        "')' in unsafe block header",
                        "end of file",
                        self.current.span,
                    ));
                }
                _ => {}
            }
            self.advance();
        }
        self.expect(&TokenKind::Colon)?;
        // The body may be an indented block OR a one-line inline body
        // (`unsafe(capabilities: [ffi, raw_ptr]): rt_volatile_read_u64(addr)`),
        // which is the documented compact shape used across
        // `src/os/kernel/boot/mmio_hardware.spl`. `parse_block` accepts only the
        // indented form and failed the inline one with "expected Newline, found
        // Identifier"; `parse_inline_or_block` handles both and is a no-op
        // difference for the indented form.
        self.parse_inline_or_block()
            .map(|block| Expr::UnsafeBlock(block.statements, capabilities))
    }

    fn match_followed_by_adjacent_index(&mut self) -> bool {
        let next = self.peek_next();
        matches!(next.kind, TokenKind::LBracket) && next.span.start == self.current.span.end
    }

    pub(crate) fn parse_primary(&mut self) -> Result<Expr, ParseError> {
        match &self.current.kind.clone() {
            // Ellipsis as expression placeholder: `...` is equivalent to pass/unit ()
            // Used in specs and stubs: `fn foo(): ...`
            TokenKind::Ellipsis => {
                self.advance();
                Ok(Expr::Tuple(vec![]))
            }
            // Placeholder syntax: _ in expressions (for placeholder lambdas like nums.map(_ * 2))
            // The _ is parsed as an identifier and later transformed in argument parsing
            TokenKind::Underscore => {
                self.advance();
                Ok(Expr::Identifier("_".to_string()))
            }
            TokenKind::Integer(_)
            | TokenKind::TypedInteger(_, _)
            | TokenKind::Float(_)
            | TokenKind::TypedFloat(_, _)
            | TokenKind::String(_)
            | TokenKind::RawString(_)
            | TokenKind::CharLit(_)
            | TokenKind::TypedString(_, _)
            | TokenKind::TypedRawString(_, _)
            | TokenKind::FString(_)
            | TokenKind::Bool(_)
            | TokenKind::Nil
            | TokenKind::Symbol(_)
            | TokenKind::Atom(_)
            | TokenKind::CustomBlock { .. } => self.parse_primary_literal(),
            TokenKind::SetLitStart => self.parse_set_literal(),
            TokenKind::I18nString { .. } | TokenKind::I18nFString { .. } => self.parse_i18n_literal(),
            // pass_do_nothing / pass_dn / pass_todo / todo in expression position → unit ()
            TokenKind::Identifier { name, .. }
                if name == "pass_dn" || name == "pass_do_nothing" || name == "pass_todo" || name == "todo" =>
            {
                self.advance();
                // Optional parenthesised rationale arguments.
                if self.check(&TokenKind::LParen) {
                    self.advance();
                    while !self.check(&TokenKind::RParen) && !self.check(&TokenKind::Eof) {
                        let _ = self.parse_expression();
                        if self.check(&TokenKind::Comma) {
                            self.advance();
                        } else {
                            break;
                        }
                    }
                    if self.check(&TokenKind::RParen) {
                        self.advance();
                    }
                }
                Ok(Expr::Tuple(vec![]))
            }
            TokenKind::Identifier { ref name, .. }
                if name == "tensor"
                    && matches!(self.peek_next().kind, TokenKind::Identifier { .. }) =>
            {
                self.parse_tensor_literal_from_ident()
            }
            TokenKind::Identifier { ref name, .. }
                if (name == "unsafe" || name == "danger") && self.unsafe_block_header_is_valid() =>
            {
                self.parse_unsafe_block_primary()
            }
            TokenKind::Result
            | TokenKind::Identifier { .. }
            | TokenKind::Self_
            | TokenKind::Super
            | TokenKind::Out
            | TokenKind::OutErr
            | TokenKind::Type
            | TokenKind::Feature
            | TokenKind::Scenario
            | TokenKind::Outline
            | TokenKind::Examples
            | TokenKind::Given
            | TokenKind::When
            | TokenKind::Then
            | TokenKind::AndThen
            | TokenKind::Context
            | TokenKind::Common
            | TokenKind::Vec
            | TokenKind::Gpu
            | TokenKind::Slice
            | TokenKind::Flat
            | TokenKind::Alias
            | TokenKind::Bounds
            | TokenKind::Default
            | TokenKind::Case
            | TokenKind::Invariant
            | TokenKind::From
            | TokenKind::To
            | TokenKind::Loop
            | TokenKind::Unit
            | TokenKind::Sync
            | TokenKind::Async
            | TokenKind::Kernel
            | TokenKind::Val
            | TokenKind::Literal
            | TokenKind::As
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
            | TokenKind::Exists
            | TokenKind::Me
            | TokenKind::Asm
            | TokenKind::Bitfield
            | TokenKind::Newtype
            | TokenKind::Extend
            | TokenKind::Comptime
            | TokenKind::Struct
            | TokenKind::Enum
            | TokenKind::Class
            | TokenKind::Trait
            | TokenKind::Xor
            | TokenKind::Or
            | TokenKind::And
            | TokenKind::Not
            | TokenKind::In
            | TokenKind::Is
            | TokenKind::Continue
            | TokenKind::Break
            | TokenKind::Return
            | TokenKind::Union
            // Additional keywords usable as identifiers in expression position
            | TokenKind::By
            | TokenKind::Onto
            | TokenKind::Mod
            | TokenKind::Where
            | TokenKind::Import
            | TokenKind::Auto
            | TokenKind::Requires
            | TokenKind::Export
            | TokenKind::Use
            | TokenKind::With
            | TokenKind::On
            | TokenKind::Into
            | TokenKind::Bind
            | TokenKind::Allow
            | TokenKind::Forbid
            | TokenKind::Unwrap
            | TokenKind::Lazy
            | TokenKind::Skip => self.parse_primary_identifier(),
            TokenKind::Backslash | TokenKind::Pipe => self.parse_primary_lambda(),
            // `move \x: ...` is a move-closure; a bare `move` is an identifier.
            TokenKind::Move if self.peek_is(&TokenKind::Backslash) => self.parse_primary_lambda(),
            TokenKind::Move => self.parse_primary_identifier(),
            // `admit`/`assume` are STATEMENT keywords, dispatched before any
            // expression is parsed, so reaching primary-expression position
            // means the source used them as a name. Bug: doc/08_tracking/bug/
            // admit_is_a_hard_keyword_unusable_as_identifier_2026-08-21.md
            TokenKind::Admit | TokenKind::Assume => self.parse_primary_identifier(),
            // fn(): lambda syntax (alias for \:) - only in expression context
            // Check if fn is IMMEDIATELY followed by ( (no identifier) to distinguish from function definitions
            // fn(): ... => lambda
            // fn name(): ... => function definition (not allowed in expression position)
            TokenKind::Fn => {
                // Peek at next token to see if it's immediately LParen
                let next = self.peek_next();

                if matches!(next.kind, TokenKind::LParen) {
                    // fn( could be lambda `fn(params): body` or call to variable named `fn`
                    // Disambiguate by scanning to matching ) and checking for : or ->
                    if self.peek_fn_is_lambda() {
                        self.parse_primary_lambda()
                    } else {
                        // Treat fn as identifier — postfix parser handles the (args) call
                        self.parse_primary_identifier()
                    }
                } else if matches!(next.kind, TokenKind::Identifier { .. }) {
                    // fn followed by identifier = function definition (not allowed in expression position)
                    Err(ParseError::unexpected_token(
                        "expression",
                        "fn (function definitions are not expressions - use fn(): for lambdas)",
                        self.current.span,
                    ))
                } else {
                    // fn used as variable name: {"fn": fn}, fn.call(), etc.
                    self.parse_primary_identifier()
                }
            }
            TokenKind::LParen | TokenKind::LBracket | TokenKind::LBrace => self.parse_primary_collection(),
            // Handle 'new' specially: if followed by a type (identifier, &, *, etc.), it's allocation
            // Otherwise, it's used as a variable name identifier
            TokenKind::New => {
                // Peek at next token
                let next = self.peek_next();

                // Check if next token indicates allocation context:
                //   new expr, new() expr, new(alloc) expr
                match next.kind {
                    TokenKind::Identifier { .. }
                    | TokenKind::Ampersand
                    | TokenKind::Star
                    | TokenKind::Plus
                    | TokenKind::Minus
                    | TokenKind::LParen => {
                        // Allocation: new Type(...), new() Type(...), new(alloc) Type(...)
                        self.parse_primary_control()
                    }
                    _ => {
                        // Identifier: used as variable name like 'is_new or new'
                        self.parse_primary_identifier()
                    }
                }
            }
            // Handle 'old' specially: if followed by (, it's contract old(x)
            // Otherwise, it's used as a variable name identifier
            TokenKind::Old => {
                let next = self.peek_next();

                if matches!(next.kind, TokenKind::LParen) {
                    // Contract: old(x)
                    self.parse_primary_control()
                } else {
                    // Identifier: used as variable name
                    self.parse_primary_identifier()
                }
            }
            // `match` can be used as a variable name (e.g., `var match = true; if match:`)
            // Treat as identifier when followed by `.`, `=`, `:`, `)`, `,`, boolean ops, comparisons,
            // `[` (indexing: match[0]), `(` (calling: match()), or other operators.
            // Only treat as match expression when followed by a subject expression (identifier, literal, etc.)
            TokenKind::Match if self.peek_is(&TokenKind::Dot)
                || self.peek_is(&TokenKind::Assign)
                || self.peek_is(&TokenKind::Colon)
                || self.peek_is(&TokenKind::RParen)
                || self.peek_is(&TokenKind::RBracket)
                || self.peek_is(&TokenKind::RBrace)
                || self.peek_is(&TokenKind::Comma)
                || self.peek_is(&TokenKind::And)
                || self.peek_is(&TokenKind::Or)
                || self.peek_is(&TokenKind::Eq)
                || self.peek_is(&TokenKind::NotEq)
                || self.peek_is(&TokenKind::Newline)
                || self.peek_is(&TokenKind::Eof)
                || self.match_followed_by_adjacent_index()
                || self.peek_is(&TokenKind::Semicolon)
                || self.peek_is(&TokenKind::Plus)
                || self.peek_is(&TokenKind::Minus)
                || self.peek_is(&TokenKind::Star)
                || self.peek_is(&TokenKind::Slash)
                || self.peek_is(&TokenKind::Percent)
                || self.peek_is(&TokenKind::Lt)
                || self.peek_is(&TokenKind::Gt)
                || self.peek_is(&TokenKind::LtEq)
                || self.peek_is(&TokenKind::GtEq)
                || self.peek_is(&TokenKind::Pipe)
                || self.peek_is(&TokenKind::Ampersand)
                || self.peek_is(&TokenKind::QuestionDot) => self.parse_primary_identifier(),
            // pass in expression position = unit/no-op
            TokenKind::Pass => {
                self.advance();
                Ok(Expr::Tuple(vec![]))
            }
            // var in expression position: treat as identifier
            TokenKind::Var => self.parse_primary_identifier(),
            // Mock as identifier in expression position
            TokenKind::Mock => self.parse_primary_identifier(),
            // `spawn` prefixes an operand (`spawn worker`, `spawn \x: ...`) only
            // when one actually follows; otherwise it is an ordinary identifier
            // (`var spawn = 3` / `spawn + 1` / `spawn()`).
            TokenKind::Spawn if !self.soft_keyword_prefixes_operand() => {
                self.parse_primary_identifier()
            }
            TokenKind::Spawn
            | TokenKind::Go
            | TokenKind::If
            | TokenKind::Elif
            | TokenKind::Match
            | TokenKind::Dollar => self.parse_primary_control(),
            TokenKind::Grid => {
                if self.at_grid_literal() {
                    self.parse_primary_math()
                } else {
                    self.advance();
                    Ok(Expr::Identifier("grid".to_string()))
                }
            }
            TokenKind::Parallel => Err(ParseError::syntax_error_with_span(
                "parallel operator // requires a left operand; use # for comments",
                self.current.span,
            )),
            TokenKind::At => {
                // SFFI call prefix: @rt_function_name
                // No ambiguity: decorators only appear before declarations, not in expressions
                // Matrix multiplication (@) requires a left operand, while @rt_func appears at expression start

                // Peek at next token to see if it's an identifier
                let next = self.peek_next();

                if matches!(next.kind, TokenKind::Identifier { .. }) {
                    self.advance(); // consume '@'
                    let name = self.expect_identifier()?;
                    // Create identifier with @ prefix preserved for debugging/tooling
                    Ok(Expr::Identifier(format!("@{}", name)))
                } else {
                    // Not an SFFI call pattern - let it fall through to default error
                    Err(ParseError::unexpected_token(
                        "expression",
                        "@ (matrix multiplication requires left operand, SFFI calls require @identifier pattern)".to_string(),
                        self.current.span,
                    ))
                }
            }
            // &:method syntax: desugar to \__p0: __p0.method()
            TokenKind::AmpColon => {
                self.advance(); // consume &:
                let method_name = self.expect_identifier()?;
                // Desugar: &:method -> \__p0: __p0.method()
                let param = LambdaParam {
                    name: "__p0".to_string(),
                    ty: None,
                    default: None,
                };
                let body = Expr::MethodCall {
                    receiver: Box::new(Expr::Identifier("__p0".to_string())),
                    method: method_name,
                    args: vec![],
                    generic_args: vec![],
                };
                Ok(Expr::Lambda {
                    params: vec![param],
                    body: Box::new(body),
                    move_mode: enums::MoveMode::Copy,
                    capture_all: false,
                    return_type: None,
                })
            }
            _ => Err(ParseError::unexpected_token(
                "expression",
                format!("{:?}", self.current.kind),
                self.current.span,
            )),
        }
    }
}
