//! Variable declarations parsing (let, const, static, type, unit, extern, handle_pool)

use crate::ast::*;
use crate::error::ParseError;
use crate::error_recovery::{ErrorHint, ErrorHintLevel};
use crate::expressions::placeholder::force_transform_placeholder_lambda;
use crate::parser_impl::core::Parser;
use crate::token::{Span, TokenKind};

// The fallback of a refutable `val Ctor(x) = e else:` must diverge so the
// binding is guaranteed after the statement.
fn block_diverges(block: &Block) -> bool {
    block.statements.iter().any(node_diverges)
}

fn node_diverges(node: &Node) -> bool {
    match node {
        Node::Return(_) | Node::Break(_) | Node::Continue(_) => true,
        _ => false,
    }
}

fn bound_value_has_top_level_and_or(expr: &Expr) -> bool {
    match expr {
        Expr::Binary {
            op: BinOp::And | BinOp::Or,
            ..
        } => true,
        Expr::Coalesce { default, .. } => bound_value_has_top_level_and_or(default),
        _ => false,
    }
}

impl Parser<'_> {
    // === Variable Declarations ===

    pub(crate) fn parse_mut_let(&mut self) -> Result<Node, ParseError> {
        let start_span = self.current.span;
        self.expect(&TokenKind::Mut)?;
        self.expect(&TokenKind::Let)?;
        self.parse_let_impl(start_span, Mutability::Mutable, StorageClass::Auto, false)
    }

    pub(crate) fn parse_let(&mut self) -> Result<Node, ParseError> {
        let start_span = self.current.span;
        self.expect(&TokenKind::Let)?;
        let mutability = if self.check(&TokenKind::Mut) {
            self.advance();
            Mutability::Mutable
        } else {
            Mutability::Immutable
        };
        self.parse_let_impl(start_span, mutability, StorageClass::Auto, false)
    }

    /// Parse val: `val name = value` (immutable variable, Scala-style)
    /// Also handles: `val generic T limits [f32, i32]` (type constraint declaration)
    pub(crate) fn parse_val(&mut self) -> Result<Node, ParseError> {
        let start_span = self.current.span;
        self.expect(&TokenKind::Val)?;

        // The self-hosted parser treats `match` as an expression starter here.
        // Reject the immutable binding in the seed too, so invalid source does
        // not survive until bootstrap Stage 4. Grammar note G33 still permits
        // `var match`, hence this deliberately lives only in parse_val.
        if self.check(&TokenKind::Match) {
            return Err(ParseError::contextual_error(
                "val binding",
                "reserved keyword 'match' cannot be used as a val binding name",
                self.current.span,
            ));
        }

        // Check for `val generic T ...` — type constraint declaration.
        // `generic` is a contextual word, not a keyword: `val generic = x` and
        // `val generic: T = x` are ordinary bindings (the self-hosted parser
        // accepts them, e.g. src/compiler/99.loader/
        // parser_lexical_mapping_authorization_v1.spl).
        if self.check_identifier("generic")
            && !matches!(self.peek_next().kind, TokenKind::Assign | TokenKind::Colon)
        {
            return self.parse_val_generic(start_span);
        }

        self.parse_let_impl(start_span, Mutability::Immutable, StorageClass::Auto, false)
    }

    /// Parse `val generic T`, `val generic T limits [f32, i32]`, `val generic T candidates [...]`
    /// Emits a no-op constant declaration (type constraints are metadata only).
    fn parse_val_generic(&mut self, start_span: Span) -> Result<Node, ParseError> {
        self.advance(); // consume 'generic'
        let param_name = self.expect_identifier()?;

        // Optional: `limits [...]` or `candidates [...]`
        let mut _type_candidates: Vec<String> = Vec::new();
        let mut _is_candidate_mode = false;

        if self.check_identifier("limits") || self.check_identifier("candidates") {
            _is_candidate_mode = self.check_identifier("candidates");
            self.advance(); // consume 'limits' or 'candidates'

            if self.check(&TokenKind::LBracket) {
                self.advance(); // consume '['
                while !self.check(&TokenKind::RBracket) && !self.is_at_end() {
                    if self.check(&TokenKind::Star) {
                        _is_candidate_mode = true;
                        self.advance();
                    } else {
                        let type_name = self.expect_identifier()?;
                        _type_candidates.push(type_name);
                    }
                    if self.check(&TokenKind::Comma) {
                        self.advance();
                    }
                }
                self.expect(&TokenKind::RBracket)?;
            }
        }

        // Emit as a no-op constant: val __generic_T = nil
        // The constraint info is consumed by the parser but not enforced at this stage
        Ok(Node::Let(LetStmt {
            span: start_span,
            pattern: Pattern::Identifier(format!("__generic_{}", param_name)),
            ty: None,
            value: Some(Expr::Nil),
            mutability: Mutability::Immutable,
            storage_class: StorageClass::Auto,
            is_ghost: false,
            is_suspend: false,
        }))
    }

    /// Parse var: `var name = value` (mutable variable, Scala-style)
    pub(crate) fn parse_var(&mut self) -> Result<Node, ParseError> {
        let start_span = self.current.span;
        self.expect(&TokenKind::Var)?;

        // Deprecated `var fn` syntax - emit warning and parse as mutable function
        if self.check(&TokenKind::Fn) {
            use crate::error_recovery::{ErrorHint, ErrorHintLevel};
            let warning = ErrorHint {
                level: ErrorHintLevel::Warning,
                message: "Deprecated: `var fn` syntax".to_string(),
                span: start_span,
                suggestion: Some("Replace `var fn method()` with `me method()`".to_string()),
                help: None,
            };
            self.error_hints.push(warning);
            // Parse as mutable function
            let mut node = self.parse_function()?;
            if let Node::Function(ref mut f) = node {
                f.is_me_method = true;
            }
            return Ok(node);
        }

        self.parse_let_impl(start_span, Mutability::Mutable, StorageClass::Auto, false)
    }

    /// Parse shared let: `shared let name: [T; N]`
    /// GPU work-group shared memory declaration
    pub(crate) fn parse_shared_let(&mut self) -> Result<Node, ParseError> {
        let start_span = self.current.span;
        self.expect(&TokenKind::Shared)?;
        self.expect(&TokenKind::Let)?;
        // Shared memory is always mutable (work-group accessible)
        self.parse_let_impl(start_span, Mutability::Mutable, StorageClass::Shared, false)
    }

    /// Parse ghost let: `ghost let name: Type = value`
    /// Verification-only variable, erased at runtime
    pub(crate) fn parse_ghost_let(&mut self) -> Result<Node, ParseError> {
        let start_span = self.current.span;
        self.expect(&TokenKind::Ghost)?;
        self.expect(&TokenKind::Let)?;
        let mutability = if self.check(&TokenKind::Mut) {
            self.advance();
            Mutability::Mutable
        } else {
            Mutability::Immutable
        };
        self.parse_let_impl(start_span, mutability, StorageClass::Auto, true)
    }

    /// Parse wildcard assignment: `_ ~= expr` (suspend) or `_ = expr` (discard)
    /// Evaluates expr (optionally with await) and discards the result
    pub(crate) fn parse_wildcard_suspend(&mut self) -> Result<Node, ParseError> {
        let start_span = self.current.span;
        self.expect(&TokenKind::Underscore)?;

        // Accept both ~= (suspend) and = (discard)
        let is_suspend = if self.check(&TokenKind::TildeAssign) {
            self.advance();
            true
        } else if self.check(&TokenKind::Assign) {
            self.advance();
            false
        } else {
            return Err(ParseError::unexpected_token(
                "= or ~=",
                format!("{:?}", self.current.kind),
                self.current.span,
            ));
        };

        let value = self.parse_expression()?;

        Ok(Node::Let(LetStmt {
            span: Span::new(
                start_span.start,
                self.previous.span.end,
                start_span.line,
                start_span.column,
            ),
            pattern: Pattern::Wildcard,
            ty: None,
            value: Some(value),
            mutability: Mutability::Immutable,
            storage_class: StorageClass::Auto,
            is_ghost: false,
            is_suspend,
        }))
    }

    fn parse_let_impl(
        &mut self,
        start_span: Span,
        mutability: Mutability,
        storage_class: StorageClass,
        is_ghost: bool,
    ) -> Result<Node, ParseError> {
        let node = self.parse_let_impl_inner(start_span, mutability, storage_class, is_ghost)?;
        if let Node::Let(LetStmt {
            pattern: Pattern::Identifier(name) | Pattern::MutIdentifier(name),
            ..
        }) = &node
        {
            self.bound_value_names.push(name.clone());
        }
        Ok(node)
    }

    fn parse_let_impl_inner(
        &mut self,
        start_span: Span,
        mutability: Mutability,
        storage_class: StorageClass,
        is_ghost: bool,
    ) -> Result<Node, ParseError> {
        let mut pattern = self.parse_pattern()?;
        let (ty, ty_cont_indent) = self.parse_optional_type_annotation()?;
        let (value, is_suspend) = self.parse_optional_assignment_with_suspend()?;
        self.drain_type_continuation_indent(ty_cont_indent);

        // Refutable let-else: `val Ctor(x) = value else: <diverging block>`.
        // Desugar to a match so the binding is available only after success.
        if let Pattern::Enum { payload, .. } = &pattern {
            if ty.is_some() {
                return Err(ParseError::contextual_error(
                    "val binding",
                    "type annotations on refutable let-else bindings are not supported; annotate the initializer or use a nested `match`",
                    start_span,
                ));
            }
            let has_else = self.check(&TokenKind::Else) || self.check(&TokenKind::ElseColon);
            if !has_else {
                return Err(ParseError::contextual_error(
                    "val binding",
                    "refutable pattern in a val binding requires an `else:` clause that diverges (return/break/continue); use `if val ... = e:` to bind conditionally instead",
                    start_span,
                ));
            }
            let bind_name = match payload {
                Some(patterns) if patterns.len() == 1 => match &patterns[0] {
                    Pattern::Identifier(name) => name.clone(),
                    _ => {
                        return Err(ParseError::contextual_error(
                            "val binding",
                            "refutable let-else currently supports a single binding name (e.g. `val Some(x) = opt else:`); use a nested `match` for multi-field patterns",
                            start_span,
                        ))
                    }
                },
                _ => {
                    return Err(ParseError::contextual_error(
                        "val binding",
                        "refutable let-else currently supports a single binding name (e.g. `val Some(x) = opt else:`); use a nested `match` for multi-field patterns",
                        start_span,
                    ))
                }
            };
            let value_expr = value.ok_or_else(|| {
                ParseError::contextual_error(
                    "val binding",
                    "refutable let-else requires an initializer: `val Some(x) = <expr> else: ...`",
                    start_span,
                )
            })?;
            if self.check(&TokenKind::ElseColon) {
                self.advance();
            } else {
                self.advance();
                self.expect(&TokenKind::Colon)?;
            }
            let else_block = self.parse_inline_or_block()?;
            if !block_diverges(&else_block) {
                return Err(ParseError::contextual_error(
                    "val binding",
                    "the `else:` block of a refutable let-else must diverge — end it with return/break/continue so the bound value is guaranteed; it can currently fall through",
                    start_span,
                ));
            }
            let bind_arm = MatchArm {
                span: start_span,
                pattern: pattern.clone(),
                guard: None,
                body: Block {
                    span: start_span,
                    statements: vec![Node::Expression(Expr::Identifier(bind_name.clone()))],
                },
            };
            let else_arm = MatchArm {
                span: start_span,
                pattern: Pattern::Wildcard,
                guard: None,
                body: else_block,
            };
            return Ok(Node::Let(LetStmt {
                span: Span::new(
                    start_span.start,
                    self.previous.span.end,
                    start_span.line,
                    start_span.column,
                ),
                pattern: Pattern::Identifier(bind_name),
                ty: None,
                value: Some(Expr::Match {
                    subject: Box::new(value_expr),
                    arms: vec![bind_arm, else_arm],
                }),
                mutability,
                storage_class,
                is_ghost,
                is_suspend,
            }));
        }

        // Wrap pattern in Pattern::Typed if there's a type annotation
        // This provides the typed pattern that tests and code expect
        if let Some(type_annotation) = ty {
            pattern = Pattern::Typed {
                pattern: Box::new(pattern),
                ty: type_annotation,
            };
        }

        Ok(Node::Let(LetStmt {
            span: Span::new(
                start_span.start,
                self.previous.span.end,
                start_span.line,
                start_span.column,
            ),
            pattern,
            ty: None, // Type is now in the Pattern::Typed wrapper
            value,
            mutability,
            storage_class,
            is_ghost,
            is_suspend,
        }))
    }

    /// Parse optional type annotation `: Type`.
    ///
    /// Supports a trailing-colon line continuation, mirroring the trailing-`=`
    /// continuation `parse_optional_assignment_with_suspend` already accepts:
    ///
    /// ```text
    /// var g_service_v1:
    ///     AuthenticatedFsExecUserServiceV1? = nil
    /// ```
    ///
    /// Without this the type parser hit the Newline directly and failed with
    /// "expected identifier, found Newline". Item 23 of doc/08_tracking/bug/
    /// unit_sweep_language_and_interpreter_gaps_2026-08-26.md — the reported
    /// suspicion there was a `.?` or `==`/`!=` continuation, which is wrong: it
    /// is the TYPE ANNOTATION that wraps.
    ///
    /// Returns whether a continuation Indent was consumed; the caller must
    /// drain its compensating Dedent with `drain_type_continuation_indent`
    /// AFTER the initializer, because `= nil` sits on the continuation line and
    /// the Dedent only arrives once the whole declaration has been read.
    fn parse_optional_type_annotation(&mut self) -> Result<(Option<Type>, bool), ParseError> {
        if self.check(&TokenKind::Colon) {
            self.advance();
            // Only treat a following Newline as a continuation, never as the
            // start of a block: a `val`/`var` declaration has no block body, so
            // there is no competing interpretation to weaken here.
            let mut consumed_indent = false;
            if self.check(&TokenKind::Newline) {
                let saved_current = self.current.clone();
                let saved_previous = self.previous.clone();
                while self.check(&TokenKind::Newline) {
                    self.advance();
                }
                if self.check(&TokenKind::Indent) {
                    self.advance();
                    consumed_indent = true;
                } else {
                    // Not a continuation after all — put the stream back so the
                    // existing "expected identifier, found Newline" diagnostic
                    // is still produced for genuinely malformed input.
                    self.pending_tokens.push_front(self.current.clone());
                    self.current = saved_current;
                    self.previous = saved_previous;
                }
            }
            let ty = self.parse_type()?;
            Ok((Some(ty), consumed_indent))
        } else {
            Ok((None, false))
        }
    }

    /// Drain the compensating Dedent of a trailing-colon type-annotation
    /// continuation. Mirrors the drain at the end of the trailing-`=`
    /// continuation in `parse_optional_assignment_with_suspend`.
    fn drain_type_continuation_indent(&mut self, consumed_indent: bool) {
        if !consumed_indent {
            return;
        }
        while self.check(&TokenKind::Newline) {
            self.advance();
        }
        if self.check(&TokenKind::Dedent) {
            self.advance();
        }
    }

    /// Parse optional assignment `= expr` or `~= expr` (suspension assignment)
    /// Returns (Option<Expr>, bool) where bool indicates if this is a suspension assignment
    /// Supports continuation on next line: `val x = \n    expr`
    fn parse_optional_assignment_with_suspend(&mut self) -> Result<(Option<Expr>, bool), ParseError> {
        if self.check(&TokenKind::Assign) {
            self.advance();
            // Skip newlines after = to allow continuation on next line
            while self.check(&TokenKind::Newline) {
                self.advance();
            }
            // Track if we consumed an indent (need to consume matching dedent)
            let consumed_indent = if self.check(&TokenKind::Indent) {
                self.advance();
                true
            } else {
                false
            };
            let mut expr = self.parse_rhs_expression()?;
            // Support no-paren calls in assignment: val x = double 5
            expr = self.parse_with_no_paren_calls(expr)?;
            expr = force_transform_placeholder_lambda(expr);
            // Consume matching dedent if we consumed an indent
            if consumed_indent {
                // Skip newlines before dedent
                while self.check(&TokenKind::Newline) {
                    self.advance();
                }
                if self.check(&TokenKind::Dedent) {
                    self.advance();
                }
            }
            Ok((Some(expr), false))
        } else if self.check(&TokenKind::TildeAssign) {
            self.advance();
            // Skip newlines after ~= to allow continuation on next line
            while self.check(&TokenKind::Newline) {
                self.advance();
            }
            // Track if we consumed an indent (need to consume matching dedent)
            let consumed_indent = if self.check(&TokenKind::Indent) {
                self.advance();
                true
            } else {
                false
            };
            let mut expr = self.parse_expression()?;
            // Support no-paren calls in suspend assignment: val x ~= double 5
            expr = self.parse_with_no_paren_calls(expr)?;
            expr = force_transform_placeholder_lambda(expr);
            // Consume matching dedent if we consumed an indent
            if consumed_indent {
                // Skip newlines before dedent
                while self.check(&TokenKind::Newline) {
                    self.advance();
                }
                if self.check(&TokenKind::Dedent) {
                    self.advance();
                }
            }
            Ok((Some(expr), true))
        } else {
            Ok((None, false))
        }
    }

    /// Parse optional assignment `= expr`
    /// Supports continuation on next line: `val x = \n    expr`
    fn parse_optional_assignment(&mut self) -> Result<Option<Expr>, ParseError> {
        if self.check(&TokenKind::Assign) {
            self.advance();
            // Skip newlines after = to allow continuation on next line
            while self.check(&TokenKind::Newline) {
                self.advance();
            }
            // Track if we consumed an indent (need to consume matching dedent)
            let consumed_indent = if self.check(&TokenKind::Indent) {
                self.advance();
                true
            } else {
                false
            };
            let expr = self.parse_expression()?;
            // Consume matching dedent if we consumed an indent
            if consumed_indent {
                // Skip newlines before dedent
                while self.check(&TokenKind::Newline) {
                    self.advance();
                }
                if self.check(&TokenKind::Dedent) {
                    self.advance();
                }
            }
            Ok(Some(expr))
        } else {
            Ok(None)
        }
    }

    /// Helper to parse name, type annotation, and assigned value for const/static
    /// Supports continuation on next line: `const X = \n    expr`
    fn parse_named_value(&mut self) -> Result<(String, Option<Type>, Expr), ParseError> {
        let name = self.expect_identifier()?;
        let (ty, ty_cont_indent) = self.parse_optional_type_annotation()?;
        self.expect(&TokenKind::Assign)?;
        // Skip newlines after = to allow continuation on next line
        while self.check(&TokenKind::Newline) {
            self.advance();
        }
        // Track if we consumed an indent (need to consume matching dedent)
        let consumed_indent = if self.check(&TokenKind::Indent) {
            self.advance();
            true
        } else {
            false
        };
        let value = self.parse_expression()?;
        // Consume matching dedent if we consumed an indent
        if consumed_indent {
            // Skip newlines before dedent
            while self.check(&TokenKind::Newline) {
                self.advance();
            }
            if self.check(&TokenKind::Dedent) {
                self.advance();
            }
        }
        self.drain_type_continuation_indent(ty_cont_indent);
        Ok((name, ty, value))
    }

    /// Parse optional let-pattern syntax: `let PATTERN =`
    /// Used by if-let and while-let constructs
    pub(crate) fn parse_optional_let_pattern(&mut self) -> Result<(Option<Pattern>, Expr), ParseError> {
        if self.check(&TokenKind::Let) || self.check(&TokenKind::Val) || self.check(&TokenKind::Var) {
            // Disambiguate: `if val pattern = expr:` (let-binding) vs `if val:` (variable test)
            // When val/var/let is followed by `:` or `)`, it's used as a variable name,
            // not a let-binding keyword. E.g., in `case Bool(val): if val: "1" else: "0"`
            if (self.check(&TokenKind::Val) || self.check(&TokenKind::Var))
                && (self.peek_is(&TokenKind::Colon)
                    || self.peek_is(&TokenKind::RParen)
                    || self.peek_is(&TokenKind::Then)
                    || self.peek_is(&TokenKind::Dot)
                    || self.peek_is(&TokenKind::Newline)
                    || self.peek_is(&TokenKind::Eof)
                    || self.peek_is(&TokenKind::And)
                    || self.peek_is(&TokenKind::Or)
                    || self.peek_is(&TokenKind::Eq)
                    || self.peek_is(&TokenKind::NotEq)
                    || self.peek_is(&TokenKind::Lt)
                    || self.peek_is(&TokenKind::Gt)
                    || self.peek_is(&TokenKind::LtEq)
                    || self.peek_is(&TokenKind::GtEq)
                    || self.peek_is(&TokenKind::Comma)
                    || self.peek_is(&TokenKind::RBracket)
                    || self.peek_is(&TokenKind::RBrace))
            {
                // `val`/`var` used as variable name in condition, not as binding keyword
                return Ok((None, self.parse_expression()?));
            }

            // Emit deprecation warning for `if let` / `while let`
            if self.check(&TokenKind::Let) {
                use crate::error_recovery::{ErrorHint, ErrorHintLevel};
                let warning = ErrorHint {
                    level: ErrorHintLevel::Warning,
                    message: "Deprecated: `if let` syntax".to_string(),
                    span: self.current.span,
                    suggestion: Some("Replace `if let` with `if val` (or `if var` for mutable binding)".to_string()),
                    help: None,
                };
                self.error_hints.push(warning);
            }
            self.advance(); // consume let, val, or var
            let pattern = self.parse_pattern()?;
            self.expect(&TokenKind::Assign)?;
            let value_start_span = self.current.span;
            self.unparenthesized_logic_op = false;
            let expr = self.parse_expression()?;
            let value_end = self.previous.span.end;
            if self.unparenthesized_logic_op && bound_value_has_top_level_and_or(&expr) {
                return Err(ParseError::syntax_error_with_span(
                    "`and` / `or` after the value of `if val` / `while val` binds a truth value, not the payload; write `if val x = a:` and test b inside, or `val hit = a and b`",
                    Span::new(
                        value_start_span.start,
                        value_end,
                        value_start_span.line,
                        value_start_span.column,
                    ),
                ));
            }
            Ok((Some(pattern), expr))
        } else {
            Ok((None, self.parse_expression()?))
        }
    }

    /// Parse implicit val/var: `name = expr` (immutable) or `name_ = expr` (mutable, trailing underscore)
    /// This is syntactic sugar for `val name = expr` / `var name_ = expr`.
    /// Called from parse_item when an identifier is directly followed by `=`.
    pub(crate) fn parse_implicit_val(&mut self) -> Result<Node, ParseError> {
        // TODO: Disabled - implicit val breaks existing `name = expr` reassignments
        return self.parse_expression_or_assignment();
        #[allow(unreachable_code)]
        let start_span = self.current.span;

        // Get identifier name and determine mutability from naming pattern
        let name = match &self.current.kind {
            TokenKind::Identifier { name, .. } => name.clone(),
            _ => unreachable!("parse_implicit_val called without identifier"),
        };

        let mutability = if name.ends_with('_') {
            Mutability::Mutable
        } else {
            Mutability::Immutable
        };

        // Parse pattern (the identifier), optional type annotation, and assignment
        let pattern = self.parse_pattern()?;
        let (ty, ty_cont_indent) = self.parse_optional_type_annotation()?;
        let (value, is_suspend) = self.parse_optional_assignment_with_suspend()?;
        self.drain_type_continuation_indent(ty_cont_indent);

        // Wrap pattern in Pattern::Typed if there's a type annotation
        let pattern = if let Some(type_annotation) = ty {
            Pattern::Typed {
                pattern: Box::new(pattern),
                ty: type_annotation,
            }
        } else {
            pattern
        };

        Ok(Node::Let(LetStmt {
            span: Span::new(
                start_span.start,
                self.previous.span.end,
                start_span.line,
                start_span.column,
            ),
            pattern,
            ty: None,
            value,
            mutability,
            storage_class: StorageClass::Auto,
            is_ghost: false,
            is_suspend,
        }))
    }

    /// Parse use path and target (shared by use, common use, export use)
    /// Supports both Python-style (module.{A, B}) and Rust-style (module::{A, B})
    /// Also supports bare glob (use *, export use *)
    pub(crate) fn parse_use_path_and_target(&mut self) -> Result<(ModulePath, ImportTarget), ParseError> {
        // Handle bare * or {A, B} without module path
        // This supports: export use *, use *, export use {A, B}
        if self.check(&TokenKind::Star) || self.check(&TokenKind::LBrace) {
            let target = self.parse_import_target(None)?;
            return Ok((ModulePath::new(Vec::new()), target));
        }

        let path = self.parse_module_path()?;

        // Check for Rust-style :: before { or *
        if self.check(&TokenKind::DoubleColon) {
            // Emit deprecation warning for '::' syntax
            let warning = ErrorHint {
                level: ErrorHintLevel::Warning,
                message: "Deprecated: '::' in module paths".to_string(),
                span: self.current.span,
                suggestion: Some("Use '.' instead of '::'".to_string()),
                help: Some("Example: use std.spec.* instead of use std::spec::*".to_string()),
            };
            self.error_hints.push(warning);
            self.advance(); // consume ::
        }

        if self.check(&TokenKind::Star) || self.check(&TokenKind::LBrace) {
            let target = self.parse_import_target(None)?;
            Ok((path, target))
        } else if self.check(&TokenKind::LParen) {
            // Python-style parenthesized import: use module (Item1, Item2)
            self.advance(); // consume '('
            let mut targets = Vec::new();
            self.skip_newlines();
            while !self.check(&TokenKind::RParen) && !self.check(&TokenKind::Eof) {
                let name = self.expect_path_segment()?;
                let target = if self.check(&TokenKind::As) {
                    self.advance();
                    let alias = self.expect_path_segment()?;
                    ImportTarget::Aliased { name, alias }
                } else {
                    ImportTarget::Single(name)
                };
                targets.push(target);
                self.skip_newlines();
                if !self.check(&TokenKind::RParen) && self.check(&TokenKind::Comma) {
                    self.advance();
                    self.skip_newlines();
                }
            }
            self.expect(&TokenKind::RParen)?;
            Ok((path, ImportTarget::Group(targets)))
        } else {
            let mut segments = path.segments.clone();

            // Special case: bare module import (use core, import torch, etc.)
            // If we have only one segment and we're at a statement boundary (newline/EOF),
            // import everything from that module
            if segments.len() == 1 && (self.check(&TokenKind::Newline) || self.is_at_end()) {
                // Import entire module: use core -> import * from core
                return Ok((path, ImportTarget::Glob));
            }

            // Legacy syntax: import module: item1, item2
            // The colon separates module name from imported symbols
            if self.check(&TokenKind::Colon) {
                self.advance(); // consume ':'
                let name = self.expect_path_segment()?;
                if self.check(&TokenKind::Comma) {
                    let mut targets = vec![ImportTarget::Single(name)];
                    while self.check(&TokenKind::Comma) {
                        self.advance();
                        if self.check(&TokenKind::Newline) || self.is_at_end() {
                            break;
                        }
                        let n = self.expect_path_segment()?;
                        targets.push(ImportTarget::Single(n));
                    }
                    return Ok((path, ImportTarget::Group(targets)));
                }
                return Ok((path, ImportTarget::Single(name)));
            }

            let last = segments.pop().unwrap_or_default();
            let target = self.parse_import_target(Some(last))?;
            Ok((ModulePath::new(segments), target))
        }
    }

    pub(crate) fn parse_const(&mut self) -> Result<Node, ParseError> {
        let start_span = self.current.span;
        self.expect(&TokenKind::Const)?;
        let (name, ty, value) = self.parse_named_value()?;

        Ok(Node::Const(ConstStmt {
            span: Span::new(
                start_span.start,
                self.previous.span.end,
                start_span.line,
                start_span.column,
            ),
            name,
            ty,
            value,
            visibility: Visibility::Private,
            attributes: vec![],
        }))
    }

    pub(crate) fn parse_static(&mut self) -> Result<Node, ParseError> {
        let start_span = self.current.span;
        self.expect(&TokenKind::Static)?;

        // Handle `static fn` at module level (treat as regular function)
        if self.check(&TokenKind::Fn) || self.check(&TokenKind::Me) {
            return self.parse_function_with_decorators(vec![]);
        }

        let mutability = if self.check(&TokenKind::Mut) {
            self.advance();
            Mutability::Mutable
        } else {
            Mutability::Immutable
        };
        let (name, ty, value) = self.parse_named_value()?;

        Ok(Node::Static(StaticStmt {
            span: Span::new(
                start_span.start,
                self.previous.span.end,
                start_span.line,
                start_span.column,
            ),
            name,
            ty,
            value,
            mutability,
            visibility: Visibility::Private,
            attributes: vec![],
        }))
    }

    /// Parse type alias with optional generic params and optional refinement predicate (CTR-020)
    ///
    /// Simple: `type UserId = i64`
    /// Generic: `type Alias<T> = Result<T, text>`
    /// Refined: `type PosI64 = i64 where self > 0`
    pub(crate) fn parse_type_alias(&mut self) -> Result<Node, ParseError> {
        let start_span = self.current.span;
        self.expect(&TokenKind::Type)?;

        let name = self.expect_identifier()?;
        // Consume optional generic params (e.g. `<T, U>`) so `=` parses correctly.
        // Params are not yet resolved by the alias system (consistent with self-hosted behaviour).
        self.parse_generic_params_as_strings()?;
        self.expect(&TokenKind::Assign)?;
        let ty = self.parse_type()?;

        // Parse optional refinement predicate: `where self > 0`
        let where_clause = if self.check(&TokenKind::Where) {
            self.advance(); // consume 'where'
            Some(self.parse_expression()?)
        } else {
            None
        };

        Ok(Node::TypeAlias(TypeAliasDef {
            span: Span::new(
                start_span.start,
                self.previous.span.end,
                start_span.line,
                start_span.column,
            ),
            name,
            ty,
            visibility: Visibility::Private,
            where_clause,
            attributes: Vec::new(),
        }))
    }

    /// Parse unit definition: standalone, family, or compound
    /// Standalone: `unit UserId: i64 as uid`
    /// Nominal standalone: `newunit UserId: i64 as uid`
    /// Family: `unit length(base: f64): m = 1.0, km = 1000.0`
    /// Family with arithmetic: `unit length(base: f64): m = 1.0, km = 1000.0: allow add(length) -> length`
    /// Compound: `unit velocity = length / time`
    pub(crate) fn parse_unit(&mut self) -> Result<Node, ParseError> {
        use crate::ast::{CompoundUnitDef, UnitFamilyDef};

        let start_span = self.current.span;
        let is_newunit = self.current.lexeme == "newunit";
        self.expect(&TokenKind::Unit)?;

        let name = self.expect_identifier()?;
        if is_newunit {
            eprintln!("warning[SPL-UNIT-001]: `newunit` is deprecated; declare `unit Name: T as suffix` instead");
        }

        // Check if this is a compound unit: unit name = unit_expr
        if self.check(&TokenKind::Assign) {
            if is_newunit {
                return Err(ParseError::contextual_error_with_help(
                    "newunit declaration",
                    "newunit declarations must wrap an explicit primitive type",
                    self.current.span,
                    Some("use `newunit Name: Base as suffix` for nominal wrappers, or `unit Name = ...` for derived measurement units".to_string()),
                    "`newunit` is reserved for nominal ABI-transparent wrappers such as IDs and handles",
                ));
            }
            self.advance(); // consume '='
            let expr = self.parse_unit_expr()?;

            // Check for optional arithmetic block
            let arithmetic = if self.check(&TokenKind::Colon) {
                self.advance(); // consume ':'
                Some(self.parse_unit_arithmetic_block()?)
            } else {
                None
            };

            return Ok(Node::CompoundUnit(CompoundUnitDef {
                span: Span::new(
                    start_span.start,
                    self.previous.span.end,
                    start_span.line,
                    start_span.column,
                ),
                name,
                expr,
                arithmetic,
                visibility: Visibility::Private,
            }));
        }

        // Check if this is a unit family: unit name(base: Type): ...
        if self.check(&TokenKind::LParen) {
            if is_newunit {
                return Err(ParseError::contextual_error_with_help(
                    "newunit declaration",
                    "newunit declarations cannot define measurement unit families",
                    self.current.span,
                    Some("use `unit name(base: Type): ...` for measurement families".to_string()),
                    "`newunit` is for nominal wrappers; measurement catalogs stay under `unit`",
                ));
            }
            // Unit family syntax
            self.advance(); // consume '('

            // Parse (base: Type) - we expect "base" as the identifier
            let _base_name = self.expect_identifier()?; // "base"
            self.expect(&TokenKind::Colon)?;
            let base_type = self.parse_type()?;
            self.expect(&TokenKind::RParen)?;

            self.expect(&TokenKind::Colon)?;

            // Parse variants: suffix = factor, suffix = factor, ...
            // Can be on same line or indented block
            let mut variants = Vec::new();
            let mut arithmetic = None;

            // Skip newline if present
            if self.check(&TokenKind::Newline) {
                self.advance();
                // Check for indented block
                if self.check(&TokenKind::Indent) {
                    self.advance();
                    // Parse indented variants
                    while !self.check(&TokenKind::Dedent) && !self.is_at_end() {
                        // Skip newlines between variants
                        while self.check(&TokenKind::Newline) {
                            self.advance();
                        }
                        if self.check(&TokenKind::Dedent) {
                            break;
                        }
                        variants.push(self.parse_unit_variant()?);

                        // Skip comma or newline
                        if self.check(&TokenKind::Comma) {
                            self.advance();
                        }
                        while self.check(&TokenKind::Newline) {
                            self.advance();
                        }
                    }
                    // Consume dedent
                    if self.check(&TokenKind::Dedent) {
                        self.advance();
                    }
                }
            } else {
                // Single line: m = 1.0, km = 1000.0
                loop {
                    variants.push(self.parse_unit_variant()?);
                    if !self.check(&TokenKind::Comma) {
                        break;
                    }
                    self.advance(); // consume comma
                }

                // Check for arithmetic block after single-line variants
                // unit length(base: f64): m = 1.0, km = 1000.0:
                if self.check(&TokenKind::Colon) {
                    self.advance(); // consume ':'
                    arithmetic = Some(self.parse_unit_arithmetic_block()?);
                }
            }

            return Ok(Node::UnitFamily(UnitFamilyDef {
                span: Span::new(
                    start_span.start,
                    self.previous.span.end,
                    start_span.line,
                    start_span.column,
                ),
                name,
                base_type,
                variants,
                visibility: Visibility::Private,
                arithmetic,
            }));
        }

        // Standalone unit syntax:
        // Single-base: unit UserId: i64 as uid
        // Multi-base:  unit IpAddr: str | u32 as ip
        self.expect(&TokenKind::Colon)?;

        // Parse base type (can be a union type for multi-base)
        // parse_type() handles union types: str | u32 -> Type::Union([str, u32])
        let base_type = self.parse_type()?;

        // Convert to base_types Vec:
        // - Single type: [Type]
        // - Union type: [Type1, Type2, ...]
        let base_types = match base_type {
            Type::Union(types) => types,
            other => vec![other],
        };

        // The `as suffix` part is optional (canonical `unit Name: T`); an
        // empty suffix means "no literal suffix registered".
        let suffix = if self.check(&TokenKind::As) {
            self.advance();
            self.expect_identifier()?
        } else {
            String::new()
        };

        Ok(Node::Unit(UnitDef {
            span: Span::new(
                start_span.start,
                self.previous.span.end,
                start_span.line,
                start_span.column,
            ),
            name,
            base_types,
            suffix,
            visibility: Visibility::Private,
        }))
    }

    /// Parse unit expression for compound units: length / time, mass * acceleration, time**2
    fn parse_unit_expr(&mut self) -> Result<UnitExpr, ParseError> {
        let mut left = self.parse_unit_term()?;

        while self.check(&TokenKind::Star) || self.check(&TokenKind::Slash) {
            let op = self.current.kind.clone();
            self.advance();
            let right = self.parse_unit_term()?;

            left = match op {
                TokenKind::Star => UnitExpr::Mul(Box::new(left), Box::new(right)),
                TokenKind::Slash => UnitExpr::Div(Box::new(left), Box::new(right)),
                _ => unreachable!(),
            };
        }

        Ok(left)
    }

    /// Parse a unit term: identifier or identifier**exponent
    fn parse_unit_term(&mut self) -> Result<UnitExpr, ParseError> {
        let name = self.expect_identifier()?;
        let base = UnitExpr::Base(name);

        // Check for power: time**2
        if self.check(&TokenKind::DoubleStar) {
            self.advance();
            // Parse integer exponent (can be negative)
            let negative = if self.check(&TokenKind::Minus) {
                self.advance();
                true
            } else {
                false
            };

            let exp = match &self.current.kind {
                TokenKind::Integer(n) => {
                    let val = *n as i32;
                    self.advance();
                    if negative {
                        -val
                    } else {
                        val
                    }
                }
                _ => {
                    return Err(ParseError::syntax_error_with_span(
                        "Expected integer exponent after '**'",
                        self.current.span,
                    ));
                }
            };

            Ok(UnitExpr::Pow(Box::new(base), exp))
        } else {
            Ok(base)
        }
    }

    /// Parse unit arithmetic block: allow rules, repr constraints, and custom functions
    fn parse_unit_arithmetic_block(&mut self) -> Result<UnitArithmetic, ParseError> {
        let mut binary_rules = Vec::new();
        let mut unary_rules = Vec::new();
        let mut custom_fns = Vec::new();
        let mut allowed_reprs = Vec::new();

        // Skip newline if present
        if self.check(&TokenKind::Newline) {
            self.advance();
        }

        // Expect indented block
        if !self.check(&TokenKind::Indent) {
            return Err(ParseError::syntax_error_with_span(
                "Expected indented block for unit arithmetic rules",
                self.current.span,
            ));
        }
        self.advance(); // consume indent

        // Parse rules until dedent
        while !self.check(&TokenKind::Dedent) && !self.is_at_end() {
            // Skip newlines
            while self.check(&TokenKind::Newline) {
                self.advance();
            }
            if self.check(&TokenKind::Dedent) {
                break;
            }

            // Parse rule: 'allow', 'repr', or 'fn'
            // Note: 'allow' can be either an identifier or the Allow keyword
            if matches!(&self.current.kind, TokenKind::Identifier { name: s, .. } if s == "allow")
                || self.check(&TokenKind::Allow)
            {
                self.advance(); // consume 'allow'
                self.parse_arithmetic_rule(&mut binary_rules, &mut unary_rules)?;
            } else if self.check(&TokenKind::Repr) {
                // Parse repr: u8, i12, f32, ...
                self.advance(); // consume 'repr'
                self.expect(&TokenKind::Colon)?;
                allowed_reprs = self.parse_repr_list()?;
            } else if self.check(&TokenKind::Fn) {
                // Parse custom function
                let func = self.parse_function()?;
                if let Node::Function(f) = func {
                    custom_fns.push(f);
                }
            } else {
                return Err(ParseError::syntax_error_with_span(
                    format!(
                        "Expected 'allow', 'repr', or 'fn' in unit arithmetic block, got {:?}",
                        self.current.kind
                    ),
                    self.current.span,
                ));
            }

            // Skip newlines
            while self.check(&TokenKind::Newline) {
                self.advance();
            }
        }

        // Consume dedent
        if self.check(&TokenKind::Dedent) {
            self.advance();
        }

        Ok(UnitArithmetic {
            binary_rules,
            unary_rules,
            custom_fns,
            allowed_reprs,
        })
    }

    /// Parse a list of repr types: u8, i12, f32, ...
    fn parse_repr_list(&mut self) -> Result<Vec<ReprType>, ParseError> {
        let mut reprs = Vec::new();

        // Parse first repr type
        reprs.push(self.parse_repr_type()?);

        // Parse additional repr types separated by commas
        while self.check(&TokenKind::Comma) {
            self.advance(); // consume ','
            reprs.push(self.parse_repr_type()?);
        }

        Ok(reprs)
    }

    /// Parse a single repr type: u8, i12, f32, etc.
    fn parse_repr_type(&mut self) -> Result<ReprType, ParseError> {
        match &self.current.kind {
            TokenKind::Identifier { name: s, .. } => {
                let s = s.clone();
                if let Some(repr) = ReprType::parse_str(&s) {
                    self.advance();
                    Ok(repr)
                } else {
                    Err(ParseError::syntax_error_with_span(
                        format!("Invalid repr type '{}'. Expected format: u8, i12, f32, etc.", s),
                        self.current.span,
                    ))
                }
            }
            _ => Err(ParseError::syntax_error_with_span(
                format!("Expected repr type (u8, i12, f32, etc.), got {:?}", self.current.kind),
                self.current.span,
            )),
        }
    }

    /// Parse an arithmetic rule: binary or unary
    /// Binary: add(type) -> result_type
    /// Unary: neg -> result_type
    fn parse_arithmetic_rule(
        &mut self,
        binary_rules: &mut Vec<BinaryArithmeticRule>,
        unary_rules: &mut Vec<UnaryArithmeticRule>,
    ) -> Result<(), ParseError> {
        // Parse operation name
        let op_name = self.expect_identifier()?;

        // Check if this is a binary op (has parentheses) or unary (just ->)
        if self.check(&TokenKind::LParen) {
            // Binary operation: add(type) -> result
            self.advance(); // consume '('
            let operand_type = self.parse_type()?;
            self.expect(&TokenKind::RParen)?;
            self.expect(&TokenKind::Arrow)?;
            let result_type = self.parse_type()?;

            let op = match op_name.as_str() {
                "add" => BinaryArithmeticOp::Add,
                "sub" => BinaryArithmeticOp::Sub,
                "mul" => BinaryArithmeticOp::Mul,
                "div" => BinaryArithmeticOp::Div,
                "mod" => BinaryArithmeticOp::Mod,
                _ => {
                    return Err(ParseError::syntax_error_with_span(
                        format!(
                            "Unknown binary arithmetic operation '{}'. Expected: add, sub, mul, div, mod",
                            op_name
                        ),
                        self.previous.span,
                    ));
                }
            };

            binary_rules.push(BinaryArithmeticRule {
                op,
                operand_type,
                result_type,
            });
        } else {
            // Unary operation: neg -> result
            self.expect(&TokenKind::Arrow)?;
            let result_type = self.parse_type()?;

            let op = match op_name.as_str() {
                "neg" => UnaryArithmeticOp::Neg,
                "abs" => UnaryArithmeticOp::Abs,
                _ => {
                    return Err(ParseError::syntax_error_with_span(
                        format!("Unknown unary arithmetic operation '{}'. Expected: neg, abs", op_name),
                        self.previous.span,
                    ));
                }
            };

            unary_rules.push(UnaryArithmeticRule { op, result_type });
        }

        Ok(())
    }

    pub(crate) fn parse_extern(&mut self) -> Result<Node, ParseError> {
        self.parse_extern_with_attrs(vec![])
    }

    pub(crate) fn parse_extern_with_attrs(&mut self, attributes: Vec<Attribute>) -> Result<Node, ParseError> {
        let start_span = self.current.span;
        self.expect(&TokenKind::Extern)?;

        // Check if this is `extern class` / `extern struct` or `extern fn` or `extern "C":` block
        if self.check(&TokenKind::Class) || self.check(&TokenKind::Struct) {
            return self.parse_extern_class_impl(start_span, attributes);
        }

        // Check for extern "C": block syntax (block of SFFI declarations)
        if matches!(
            &self.current.kind,
            TokenKind::String(_) | TokenKind::FString(_) | TokenKind::RawString(_)
        ) {
            self.advance(); // consume "C" or other ABI string
            self.expect(&TokenKind::Colon)?;
            // Parse block of extern fn declarations
            self.advance(); // consume newline
            if self.check(&TokenKind::Indent) {
                self.advance();
            }
            let mut nodes = Vec::new();
            while !self.check(&TokenKind::Dedent) && !self.is_at_end() {
                while self.check(&TokenKind::Newline) {
                    self.advance();
                }
                if self.check(&TokenKind::Dedent) || self.is_at_end() {
                    break;
                }
                // Parse each line as extern fn
                self.expect(&TokenKind::Fn)?;
                let name = self.expect_identifier()?;
                // Skip generic params: extern fn name<T>(...)
                let _generic_params = self.parse_generic_params_as_strings()?;
                let params = self.parse_parameters()?;
                let return_type = if self.check(&TokenKind::Arrow) {
                    self.advance();
                    Some(self.parse_type()?)
                } else {
                    None
                };
                nodes.push(Node::Extern(ExternDef {
                    span: Span::new(
                        start_span.start,
                        self.previous.span.end,
                        start_span.line,
                        start_span.column,
                    ),
                    name,
                    params,
                    return_type,
                    visibility: Visibility::Private,
                    attributes: attributes.clone(),
                }));
                while self.check(&TokenKind::Newline) {
                    self.advance();
                }
            }
            if self.check(&TokenKind::Dedent) {
                self.advance();
            }
            // Return multiple extern declarations wrapped in an expression do-block
            if nodes.len() == 1 {
                return Ok(nodes.into_iter().next().unwrap());
            }
            // Wrap multiple nodes as Expression(DoBlock(nodes))
            return Ok(Node::Expression(Expr::DoBlock(nodes)));
        }

        // Otherwise, parse extern function
        self.expect(&TokenKind::Fn)?;

        let name = self.expect_identifier()?;
        // Skip generic params: extern fn name<T>(...)
        let _generic_params = self.parse_generic_params_as_strings()?;
        let params = self.parse_parameters()?;

        let return_type = if self.check(&TokenKind::Arrow) {
            self.advance();
            Some(self.parse_type()?)
        } else {
            None
        };

        Ok(Node::Extern(ExternDef {
            span: Span::new(
                start_span.start,
                self.previous.span.end,
                start_span.line,
                start_span.column,
            ),
            name,
            params,
            return_type,
            visibility: Visibility::Private,
            attributes,
        }))
    }

    /// Parse newtype definition: `newtype Name = Type`
    /// Creates a wrapper struct with a single `value` field.
    pub(crate) fn parse_newtype(&mut self) -> Result<Node, ParseError> {
        let start_span = self.current.span;
        self.expect(&TokenKind::Newtype)?;

        let name = self.expect_identifier()?;
        self.expect(&TokenKind::Assign)?;
        let inner_type = self.parse_type()?;
        if let Type::Simple(t) = &inner_type {
            if matches!(
                t.as_str(),
                "i8" | "i16" | "i32" | "i64" | "u8" | "u16" | "u32" | "u64" | "f32" | "f64" | "int" | "float"
            ) {
                eprintln!(
                    "warning[SPL-UNIT-003]: numeric `newtype` auto-derives arithmetic; migrate to `unit {}: {} as <suffix>` and declare approved operators",
                    name, t
                );
            }
        }

        Ok(Node::Newtype(NewtypeDef {
            span: Span::new(
                start_span.start,
                self.previous.span.end,
                start_span.line,
                start_span.column,
            ),
            name,
            inner_type,
            visibility: Visibility::Private,
            doc_comment: None,
        }))
    }

    /// Parse comptime val: `comptime val x = expr`
    /// Treated like val (eager evaluation marker for compile-time).
    pub(crate) fn parse_comptime_val(&mut self) -> Result<Node, ParseError> {
        let start_span = self.current.span;
        self.expect(&TokenKind::Comptime)?;

        // After `comptime`, expect `val` or `fn`
        if self.check(&TokenKind::Val) {
            // comptime val = compile-time constant
            self.parse_val()
        } else if self.check(&TokenKind::Fn) {
            // comptime fn = const fn (computed at compile time)
            self.parse_function_with_doc(None)
        } else {
            Err(ParseError::syntax_error_with_span(
                "expected 'val' or 'fn' after 'comptime'".to_string(),
                self.current.span,
            ))
        }
    }

    /// Parse extern class definition.
    ///
    /// Syntax:
    /// ```simple
    /// extern class Database:
    ///     static fn open(url: text) -> Result<Database, DbError>
    ///     fn query(sql: text) -> Result<Rows, DbError>
    ///     me execute(sql: text) -> Result<Int, DbError>
    ///     fn close()
    /// ```
    fn parse_extern_class_impl(&mut self, start_span: Span, attributes: Vec<Attribute>) -> Result<Node, ParseError> {
        use crate::ast::{DocComment, ExternClassDef, ExternMethodDef, ExternMethodKind};

        // Accept both `extern class` and `extern struct`
        if self.check(&TokenKind::Class) || self.check(&TokenKind::Struct) {
            self.advance();
        } else {
            self.expect(&TokenKind::Class)?; // will error with expected message
        }

        // Parse class name
        let name = self.expect_identifier()?;

        // Parse optional generic parameters: extern class Container<T>
        let generic_params = self.parse_generic_params_as_strings()?;

        // Expect colon and newline for block
        self.expect(&TokenKind::Colon)?;

        // Parse the class body (methods)
        let mut methods = Vec::new();

        // Skip newline
        if self.check(&TokenKind::Newline) {
            self.advance();
        }

        // Expect indent
        if !self.check(&TokenKind::Indent) {
            return Err(ParseError::syntax_error_with_span(
                "Expected indented block after extern class declaration",
                self.current.span,
            ));
        }
        self.advance(); // consume Indent

        // Parse methods until dedent
        while !self.check(&TokenKind::Dedent) && !self.is_at_end() {
            // Skip empty lines
            while self.check(&TokenKind::Newline) {
                self.advance();
            }
            if self.check(&TokenKind::Dedent) {
                break;
            }

            // Parse optional doc comment for method
            let doc_comment = self.try_parse_doc_comment();

            // Skip triple-quoted docstrings ("""...""") that appear as String tokens
            // in class/struct/extern bodies
            if matches!(&self.current.kind, TokenKind::String(_) | TokenKind::RawString(_)) {
                self.advance();
                // Skip newlines after docstring
                while self.check(&TokenKind::Newline) {
                    self.advance();
                }
                if self.check(&TokenKind::Dedent) {
                    break;
                }
                continue;
            }

            // Parse optional attributes for method (#[...])
            let method_attrs = if self.check(&TokenKind::Hash) {
                let attr = self.parse_attribute()?;
                vec![attr]
            } else {
                vec![]
            };

            // Check for field declarations (extern struct): `name: Type`
            // Fields are identifiers followed by `:` and a type name
            let is_field =
                matches!(&self.current.kind, TokenKind::Identifier { .. }) && self.peek_is(&TokenKind::Colon);
            if is_field {
                // Skip field declaration: consume identifier, colon, and type
                self.advance(); // consume field name
                self.advance(); // consume colon
                let _ty = self.parse_type()?; // consume type
                                              // Skip newline after field
                if self.check(&TokenKind::Newline) {
                    self.advance();
                }
                continue;
            }

            // Determine method kind
            let method_span = self.current.span;
            let kind = if self.check(&TokenKind::Static) {
                self.advance(); // consume 'static'
                self.expect(&TokenKind::Fn)?;
                ExternMethodKind::Static
            } else if self.check(&TokenKind::Me) {
                self.advance(); // consume 'me'
                ExternMethodKind::Mutable
            } else if self.check(&TokenKind::Fn) {
                self.advance(); // consume 'fn'
                ExternMethodKind::Immutable
            } else {
                return Err(ParseError::syntax_error_with_span(
                    "Expected 'static fn', 'fn', 'me', or field declaration in extern class/struct",
                    self.current.span,
                ));
            };

            // Parse method name
            let method_name = self.expect_identifier()?;

            // Parse parameters
            let params = self.parse_parameters()?;

            // Parse optional return type
            let return_type = if self.check(&TokenKind::Arrow) {
                self.advance();
                Some(self.parse_type()?)
            } else {
                None
            };

            methods.push(ExternMethodDef {
                span: Span::new(
                    method_span.start,
                    self.previous.span.end,
                    method_span.line,
                    method_span.column,
                ),
                name: method_name,
                kind,
                params,
                return_type,
                attributes: method_attrs,
                doc_comment,
            });

            // Skip newline after method
            if self.check(&TokenKind::Newline) {
                self.advance();
            }
        }

        // Consume dedent
        if self.check(&TokenKind::Dedent) {
            self.advance();
        }

        Ok(Node::ExternClass(ExternClassDef {
            span: Span::new(
                start_span.start,
                self.previous.span.end,
                start_span.line,
                start_span.column,
            ),
            name,
            generic_params,
            methods,
            visibility: Visibility::Private,
            attributes,
            doc_comment: None,
        }))
    }

    /// Parse handle_pool declaration:
    /// ```simple
    /// handle_pool Enemy:
    ///     capacity: 1024
    /// ```
    /// or inline: `handle_pool Enemy`
    pub(crate) fn parse_handle_pool(&mut self) -> Result<Node, ParseError> {
        use crate::ast::HandlePoolDef;

        let start_span = self.current.span;
        self.expect(&TokenKind::HandlePool)?;

        // Expect a type name (PascalCase identifier)
        let type_name = self.expect_identifier()?;

        let mut capacity = None;

        // Check for optional block with capacity
        if self.check(&TokenKind::Colon) {
            self.advance(); // consume ':'

            // Skip newline and expect indented block
            if self.check(&TokenKind::Newline) {
                self.advance();
                if self.check(&TokenKind::Indent) {
                    self.advance();

                    // Parse fields in block
                    while !self.check(&TokenKind::Dedent) && !self.is_at_end() {
                        // Skip newlines
                        while self.check(&TokenKind::Newline) {
                            self.advance();
                        }
                        if self.check(&TokenKind::Dedent) {
                            break;
                        }

                        // Expect "capacity: N"
                        let field_name = self.expect_identifier()?;
                        self.expect(&TokenKind::Colon)?;

                        if field_name == "capacity" {
                            if let TokenKind::Integer(n) = &self.current.kind {
                                capacity = Some(*n as u64);
                                self.advance();
                            } else {
                                return Err(ParseError::syntax_error_with_span(
                                    "Expected integer for capacity".to_string(),
                                    self.current.span,
                                ));
                            }
                        } else {
                            return Err(ParseError::syntax_error_with_span(
                                format!("Unknown handle_pool field '{}', expected 'capacity'", field_name),
                                self.previous.span,
                            ));
                        }

                        // Skip newline after field
                        if self.check(&TokenKind::Newline) {
                            self.advance();
                        }
                    }

                    // Consume dedent
                    if self.check(&TokenKind::Dedent) {
                        self.advance();
                    }
                }
            }
        }

        Ok(Node::HandlePool(HandlePoolDef {
            span: Span::new(
                start_span.start,
                self.previous.span.end,
                start_span.line,
                start_span.column,
            ),
            type_name,
            capacity,
            visibility: Visibility::Private,
        }))
    }
}

#[cfg(test)]
mod tests {
    use crate::Parser;

    #[test]
    fn refutable_val_else_requires_divergence() {
        let mut valid = Parser::new(
            "fn unwrap_or_zero(value: i64?) -> i64:\n    val Some(inner) = value else: return 0\n    return inner\n",
        );
        assert!(valid.parse().is_ok());

        let mut fallthrough =
            Parser::new("fn invalid(value: i64?) -> i64:\n    val Some(inner) = value else: pass\n    return inner\n");
        assert!(fallthrough.parse().is_err());

        let mut shadowable_call = Parser::new(
            "fn invalid(value: i64?) -> i64:\n    val Some(inner) = value else: fatal(\"not guaranteed\")\n    return inner\n",
        );
        assert!(shadowable_call.parse().is_err());

        let mut typed = Parser::new(
            "fn invalid(value: i64?) -> i64:\n    val Some(inner): i64 = value else: return 0\n    return inner\n",
        );
        assert!(typed.parse().is_err());

        let mut mutable_payload = Parser::new(
            "fn invalid(value: i64?) -> i64:\n    val Some(mut inner) = value else: return 0\n    return inner\n",
        );
        assert!(mutable_payload.parse().is_err());
    }

    #[test]
    fn val_named_generic_is_an_ordinary_binding() {
        // Regression: the seed treated every `val generic` as the start of a
        // `val generic T` constraint and failed with
        // "expected identifier, found Assign".
        let mut plain = Parser::new("fn f() -> i64:\n    val generic = 3\n    generic\n");
        assert!(plain.parse().is_ok(), "`val generic = 3` must parse");

        let mut typed = Parser::new("fn f() -> i64:\n    val generic: i64 = 3\n    generic\n");
        assert!(typed.parse().is_ok(), "`val generic: i64 = 3` must parse");

        let mut constraint = Parser::new("val generic T limits [f32, i32]\n");
        assert!(constraint.parse().is_ok(), "`val generic T limits [...]` must still parse");
    }

    #[test]
    fn test_parse_extern_class() {
        let source = r#"extern class Database:
    static fn open(url: text) -> Database
    fn query(sql: text) -> Array
    me execute(sql: text) -> Int
    fn close()
"#;
        let mut parser = Parser::new(source);
        let module = parser.parse().expect("Should parse extern class");

        // Find the extern class
        let extern_class = module
            .items
            .iter()
            .find(|n| matches!(n, crate::ast::Node::ExternClass(_)));
        assert!(extern_class.is_some(), "Should parse extern class");

        if let Some(crate::ast::Node::ExternClass(class)) = extern_class {
            assert_eq!(class.name, "Database");
            assert_eq!(class.methods.len(), 4);

            // Check method kinds
            use crate::ast::ExternMethodKind;
            assert_eq!(class.methods[0].name, "open");
            assert_eq!(class.methods[0].kind, ExternMethodKind::Static);

            assert_eq!(class.methods[1].name, "query");
            assert_eq!(class.methods[1].kind, ExternMethodKind::Immutable);

            assert_eq!(class.methods[2].name, "execute");
            assert_eq!(class.methods[2].kind, ExternMethodKind::Mutable);

            assert_eq!(class.methods[3].name, "close");
            assert_eq!(class.methods[3].kind, ExternMethodKind::Immutable);
        }
    }

    #[test]
    fn test_parse_extern_class_with_generics() {
        let source = r#"extern class Container<T>:
    static fn new() -> Container<T>
    fn get() -> T
    me set(value: T)
"#;
        let mut parser = Parser::new(source);
        let module = parser.parse().expect("Should parse extern class with generics");

        let extern_class = module
            .items
            .iter()
            .find(|n| matches!(n, crate::ast::Node::ExternClass(_)));
        assert!(extern_class.is_some(), "Should parse extern class with generics");

        if let Some(crate::ast::Node::ExternClass(class)) = extern_class {
            assert_eq!(class.name, "Container");
            assert_eq!(class.generic_params, vec!["T".to_string()]);
            assert_eq!(class.methods.len(), 3);
        }
    }

    #[test]
    fn test_parse_extern_fn() {
        // Ensure extern fn still works
        let source = "extern fn rt_print(msg: text)";
        let mut parser = Parser::new(source);
        let module = parser.parse().expect("Should parse extern fn");

        let extern_fn = module.items.iter().find(|n| matches!(n, crate::ast::Node::Extern(_)));
        assert!(extern_fn.is_some(), "Should parse extern fn");

        if let Some(crate::ast::Node::Extern(func)) = extern_fn {
            assert_eq!(func.name, "rt_print");
            assert_eq!(func.params.len(), 1);
        }
    }

    #[test]
    fn debug_static_overload_param_types() {
        let source = r#"class InlineStaticOverload:
    static fn select(value: i64) -> text:
        return "inline-i64"

    static fn select(value: text) -> text:
        return "inline-text"

class ImplStaticOverload:
    marker: text

impl ImplStaticOverload:
    static fn select(value: i64) -> text:
        return "impl-i64"

    static fn select(value: text) -> text:
        return "impl-text"
"#;
        let mut parser = Parser::new(source);
        let module = parser.parse().expect("Should parse static overload source");

        for item in module.items {
            match item {
                crate::ast::Node::Class(class) => {
                    if class.name == "InlineStaticOverload" {
                        eprintln!("inline methods: {:?}", class.methods);
                    }
                }
                crate::ast::Node::Impl(imp) => {
                    if imp.target_type == crate::ast::Type::Simple("ImplStaticOverload".to_string()) {
                        eprintln!("impl methods: {:?}", imp.methods);
                    }
                }
                _ => {}
            }
        }
    }

    #[test]
    fn test_parse_at_extern_as_attribute_on_function() {
        let source = r#"@extern("runtime", "rt_print")
fn rt_print(msg: text):
    pass
"#;
        let mut parser = Parser::new(source);
        let module = parser.parse().expect("Should parse @extern attribute");

        let func = module.items.iter().find_map(|node| match node {
            crate::ast::Node::Function(func) => Some(func),
            _ => None,
        });
        let func = func.expect("Should parse function");
        assert!(func.decorators.is_empty(), "@extern should not become a decorator");
        assert_eq!(func.attributes.len(), 1);
        assert_eq!(func.attributes[0].name, "extern");
    }

    #[test]
    fn test_parse_known_module_attributes() {
        let source = r#"@no_gc
@variant(any)
mod sample
"#;
        let mut parser = Parser::new(source);
        let module = parser.parse().expect("Should parse module attributes");

        let mod_decl = module.items.iter().find_map(|node| match node {
            crate::ast::Node::ModDecl(mod_decl) => Some(mod_decl),
            _ => None,
        });
        let mod_decl = mod_decl.expect("Should parse mod decl");
        let attr_names: Vec<_> = mod_decl.attributes.iter().map(|attr| attr.name.as_str()).collect();
        assert_eq!(attr_names, vec!["no_gc", "variant"]);
    }
}
