use crate::ast::{Argument, Expr, LambdaParam, MoveMode, TupleExprField};
use crate::error::ParseError;
use crate::parser_impl::core::Parser;
use crate::token::TokenKind;

impl<'a> Parser<'a> {
    pub(super) fn parse_primary_collection(&mut self) -> Result<Expr, ParseError> {
        match &self.current.kind {
            TokenKind::LParen => self.parse_grouped_or_tuple(),
            TokenKind::LBracket => self.parse_array_literal(),
            TokenKind::LBrace => self.parse_dict_literal(),
            _ => Err(ParseError::unexpected_token(
                "collection",
                format!("{:?}", self.current.kind),
                self.current.span,
            )),
        }
    }

    fn parse_grouped_or_tuple(&mut self) -> Result<Expr, ParseError> {
        let open_start = self.current.span.start;
        self.advance();
        // Skip whitespace tokens inside parens (for multi-line expressions)
        while self.check(&TokenKind::Newline) || self.check(&TokenKind::Indent) || self.check(&TokenKind::Dedent) {
            self.advance();
        }
        // Check for lambda: (x, y) => expr
        // Or tuple: (1, 2, 3)
        // Or grouping: (expr)
        if self.check(&TokenKind::RParen) {
            self.advance();
            // Empty tuple or lambda with no params
            if self.check(&TokenKind::FatArrow) {
                self.advance();
                let body = self.parse_expression()?;
                return Ok(Expr::Lambda {
                    params: vec![],
                    body: Box::new(body),
                    move_mode: MoveMode::Copy,
                    capture_all: false, // Fat arrow syntax doesn't auto-capture
                    return_type: None,
                });
            }
            return Ok(Expr::Tuple(vec![]));
        }

        let first = self.parse_expression()?;

        // Skip whitespace before checking what comes next
        while self.check(&TokenKind::Newline) || self.check(&TokenKind::Indent) || self.check(&TokenKind::Dedent) {
            self.advance();
        }

        // Check for labeled tuple: (name: value, name2: value2)
        // The `first` expr must be an Identifier and next token must be Colon
        if self.check(&TokenKind::Colon) {
            if let Expr::Identifier(field_name) = first {
                self.advance(); // consume ':'
                let value = self.parse_expression()?;
                let mut labels = std::collections::HashSet::new();
                labels.insert(field_name.clone());
                let mut fields = vec![TupleExprField {
                    label: field_name,
                    value,
                }];
                // Skip whitespace
                while matches!(
                    self.current.kind,
                    TokenKind::Newline | TokenKind::Indent | TokenKind::Dedent
                ) {
                    self.advance();
                }
                while self.check(&TokenKind::Comma) {
                    self.advance();
                    while matches!(
                        self.current.kind,
                        TokenKind::Newline | TokenKind::Indent | TokenKind::Dedent
                    ) {
                        self.advance();
                    }
                    if self.check(&TokenKind::RParen) {
                        break;
                    }
                    let name = self.expect_identifier()?;
                    if !labels.insert(name.clone()) {
                        return Err(ParseError::syntax_error_with_span(
                            format!("duplicate tuple field label `{}`", name),
                            self.previous.span,
                        ));
                    }
                    self.expect(&TokenKind::Colon)?;
                    let val = self.parse_expression()?;
                    fields.push(TupleExprField {
                        label: name,
                        value: val,
                    });
                    while matches!(
                        self.current.kind,
                        TokenKind::Newline | TokenKind::Indent | TokenKind::Dedent
                    ) {
                        self.advance();
                    }
                }
                self.expect(&TokenKind::RParen)?;
                return Ok(Expr::LabeledTuple(fields));
            }
        }

        if self.check(&TokenKind::Comma) {
            // Tuple
            let mut elements = vec![first];
            while self.check(&TokenKind::Comma) {
                self.advance();
                // Skip whitespace after comma
                while self.check(&TokenKind::Newline)
                    || self.check(&TokenKind::Indent)
                    || self.check(&TokenKind::Dedent)
                {
                    self.advance();
                }
                if self.check(&TokenKind::RParen) {
                    break;
                }
                elements.push(self.parse_expression()?);
                // Skip whitespace after element
                while self.check(&TokenKind::Newline)
                    || self.check(&TokenKind::Indent)
                    || self.check(&TokenKind::Dedent)
                {
                    self.advance();
                }
            }
            self.expect(&TokenKind::RParen)?;
            if let Some(lambda) = self.try_arrow_lambda_from_paren_list(&elements)? {
                return Ok(lambda);
            }
            Ok(Expr::Tuple(elements))
        } else {
            // Grouping
            self.expect(&TokenKind::RParen)?;
            let close_end = self.previous.span.end;
            if let Some(lambda) = self.try_arrow_lambda_from_paren_list(std::slice::from_ref(&first))? {
                return Ok(lambda);
            }
            self.unparenthesized_logic_op = false;
            let result = self.apply_paren_unit_suffix(first);
            if self.previous.span.end == close_end {
                self.last_paren_span = Some((open_start, close_end));
            }
            Ok(result)
        }
    }

    /// `(expr)_sfx` — a unit suffix glued (no whitespace) to a parenthesized
    /// group. Desugared to `expr * 1_sfx`, which reuses the literal unit path
    /// (interpreter `Value::Unit`, HIR plain numeric) with no new AST node.
    /// Without this the group collapsed to `expr` and `_sfx` became a
    /// no-paren call argument (`n _sfx` => "function `n` not found").
    /// Bug: paren_expr_unit_suffix_parsed_as_call_2026-11-16.
    fn apply_paren_unit_suffix(&mut self, inner: Expr) -> Expr {
        let suffix = match &self.current.kind {
            TokenKind::Identifier { name, .. }
                if self.current.span.start == self.previous.span.end
                    && name.len() > 1
                    && name.starts_with('_')
                    && name[1..].chars().next().map_or(false, |c| c.is_ascii_alphabetic()) =>
            {
                name[1..].to_string()
            }
            _ => return inner,
        };
        self.advance();
        Expr::Binary {
            op: crate::ast::BinOp::Mul,
            left: Box::new(inner),
            right: Box::new(Expr::TypedInteger(1, crate::token::NumericSuffix::Unit(suffix))),
        }
    }

    /// D1: arrow lambda with a non-empty parameter list — `(x) => e`,
    /// `(x, y) => e`. The zero-parameter form `() => e` is handled inline
    /// above and predates this; this is the SAME production, only with
    /// parameters, so it reuses `Expr::Lambda` / `LambdaParam` unchanged.
    ///
    /// The parenthesised list has already been parsed as expressions. It is a
    /// parameter list only when the very next token is `=>` AND every element
    /// is a bare identifier, so a genuine tuple (`(a.b, 1)`) or a grouping can
    /// never be reinterpreted as one. Deliberately does NOT cover the bare
    /// `x => e` form: that needs an identifier-position lookahead next to the
    /// match-arm `=>` handling (`is_spurious_match_arm_fat_arrow`), which is
    /// tracked separately.
    ///
    /// doc/08_tracking/bug/
    /// seed_parser_arrow_lambda_block_expr_wrapped_return_type_2026-08-23.md
    fn try_arrow_lambda_from_paren_list(&mut self, elements: &[Expr]) -> Result<Option<Expr>, ParseError> {
        if !self.check(&TokenKind::FatArrow) {
            return Ok(None);
        }
        let mut params = Vec::with_capacity(elements.len());
        for element in elements {
            match element {
                Expr::Identifier(name) => params.push(LambdaParam {
                    name: name.clone(),
                    ty: None,
                    default: None,
                }),
                _ => return Ok(None),
            }
        }
        self.advance(); // consume '=>'
        let body = self.parse_expression()?;
        Ok(Some(Expr::Lambda {
            params,
            body: Box::new(body),
            move_mode: MoveMode::Copy,
            capture_all: false, // Fat arrow syntax doesn't auto-capture
            return_type: None,
        }))
    }

    /// `s{a, b, c}` set literal. Lowered at parse time to the existing Set
    /// construction `Set.from([a, b, c])`, so no new AST/HIR/MIR node is
    /// needed and the self-hosted parser produces the identical shape
    /// (bug set_literal_s_brace_unparsed_2026-09-06, owner decision 2026-11-09).
    pub(crate) fn parse_set_literal(&mut self) -> Result<Expr, ParseError> {
        self.advance(); // consume `s{`
        let mut elements = Vec::new();
        loop {
            while self.check(&TokenKind::Newline) || self.check(&TokenKind::Indent) || self.check(&TokenKind::Dedent) {
                self.advance();
            }
            if self.check(&TokenKind::RBrace) {
                break;
            }
            elements.push(self.parse_expression()?);
            while self.check(&TokenKind::Newline) || self.check(&TokenKind::Indent) || self.check(&TokenKind::Dedent) {
                self.advance();
            }
            if self.check(&TokenKind::Comma) {
                self.advance();
                continue;
            }
            break;
        }
        self.expect(&TokenKind::RBrace)?;
        Ok(Expr::MethodCall {
            receiver: Box::new(Expr::Identifier("Set".to_string())),
            method: "from".to_string(),
            args: vec![Argument::new(None, Expr::Array(elements))],
            generic_args: Vec::new(),
        })
    }

    fn parse_array_literal(&mut self) -> Result<Expr, ParseError> {
        self.advance();
        // Skip whitespace tokens inside brackets (for multi-line arrays)
        while self.check(&TokenKind::Newline) || self.check(&TokenKind::Indent) || self.check(&TokenKind::Dedent) {
            self.advance();
        }
        // Empty array
        if self.check(&TokenKind::RBracket) {
            self.advance();
            return Ok(Expr::Array(Vec::new()));
        }

        // Check for list comprehension with for-first syntax: [for pattern in iterable [if cond]: expr]
        if self.check(&TokenKind::For) {
            return self.in_name_scope(|p| {
                p.advance(); // consume 'for'
                let (pattern, iterable, condition) = p.parse_comprehension_clause()?;
                p.expect(&TokenKind::Colon)?;
                // Skip whitespace after colon
                while p.check(&TokenKind::Newline) || p.check(&TokenKind::Indent) || p.check(&TokenKind::Dedent) {
                    p.advance();
                }
                let expr = p.parse_expression()?;
                // Skip whitespace before closing bracket
                while p.check(&TokenKind::Newline) || p.check(&TokenKind::Indent) || p.check(&TokenKind::Dedent) {
                    p.advance();
                }
                p.expect(&TokenKind::RBracket)?;
                Ok(Expr::ListComprehension {
                    expr: Box::new(expr),
                    pattern,
                    iterable: Box::new(iterable),
                    condition,
                })
            });
        }

        // Check for spread operator
        if self.check(&TokenKind::Star) {
            return self.parse_array_with_spreads();
        }

        // Parse first expression
        let first = self.parse_expression()?;

        // Skip whitespace after first element
        while self.check(&TokenKind::Newline) || self.check(&TokenKind::Indent) || self.check(&TokenKind::Dedent) {
            self.advance();
        }

        // Check for list comprehension: [expr for pattern in iterable]
        if self.check(&TokenKind::For) {
            return self.in_name_scope(|p| {
                p.advance();
                let (pattern, iterable, condition) = p.parse_comprehension_clause()?;
                p.expect(&TokenKind::RBracket)?;
                Ok(Expr::ListComprehension {
                    expr: Box::new(first),
                    pattern,
                    iterable: Box::new(iterable),
                    condition,
                })
            });
        }

        // Check for array repetition: [value; count]
        if self.check(&TokenKind::Semicolon) {
            self.advance();
            // Skip whitespace after semicolon
            while self.check(&TokenKind::Newline) || self.check(&TokenKind::Indent) || self.check(&TokenKind::Dedent) {
                self.advance();
            }
            let count = self.parse_expression()?;
            // Skip whitespace before closing bracket
            while self.check(&TokenKind::Newline) || self.check(&TokenKind::Indent) || self.check(&TokenKind::Dedent) {
                self.advance();
            }
            self.expect(&TokenKind::RBracket)?;
            return Ok(Expr::ArrayRepeat {
                value: Box::new(first),
                count: Box::new(count),
            });
        }

        // Regular array
        let mut elements = vec![first];

        // Detect missing comma before loop
        if !self.check(&TokenKind::Comma) && !self.check(&TokenKind::RBracket) {
            // Check if next token looks like start of another element (likely missing comma)
            if matches!(
                self.current.kind,
                TokenKind::Identifier { .. }
                    | TokenKind::Integer(_)
                    | TokenKind::Float(_)
                    | TokenKind::TypedInteger(_, _)
                    | TokenKind::TypedFloat(_, _)
                    | TokenKind::String(_)
                    | TokenKind::FString(_)
                    | TokenKind::RawString(_)
                    | TokenKind::Bool(_)
                    | TokenKind::Nil
                    | TokenKind::LBracket
                    | TokenKind::LBrace
                    | TokenKind::LParen
            ) {
                return Err(ParseError::ContextualSyntaxError(Box::new(
                    crate::error::ContextualSyntaxErrorData {
                        context: "array literal".to_string(),
                        message: "expected comma between array elements".to_string(),
                        span: self.current.span,
                        suggestion: Some("Insert comma after the previous element".to_string()),
                        help: Some("Array elements must be separated by commas: [1, 2, 3]".to_string()),
                        parse_context: None,
                    },
                )));
            }
        }

        while self.check(&TokenKind::Comma) {
            self.advance();
            // Skip whitespace after comma
            while self.check(&TokenKind::Newline) || self.check(&TokenKind::Indent) || self.check(&TokenKind::Dedent) {
                self.advance();
            }
            if self.check(&TokenKind::RBracket) {
                break;
            }
            // Check for spread in middle of array
            if self.check(&TokenKind::Star) {
                self.advance();
                elements.push(Expr::Spread(Box::new(self.parse_expression()?)));
            } else {
                elements.push(self.parse_expression()?);
            }
            // Skip whitespace after element
            while self.check(&TokenKind::Newline) || self.check(&TokenKind::Indent) || self.check(&TokenKind::Dedent) {
                self.advance();
            }

            // Detect missing comma in loop
            if !self.check(&TokenKind::Comma)
                && !self.check(&TokenKind::RBracket)
                && matches!(
                    self.current.kind,
                    TokenKind::Identifier { .. }
                        | TokenKind::Integer(_)
                        | TokenKind::Float(_)
                        | TokenKind::TypedInteger(_, _)
                        | TokenKind::TypedFloat(_, _)
                        | TokenKind::String(_)
                        | TokenKind::FString(_)
                        | TokenKind::RawString(_)
                        | TokenKind::Bool(_)
                        | TokenKind::Nil
                        | TokenKind::LBracket
                        | TokenKind::LBrace
                        | TokenKind::LParen
                )
            {
                return Err(ParseError::ContextualSyntaxError(Box::new(
                    crate::error::ContextualSyntaxErrorData {
                        context: "array literal".to_string(),
                        message: "expected comma between array elements".to_string(),
                        span: self.current.span,
                        suggestion: Some("Insert comma after the previous element".to_string()),
                        help: Some("Array elements must be separated by commas: [1, 2, 3]".to_string()),
                        parse_context: None,
                    },
                )));
            }
        }
        self.expect(&TokenKind::RBracket)?;
        Ok(Expr::Array(elements))
    }

    fn parse_dict_literal(&mut self) -> Result<Expr, ParseError> {
        self.advance();
        // Skip newlines after opening brace
        while self.check(&TokenKind::Newline) {
            self.advance();
        }

        // Empty dict
        if self.check(&TokenKind::RBrace) {
            self.advance();
            return Ok(Expr::Dict(Vec::new()));
        }

        // Check for dict comprehension with for-first syntax: {for pattern in iterable [if cond]: (key, value)}
        if self.check(&TokenKind::For) {
            return self.in_name_scope(|p| {
                p.advance(); // consume 'for'
                let (pattern, iterable, condition) = p.parse_comprehension_clause()?;
                p.expect(&TokenKind::Colon)?;
                // Skip whitespace after colon
                while p.check(&TokenKind::Newline) || p.check(&TokenKind::Indent) || p.check(&TokenKind::Dedent) {
                    p.advance();
                }
                // Parse the key-value tuple: (key, value)
                p.expect(&TokenKind::LParen)?;
                let key = p.parse_expression()?;
                p.expect(&TokenKind::Comma)?;
                let value = p.parse_expression()?;
                p.expect(&TokenKind::RParen)?;
                // Skip whitespace before closing brace
                while p.check(&TokenKind::Newline) || p.check(&TokenKind::Indent) || p.check(&TokenKind::Dedent) {
                    p.advance();
                }
                p.expect(&TokenKind::RBrace)?;
                Ok(Expr::DictComprehension {
                    key: Box::new(key),
                    value: Box::new(value),
                    pattern,
                    iterable: Box::new(iterable),
                    condition,
                })
            });
        }

        // Check for dict spread: {**d1, **d2}
        if self.check(&TokenKind::DoubleStar) {
            return self.parse_dict_with_spreads();
        }

        // Parse first key
        let key = self.parse_expression()?;
        // Skip newlines before colon
        while self.check(&TokenKind::Newline) {
            self.advance();
        }
        self.expect(&TokenKind::Colon)?;
        // Skip newlines after colon
        while self.check(&TokenKind::Newline) {
            self.advance();
        }
        let value = self.parse_expression()?;
        // Skip newlines after value
        while self.check(&TokenKind::Newline) {
            self.advance();
        }

        // Check for dict comprehension: {k: v for pattern in iterable}
        if self.check(&TokenKind::For) {
            return self.in_name_scope(|p| {
                p.advance();
                let (pattern, iterable, condition) = p.parse_comprehension_clause()?;
                p.expect(&TokenKind::RBrace)?;
                Ok(Expr::DictComprehension {
                    key: Box::new(key),
                    value: Box::new(value),
                    pattern,
                    iterable: Box::new(iterable),
                    condition,
                })
            });
        }

        // Detect missing comma before another dict entry
        if !self.check(&TokenKind::Comma) && !self.check(&TokenKind::RBrace) {
            // Check if current token is identifier followed by colon (pattern: key: value)
            if matches!(self.current.kind, TokenKind::Identifier { .. }) && self.peek_is(&TokenKind::Colon) {
                return Err(ParseError::ContextualSyntaxError(Box::new(
                    crate::error::ContextualSyntaxErrorData {
                        context: "dict literal".to_string(),
                        message: "expected comma between dict entries".to_string(),
                        span: self.current.span,
                        suggestion: Some("Insert comma after the value".to_string()),
                        help: Some("Dict entries must be separated by commas: {a: 1, b: 2}".to_string()),
                        parse_context: None,
                    },
                )));
            }
        }

        // Regular dict
        let mut pairs = vec![(key, value)];
        while self.check(&TokenKind::Comma) {
            self.advance();
            // Skip newlines after comma
            while self.check(&TokenKind::Newline) {
                self.advance();
            }
            if self.check(&TokenKind::RBrace) {
                break;
            }
            // Check for spread: **dict
            if self.check(&TokenKind::DoubleStar) {
                self.advance(); // **
                let spread_expr = self.parse_expression()?;
                // Use a sentinel key to mark spread
                pairs.push((Expr::DictSpread(Box::new(spread_expr)), Expr::Nil));
            } else {
                let k = self.parse_expression()?;
                // Skip newlines before colon
                while self.check(&TokenKind::Newline) {
                    self.advance();
                }
                self.expect(&TokenKind::Colon)?;
                // Skip newlines after colon
                while self.check(&TokenKind::Newline) {
                    self.advance();
                }
                let v = self.parse_expression()?;
                // Skip newlines after value
                while self.check(&TokenKind::Newline) {
                    self.advance();
                }
                pairs.push((k, v));

                // Detect missing comma after this entry
                if !self.check(&TokenKind::Comma)
                    && !self.check(&TokenKind::RBrace)
                    && matches!(self.current.kind, TokenKind::Identifier { .. })
                    && self.peek_is(&TokenKind::Colon)
                {
                    return Err(ParseError::ContextualSyntaxError(Box::new(
                        crate::error::ContextualSyntaxErrorData {
                            context: "dict literal".to_string(),
                            message: "expected comma between dict entries".to_string(),
                            span: self.current.span,
                            suggestion: Some("Insert comma after the value".to_string()),
                            help: Some("Dict entries must be separated by commas: {a: 1, b: 2}".to_string()),
                            parse_context: None,
                        },
                    )));
                }
            }
        }
        self.expect(&TokenKind::RBrace)?;
        Ok(Expr::Dict(pairs))
    }
}
