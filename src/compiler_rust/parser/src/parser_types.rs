//! Type parsing methods for Parser
//!
//! This module contains methods for parsing type expressions.

use crate::ast::*;
use crate::error::ParseError;
use crate::parser_impl::core::Parser;
use crate::token::TokenKind;

impl<'a> Parser<'a> {
    // === Type Parsing ===

    pub(crate) fn parse_type(&mut self) -> Result<Type, ParseError> {
        use crate::parser_impl::core::MAX_PARSE_RECURSION_DEPTH;
        self.parse_recursion_depth += 1;
        if self.parse_recursion_depth > MAX_PARSE_RECURSION_DEPTH {
            self.parse_recursion_depth -= 1;
            return Err(ParseError::syntax_error_with_span(
                format!(
                    "parse error (recovery limit): type nesting exceeded {} levels without progress",
                    MAX_PARSE_RECURSION_DEPTH
                ),
                self.current.span,
            ));
        }
        let result = self.parse_type_inner();
        self.parse_recursion_depth -= 1;
        result
    }

    fn parse_type_inner(&mut self) -> Result<Type, ParseError> {
        // Parse the first type
        let first = self.parse_single_type()?;

        // Check for union types (A | B | C)
        if self.check(&TokenKind::Pipe) {
            let mut types = vec![first];
            while self.check(&TokenKind::Pipe) {
                self.advance();
                types.push(self.parse_single_type()?);
            }
            return Ok(Type::Union(types));
        }

        Ok(first)
    }

    pub(crate) fn parse_single_type(&mut self) -> Result<Type, ParseError> {
        self.parse_single_type_with_spaced_generics(true)
    }

    pub(crate) fn parse_cast_type(&mut self) -> Result<Type, ParseError> {
        self.parse_single_type_with_spaced_generics(false)
    }

    fn parse_single_type_with_spaced_generics(&mut self, allow_spaced_generics: bool) -> Result<Type, ParseError> {
        // Handle function type: fn(T) -> U or bare fn (callable type)
        if self.check(&TokenKind::Fn) {
            self.advance();
            if self.check(&TokenKind::LParen) {
                let params = self.parse_paren_type_list()?;
                let ret = if self.check(&TokenKind::Arrow) {
                    self.advance();
                    Some(Box::new(self.parse_type()?))
                } else {
                    None
                };
                return Ok(Type::Function { params, ret });
            } else {
                // Bare `fn` type without parens — treat as generic callable
                return Ok(Type::Function {
                    params: vec![],
                    ret: None,
                });
            }
        }

        // Handle capability prefixes: mut T, iso T
        if self.check(&TokenKind::Mut) {
            self.advance();
            let inner = self.parse_single_type()?;
            return Ok(Type::Capability {
                capability: ReferenceCapability::Exclusive,
                inner: Box::new(inner),
            });
        }
        if self.check_ident("iso") {
            self.advance();
            let inner = self.parse_single_type()?;
            return Ok(Type::Capability {
                capability: ReferenceCapability::Isolated,
                inner: Box::new(inner),
            });
        }

        // Handle pointer types
        match &self.current.kind {
            TokenKind::Ampersand => {
                self.advance();
                // Check for &mut T (mutable borrow)
                if self.check(&TokenKind::Mut) {
                    self.advance();
                    let inner = self.parse_single_type()?;
                    return Ok(Type::Pointer {
                        kind: PointerKind::BorrowMut,
                        inner: Box::new(inner),
                    });
                }
                // Parse the inner type
                let inner = self.parse_single_type()?;
                // Check if it's a borrow type (ends with _borrow suffix in the type name)
                // or explicit borrow via &T_borrow
                let kind = if self.is_borrow_type(&inner) {
                    PointerKind::Borrow
                } else {
                    PointerKind::Unique
                };
                return Ok(Type::Pointer {
                    kind,
                    inner: Box::new(inner),
                });
            }
            TokenKind::Star => {
                self.advance();
                // Check for *const T or *mut T (similar to &mut T handling)
                let kind = if self.check(&TokenKind::Const) {
                    self.advance();
                    PointerKind::RawConst
                } else if self.check(&TokenKind::Mut) {
                    self.advance();
                    PointerKind::RawMut
                } else {
                    PointerKind::Shared
                };
                let inner = self.parse_single_type()?;
                return Ok(Type::Pointer {
                    kind,
                    inner: Box::new(inner),
                });
            }
            TokenKind::Minus => {
                self.advance();
                let inner = self.parse_single_type()?;
                return Ok(Type::Pointer {
                    kind: PointerKind::Weak,
                    inner: Box::new(inner),
                });
            }
            TokenKind::Plus => {
                self.advance();
                let inner = self.parse_single_type()?;
                return Ok(Type::Pointer {
                    kind: PointerKind::Handle,
                    inner: Box::new(inner),
                });
            }
            _ => {}
        }

        // Handle dict type: {K: V} or empty dict: {}
        if self.check(&TokenKind::LBrace) {
            self.advance();
            // Handle empty dict type: {}
            if self.check(&TokenKind::RBrace) {
                self.advance();
                return Ok(Type::Generic {
                    name: "Dict".to_string(),
                    args: vec![Type::Simple("Any".to_string()), Type::Simple("Any".to_string())],
                });
            }
            let key_type = self.parse_type()?;
            if self.check(&TokenKind::Colon) {
                // Dict type: {K: V}
                self.advance();
                let value_type = self.parse_type()?;
                self.expect(&TokenKind::RBrace)?;
                return Ok(Type::Generic {
                    name: "Dict".to_string(),
                    args: vec![key_type, value_type],
                });
            } else {
                // Set type: {T}
                self.expect(&TokenKind::RBrace)?;
                return Ok(Type::Generic {
                    name: "Set".to_string(),
                    args: vec![key_type],
                });
            }
        }

        // Handle tuple type
        if self.check(&TokenKind::LParen) {
            let tuple_type = self.parse_tuple_type()?;

            // Check if it's a function type
            if self.check(&TokenKind::Arrow) {
                self.advance();
                let ret = self.parse_type()?;
                let types = match tuple_type {
                    Type::Tuple(types) => types,
                    Type::LabeledTuple(_) => {
                        return Err(ParseError::syntax_error_with_span(
                            "function parameter type lists cannot use tuple field labels",
                            self.previous.span,
                        ));
                    }
                    _ => unreachable!("parse_tuple_type only returns tuple variants"),
                };
                return Ok(Type::Function {
                    params: types,
                    ret: Some(Box::new(ret)),
                });
            }

            // Check for optional tuple: (T, U)?
            if self.check(&TokenKind::Question) {
                self.advance();
                return Ok(Type::Optional(Box::new(tuple_type)));
            }
            return Ok(tuple_type);
        }

        // Handle array type: [T] or [T; N] or [] (untyped/any array)
        if self.check(&TokenKind::LBracket) {
            self.advance();
            // Handle empty array type: [] → [Any]
            if self.check(&TokenKind::RBracket) {
                self.advance();
                let array_type = Type::Array {
                    element: Box::new(Type::Simple("Any".to_string())),
                    size: None,
                };
                if self.check(&TokenKind::Question) {
                    self.advance();
                    return Ok(Type::Optional(Box::new(array_type)));
                }
                return Ok(array_type);
            }
            let element = self.parse_type()?;

            // Check for fixed-size array: [T; N]
            let size = if self.check(&TokenKind::Semicolon) {
                self.advance();
                // Parse the size expression
                let size_expr = self.parse_expression()?;
                Some(Box::new(size_expr))
            } else {
                None
            };

            self.expect(&TokenKind::RBracket)?;
            let array_type = Type::Array {
                element: Box::new(element),
                size,
            };
            // Check for optional array: [T]?
            if self.check(&TokenKind::Question) {
                self.advance();
                return Ok(Type::Optional(Box::new(array_type)));
            }
            return Ok(array_type);
        }

        // Handle SIMD vector type: vec[N, T]
        if self.check(&TokenKind::Vec) {
            self.advance();
            self.expect(&TokenKind::LBracket)?;

            // Parse lane count (must be an integer literal)
            let lanes = match &self.current.kind {
                TokenKind::Integer(n) => {
                    let lanes = *n as u32;
                    self.advance();
                    lanes
                }
                _ => {
                    return Err(ParseError::unexpected_token(
                        "lane count (2, 4, 8, or 16)",
                        format!("{:?}", self.current.kind),
                        self.current.span,
                    ));
                }
            };

            self.expect(&TokenKind::Comma)?;
            let element = self.parse_type()?;
            self.expect(&TokenKind::RBracket)?;

            return Ok(Type::Simd {
                lanes,
                element: Box::new(element),
            });
        }

        // Handle dynamic trait object: dyn TraitName
        if self.check(&TokenKind::Dyn) {
            self.advance();
            let trait_name = self.expect_identifier()?;
            return Ok(Type::DynTrait(trait_name));
        }

        // Handle Self type - could be just `Self` or `Self::Item` (associated type)
        if self.check(&TokenKind::Self_) {
            self.advance();
            // Check if it's Self::Item (associated type path)
            if !self.check(&TokenKind::DoubleColon) {
                return Ok(Type::SelfType);
            }
            // It's Self::Something - start with "Self" and parse the qualified path
            let mut name = "Self".to_string();
            while self.check(&TokenKind::DoubleColon) {
                self.advance(); // consume '::'
                let segment = self.expect_identifier()?;
                name.push_str("::");
                name.push_str(&segment);
            }
            // Now handle potential generic arguments on the associated type (e.g., Self::Item<T>)
            // For simplicity, just return as Simple type - generics on associated types are rare
            return Ok(Type::Simple(name));
        }

        // Handle const_keys type: const_keys("key1", "key2")
        if self.check_ident("const_keys") {
            self.advance();
            self.expect(&TokenKind::LParen)?;
            let mut keys = Vec::new();
            while !self.check(&TokenKind::RParen) {
                match &self.current.kind {
                    TokenKind::String(s) => {
                        keys.push(s.clone());
                        self.advance();
                    }
                    // Handle FString that is a pure literal (no interpolation)
                    TokenKind::FString(parts) if parts.len() == 1 => {
                        use crate::token::FStringToken;
                        if let FStringToken::Literal(s) = &parts[0] {
                            keys.push(s.clone());
                            self.advance();
                        } else {
                            return Err(ParseError::unexpected_token(
                                "string literal for const key",
                                format!("{:?}", self.current.kind),
                                self.current.span,
                            ));
                        }
                    }
                    _ => {
                        return Err(ParseError::unexpected_token(
                            "string literal for const key",
                            format!("{:?}", self.current.kind),
                            self.current.span,
                        ));
                    }
                }
                if !self.check(&TokenKind::RParen) {
                    self.expect(&TokenKind::Comma)?;
                }
            }
            self.expect(&TokenKind::RParen)?;
            return Ok(Type::ConstKeySet { keys });
        }

        // Handle ? as wildcard type (unknown rank/dimension): Tensor<T, ?>
        if self.check(&TokenKind::Question) {
            self.advance();
            return Ok(Type::Simple("?".to_string()));
        }

        // Simple or generic type (possibly qualified: module.Type or Iterator::Item)
        let mut name = self.expect_identifier()?;

        // expect_identifier() absorbs trailing '?' (for method names like is_valid?).
        // In type context, '?' means Optional — strip it and wrap later.
        let had_question_suffix = if let Some(base) = name.strip_suffix('?') {
            name = base.to_string();
            true
        } else {
            false
        };

        // Check for qualified type name: module.Type, module.submodule.Type, or Self::Item
        // Support both . (module path) and :: (associated type path)
        // Also check for dependent keys: name.keys
        let mut had_question_suffix = had_question_suffix;
        while self.check(&TokenKind::Dot) || self.check(&TokenKind::DoubleColon) {
            let is_double_colon = self.check(&TokenKind::DoubleColon);
            self.advance(); // consume '.' or '::'
            let mut segment = self.expect_identifier()?;

            // expect_identifier absorbs '?'; detect and strip in type context
            if let Some(base) = segment.strip_suffix('?') {
                segment = base.to_string();
                had_question_suffix = true;
            }

            // Check for dependent keys: name.keys
            if !is_double_colon && segment == "keys" {
                return Ok(Type::DependentKeys { source: name });
            }

            if is_double_colon {
                // Use :: for associated types (e.g., Self::Item, Iterator::Item)
                name.push_str("::");
            } else {
                // Use . for module paths (e.g., core.option)
                name.push('.');
            }
            name.push_str(&segment);
        }

        // Check for generic arguments - support both [] and <> syntax
        let using_angle_brackets =
            self.check(&TokenKind::Lt) && (allow_spaced_generics || self.previous.span.end == self.current.span.start);
        let using_square_brackets = self.check(&TokenKind::LBracket);

        if using_angle_brackets || using_square_brackets {
            // Emit deprecation warning for square bracket syntax
            if using_square_brackets {
                use crate::error_recovery::{ErrorHint, ErrorHintLevel};
                let bracket_span = self.current.span;
                let warning = ErrorHint {
                    level: ErrorHintLevel::Warning,
                    message: "Deprecated syntax for type parameters".to_string(),
                    span: bracket_span,
                    suggestion: Some(format!("Use angle brackets: {}<...> instead of {}[...]", name, name)),
                    help: Some("Run `simple migrate --fix-generics` to automatically update your code".to_string()),
                };
                self.error_hints.push(warning);
            }

            self.advance(); // consume '[' or '<'
            let mut args = Vec::new();
            let closing_token = if using_angle_brackets {
                TokenKind::Gt
            } else {
                TokenKind::RBracket
            };

            // Angle-bracket generic argument lists may wrap across lines:
            //   fn g() -> Result<i64,
            //           text>:
            // `(`/`[`/`{` are tracked by the indentation lexer, which suppresses
            // Newline/Indent inside them. `<` is NOT tracked -- it is ambiguous
            // with the less-than operator, so the lexer cannot know it opened a
            // delimiter -- and the wrapped list therefore still sees the line's
            // Newline/Indent tokens. Drain them here so the type grammar sees a
            // flat token stream, and repay the indents as dedents once the list
            // closes so the enclosing block's indentation state is unchanged.
            let mut angle_indents: usize = 0;
            if using_angle_brackets {
                angle_indents += self.skip_newlines_and_indents_for_method_chain();
            }

            while !self.check(&closing_token) {
                // Handle >> token splitting for nested generics like List<List<T>>
                // When using angle brackets and we encounter >>, treat it as two > tokens
                if using_angle_brackets && self.check(&TokenKind::ShiftRight) {
                    break; // Will be handled below
                }

                // Const generic parameters inside `impl Type<T, const N: usize>:`
                if self.check(&TokenKind::Const) {
                    self.advance(); // consume 'const'
                    let const_name = self.expect_identifier()?;
                    self.expect(&TokenKind::Colon)?;
                    let _const_ty = self.parse_type()?;
                    args.push(Type::Simple(const_name));
                } else if let TokenKind::Integer(n) | TokenKind::TypedInteger(n, _) = &self.current.kind {
                    // Integer literal const generic argument, e.g. FixedVec<i64, 4>
                    let n_str = n.to_string();
                    self.advance();
                    args.push(Type::Simple(n_str));
                } else if let TokenKind::Identifier { name: assoc_name, .. } = &self.current.kind {
                    // Check for associated type binding: Name=Type (e.g., Iterator<Item=T>)
                    // An identifier followed by = is an associated type binding
                    let assoc_name = assoc_name.clone();
                    // Peek ahead to check if next token is '='
                    if self.peek_is(&TokenKind::Assign) {
                        self.advance(); // consume identifier
                        self.advance(); // consume '='
                        let value_type = self.parse_type()?;
                        args.push(Type::TypeBinding {
                            name: assoc_name,
                            value: Box::new(value_type),
                        });
                    } else {
                        // Regular type argument
                        args.push(self.parse_type()?);
                    }
                } else {
                    // Regular type argument
                    args.push(self.parse_type()?);
                }

                if using_angle_brackets {
                    angle_indents += self.skip_newlines_and_indents_for_method_chain();
                }

                if !self.check(&closing_token) {
                    // Again check for >> before expecting comma
                    if using_angle_brackets && self.check(&TokenKind::ShiftRight) {
                        break;
                    }
                    if using_angle_brackets && self.check(&TokenKind::RBracket) {
                        return Err(ParseError::unexpected_token(
                            format!("{:?}", TokenKind::Gt),
                            format!("{:?}", self.current.kind),
                            self.current.span,
                        ));
                    }
                    if using_square_brackets && self.check(&TokenKind::Gt) {
                        return Err(ParseError::unexpected_token(
                            format!("{:?}", TokenKind::RBracket),
                            format!("{:?}", self.current.kind),
                            self.current.span,
                        ));
                    }
                    self.expect(&TokenKind::Comma)?;
                    if using_angle_brackets {
                        angle_indents += self.skip_newlines_and_indents_for_method_chain();
                    }
                }
            }

            // Expect closing token, with special handling for >> when using angle brackets
            if using_angle_brackets && self.check(&TokenKind::ShiftRight) {
                // Split >> into two > tokens
                // Replace current >> with > and push second > to pending
                let shift_span = self.current.span;

                use crate::token::{Span, Token};

                // Create first > token (replaces current >>)
                let first_gt = Token::new(
                    TokenKind::Gt,
                    Span::new(
                        shift_span.start,
                        shift_span.start + 1,
                        shift_span.line,
                        shift_span.column,
                    ),
                    ">".to_string(),
                );

                // Create second > token (goes to pending)
                let second_gt = Token::new(
                    TokenKind::Gt,
                    Span::new(
                        shift_span.start + 1,
                        shift_span.end,
                        shift_span.line,
                        shift_span.column + 1,
                    ),
                    ">".to_string(),
                );

                // Replace current token with first >
                self.current = first_gt;
                // Push second > to pending
                self.pending_tokens.push_front(second_gt);

                // Now advance past the first >
                self.advance();
            } else {
                self.expect(&closing_token)?;
            }

            // Repay the indents drained for a wrapped angle-bracket list so the
            // enclosing block's indentation state is exactly as it was.
            if angle_indents > 0 {
                self.consume_dedents_for_method_chain(angle_indents);
            }

            // Special handling for Constructor[T] or Constructor[T, (args)]
            if name == "Constructor" {
                if args.is_empty() {
                    return Err(ParseError::unexpected_token(
                        "type parameter for Constructor",
                        format!("{:?}", self.current.kind),
                        self.current.span,
                    ));
                }
                let target = Box::new(args.remove(0));
                // If there's a second arg, it should be a tuple of argument types
                let ctor_args = if args.is_empty() {
                    None
                } else if args.len() == 1 {
                    match args.remove(0) {
                        Type::Tuple(types) => Some(types),
                        single_type => Some(vec![single_type]),
                    }
                } else {
                    Some(args)
                };
                return Ok(Type::Constructor {
                    target,
                    args: ctor_args,
                });
            }

            let generic_type = Type::Generic { name, args };
            // Check for optional generic: Type<T>?
            if had_question_suffix || self.check(&TokenKind::Question) {
                if !had_question_suffix {
                    self.advance();
                }
                return Ok(Type::Optional(Box::new(generic_type)));
            }
            return Ok(generic_type);
        }

        // Check for optional (either from a separate ? token, or absorbed by expect_identifier)
        if had_question_suffix || self.check(&TokenKind::Question) {
            if !had_question_suffix {
                self.advance();
            }
            return Ok(Type::Optional(Box::new(Type::Simple(name))));
        }

        // Check for unit type with repr: `_cm:u12` or `_cm where ...`
        // Only for unit types (identifiers starting with underscore)
        if name.starts_with('_') {
            // Check for compact repr syntax: `_cm:u12`
            // The lexer produces Symbol("u12") for `:u12` so we need to check for Symbol
            if let TokenKind::Symbol(repr_str) = &self.current.kind {
                let repr_str = repr_str.clone();
                if let Some(repr) = ReprType::parse_str(&repr_str) {
                    self.advance(); // consume the symbol

                    // Check for where clause
                    let constraints = if self.check(&TokenKind::Where) {
                        self.parse_unit_where_clause()?
                    } else {
                        UnitReprConstraints::default()
                    };

                    return Ok(Type::UnitWithRepr {
                        name,
                        repr: Some(repr),
                        constraints,
                    });
                }
            }

            // Check for where clause without repr: `_cm where range: 0..100`
            if self.check(&TokenKind::Where) {
                let constraints = self.parse_unit_where_clause()?;
                return Ok(Type::UnitWithRepr {
                    name,
                    repr: None,
                    constraints,
                });
            }
        }

        Ok(Type::Simple(name))
    }

    /// Parse a repr type in type context (returns ReprType)
    fn parse_repr_type_optional(&mut self) -> Result<ReprType, ParseError> {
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

    /// Parse where clause for unit types: `where range: 0..100, checked`
    fn parse_unit_where_clause(&mut self) -> Result<UnitReprConstraints, ParseError> {
        self.expect(&TokenKind::Where)?;

        let mut constraints = UnitReprConstraints::default();

        // Parse first constraint
        self.parse_unit_constraint(&mut constraints)?;

        // Parse additional constraints separated by commas
        while self.check(&TokenKind::Comma) {
            self.advance();
            self.parse_unit_constraint(&mut constraints)?;
        }

        Ok(constraints)
    }

    /// Parse a single unit constraint: range, checked, saturate, wrap, default
    fn parse_unit_constraint(&mut self, constraints: &mut UnitReprConstraints) -> Result<(), ParseError> {
        match &self.current.kind {
            TokenKind::Identifier { name: s, .. } => {
                let s = s.clone();
                match s.as_str() {
                    "range" => {
                        self.advance();
                        self.expect(&TokenKind::Colon)?;
                        let (start, end) = self.parse_range_constraint()?;
                        constraints.range = Some((start, end));
                    }
                    "checked" => {
                        self.advance();
                        constraints.overflow = OverflowBehavior::Checked;
                    }
                    "saturate" => {
                        self.advance();
                        constraints.overflow = OverflowBehavior::Saturate;
                    }
                    "wrap" => {
                        self.advance();
                        constraints.overflow = OverflowBehavior::Wrap;
                    }
                    "default" => {
                        self.advance();
                        self.expect(&TokenKind::Colon)?;
                        let expr = self.parse_expression()?;
                        constraints.default_value = Some(Box::new(expr));
                    }
                    _ => {
                        return Err(ParseError::syntax_error_with_span(
                            format!(
                                "Unknown unit constraint '{}'. Expected: range, checked, saturate, wrap, default",
                                s
                            ),
                            self.current.span,
                        ));
                    }
                }
            }
            _ => {
                return Err(ParseError::syntax_error_with_span(
                    format!(
                        "Expected unit constraint (range, checked, saturate, wrap, default), got {:?}",
                        self.current.kind
                    ),
                    self.current.span,
                ));
            }
        }
        Ok(())
    }

    /// Parse range constraint: 0..100 or -500..500
    fn parse_range_constraint(&mut self) -> Result<(i64, i64), ParseError> {
        // Parse start value (can be negative)
        let start = self.parse_integer_literal()?;

        // Expect ..
        self.expect(&TokenKind::DoubleDot)?;

        // Parse end value (can be negative)
        let end = self.parse_integer_literal()?;

        Ok((start, end))
    }

    fn skip_type_tuple_whitespace(&mut self) {
        while matches!(
            self.current.kind,
            TokenKind::Newline | TokenKind::Indent | TokenKind::Dedent
        ) {
            self.advance();
        }
    }

    fn parse_tuple_type(&mut self) -> Result<Type, ParseError> {
        self.expect(&TokenKind::LParen)?;
        self.skip_type_tuple_whitespace();

        if self.check(&TokenKind::RParen) {
            self.advance();
            return Ok(Type::Tuple(vec![]));
        }

        let first_is_label =
            matches!(&self.current.kind, TokenKind::Identifier { .. }) && self.peek_next().kind == TokenKind::Colon;
        if first_is_label {
            let mut fields = Vec::new();
            let mut labels = std::collections::HashSet::new();
            loop {
                self.skip_type_tuple_whitespace();
                if self.check(&TokenKind::RParen) {
                    break;
                }
                let label = self.expect_identifier()?;
                if !labels.insert(label.clone()) {
                    return Err(ParseError::syntax_error_with_span(
                        format!("duplicate tuple field label `{}`", label),
                        self.previous.span,
                    ));
                }
                self.expect(&TokenKind::Colon)?;
                let ty = self.parse_type()?;
                fields.push(TupleTypeField { label, ty });
                self.skip_type_tuple_whitespace();
                if self.check(&TokenKind::RParen) {
                    break;
                }
                self.expect(&TokenKind::Comma)?;
            }
            self.expect(&TokenKind::RParen)?;
            return Ok(Type::LabeledTuple(fields));
        }

        let mut types = Vec::new();
        loop {
            self.skip_type_tuple_whitespace();
            if self.check(&TokenKind::RParen) {
                break;
            }
            if matches!(&self.current.kind, TokenKind::Identifier { .. }) && self.peek_next().kind == TokenKind::Colon {
                return Err(ParseError::syntax_error_with_span(
                    "tuple type fields must be either all labeled or all unlabeled",
                    self.current.span,
                ));
            }
            types.push(self.parse_type()?);
            self.skip_type_tuple_whitespace();
            if self.check(&TokenKind::RParen) {
                break;
            }
            self.expect(&TokenKind::Comma)?;
        }
        self.expect(&TokenKind::RParen)?;
        Ok(Type::Tuple(types))
    }

    /// Parse an integer literal (possibly negative)
    fn parse_integer_literal(&mut self) -> Result<i64, ParseError> {
        let negative = if self.check(&TokenKind::Minus) {
            self.advance();
            true
        } else {
            false
        };

        match &self.current.kind {
            TokenKind::Integer(n) => {
                let val = *n;
                self.advance();
                Ok(if negative { -val } else { val })
            }
            _ => Err(ParseError::syntax_error_with_span(
                format!("Expected integer, got {:?}", self.current.kind),
                self.current.span,
            )),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn cast_stops_before_spaced_less_than_expression() {
        let expression = Parser::new("x as i64 < (a + 1) * b")
            .parse_expression()
            .expect("expression should parse");

        let Expr::Binary {
            op: BinOp::Lt, left, ..
        } = expression
        else {
            panic!("expected less-than expression");
        };
        let Expr::Cast { expr, target_type } = *left else {
            panic!("expected cast on the left side");
        };
        assert_eq!(*expr, Expr::Identifier("x".to_string()));
        assert_eq!(target_type, Type::Simple("i64".to_string()));
    }

    #[test]
    fn cast_keeps_adjacent_angle_generic_type() {
        let expression = Parser::new("value as Box<i64>")
            .parse_expression()
            .expect("generic cast should parse");

        let Expr::Cast { target_type, .. } = expression else {
            panic!("expected cast expression");
        };
        assert_eq!(
            target_type,
            Type::Generic {
                name: "Box".to_string(),
                args: vec![Type::Simple("i64".to_string())],
            }
        );
    }

    #[test]
    fn declaration_keeps_spaced_angle_generic_type() {
        let module = Parser::new("fn keep(value: Box < i64>):\n    pass\n")
            .parse()
            .expect("spaced generic declaration should parse");

        let Node::Function(function) = &module.items[0] else {
            panic!("expected function declaration");
        };
        assert_eq!(
            function.params[0].ty,
            Some(Type::Generic {
                name: "Box".to_string(),
                args: vec![Type::Simple("i64".to_string())],
            })
        );
    }
}
