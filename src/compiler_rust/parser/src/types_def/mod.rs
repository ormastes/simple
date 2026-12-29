//! Type definition parsing module
//!
//! This module contains parsing logic for type definitions:
//! - struct
//! - class
//! - enum
//! - trait
//! - impl
//! - actor

mod bitfield;
mod enum_parsing;
mod trait_impl_parsing;

use std::collections::HashMap;

use crate::ast::*;
use crate::error::ParseError;
use crate::token::{Span, TokenKind};

use super::Parser;

/// Result type for parsing fields and methods in a type body
type FieldsAndMethods = (Vec<Field>, Vec<FunctionDef>, Option<InvariantBlock>, Option<DocComment>);

/// Result type for parsing a full class body with macros and mixins
type ClassBodyResult = (
    Vec<Field>,
    Vec<FunctionDef>,
    Option<InvariantBlock>,
    Vec<MacroInvocation>,
    Vec<MixinRef>,
    Option<DocComment>,
);

impl<'a> Parser<'a> {
    // === Struct ===

    pub(crate) fn parse_struct(&mut self) -> Result<Node, ParseError> {
        self.parse_struct_with_attrs(vec![])
    }

    pub(crate) fn parse_struct_with_attrs(&mut self, mut attributes: Vec<Attribute>) -> Result<Node, ParseError> {
        let start_span = self.current.span;
        self.expect(&TokenKind::Struct)?;
        let name = self.expect_identifier()?;
        let generic_params = self.parse_generic_params_as_strings()?;

        if self.check(&TokenKind::At)
            && matches!(&self.peek_next().kind, TokenKind::Identifier { name, .. } if name == "packed")
        {
            return Err(ParseError::contextual_error_with_help(
                "packed struct declaration",
                "post-name @packed struct syntax is not supported",
                self.current.span,
                Some("place @packed before the struct keyword: `@packed\\nstruct Name:`".to_string()),
                "only prefix @packed is supported (FR-DRIVER-0003); post-name form is not valid",
            ));
        }

        // Check for trait implementation syntax: struct Name(Trait):
        // This means the struct implements the given trait
        let implements_trait = if self.check(&TokenKind::LParen) {
            self.advance();
            let trait_name = self.expect_identifier()?;
            self.expect(&TokenKind::RParen)?;
            Some(trait_name)
        } else {
            None
        };

        // Structs and classes share the same explicit mixin syntax:
        // `struct Name with Mixin1, Mixin2<T>:`. Structs with mixins are
        // represented by ClassDef with `is_value_type` set so the existing
        // mixin expansion pipeline is reused without losing struct semantics.
        let explicit_mixins = self.parse_explicit_mixins()?;

        let where_clause = self.parse_where_clause()?;

        // Check for empty struct (no body)
        // Empty structs are declared as just "struct Name" without a colon and body
        let previous_collection_owner = self.collection_owner_push(&name);
        let (fields, methods, invariant, doc_comment) = if self.check(&TokenKind::Newline) || self.is_at_end() {
            // Empty struct - no fields, methods, invariant, or doc comment
            (Vec::new(), Vec::new(), None, None)
        } else {
            // Parse fields, optional inline methods, optional invariant, and doc comment
            self.parse_indented_fields_and_methods()?
        };
        self.collection_owner = previous_collection_owner;

        if !explicit_mixins.is_empty() {
            return Ok(Node::Class(ClassDef {
                span: self.make_span(start_span),
                name,
                generic_params: generic_params.clone(),
                where_clause,
                fields,
                methods,
                parent: implements_trait,
                visibility: Visibility::Private,
                effects: Vec::new(),
                attributes,
                doc_comment,
                is_generic_template: !generic_params.is_empty(),
                specialization_of: None,
                type_bindings: HashMap::new(),
                invariant,
                macro_invocations: Vec::new(),
                mixins: explicit_mixins,
                is_value_type: true,
            }));
        }

        if let Some(trait_name) = &implements_trait {
            attributes.push(Attribute {
                span: self.make_span(start_span),
                name: "implements".to_string(),
                value: None,
                args: Some(vec![Expr::Identifier(trait_name.clone())]),
                named_args: None,
            });
        }

        let struct_def = StructDef {
            span: self.make_span(start_span),
            name: name.clone(),
            generic_params: generic_params.clone(),
            where_clause,
            fields,
            methods: methods.clone(),
            visibility: Visibility::Private,
            attributes,
            doc_comment,
            invariant,
            is_generic_template: !generic_params.is_empty(),
            specialization_of: None,
            type_bindings: HashMap::new(),
        };

        // If struct implements a trait, generate both struct and impl nodes
        // For now, just store the trait in the struct for later processing
        // The compiler can generate the impl from methods marked with the trait
        if let Some(_trait_name) = implements_trait {
            // For now, treat methods in the struct body as trait implementations
            // This is simplified - a full implementation would generate an impl block
            Ok(Node::Struct(struct_def))
        } else {
            Ok(Node::Struct(struct_def))
        }
    }

    fn parse_explicit_mixins(&mut self) -> Result<Vec<MixinRef>, ParseError> {
        let mut explicit_mixins = Vec::new();
        if self.check(&TokenKind::With) {
            self.advance();
            loop {
                let span = self.current.span;
                let mixin_name = self.expect_identifier()?;
                let type_args = if self.check(&TokenKind::Lt) {
                    self.parse_generic_args()?
                } else {
                    Vec::new()
                };

                explicit_mixins.push(MixinRef {
                    span,
                    name: mixin_name,
                    type_args,
                    overrides: Vec::new(),
                });

                if !self.check(&TokenKind::Comma) {
                    break;
                }
                self.advance();
            }
        }
        Ok(explicit_mixins)
    }

    // === Class ===

    pub(crate) fn parse_class(&mut self) -> Result<Node, ParseError> {
        self.parse_class_with_attrs(vec![])
    }

    pub(crate) fn parse_class_with_attrs(&mut self, attributes: Vec<Attribute>) -> Result<Node, ParseError> {
        let start_span = self.current.span;
        self.expect(&TokenKind::Class)?;
        let name = self.expect_identifier()?;
        let generic_params = self.parse_generic_params_as_strings()?;

        // Support both syntaxes for class inheritance:
        // - class Child(Parent):      (legacy syntax)
        // - class Child extends Parent:  (extends keyword syntax)
        let parent = if self.check(&TokenKind::LParen) {
            self.advance();
            let p = self.expect_identifier()?;
            self.expect(&TokenKind::RParen)?;
            Some(p)
        } else if self.check(&TokenKind::Extends) {
            self.advance();
            Some(self.expect_identifier()?)
        } else {
            None
        };

        // Parse mixin application: class Name with Mixin1, Mixin2<T>:
        let explicit_mixins = self.parse_explicit_mixins()?;

        let where_clause = self.parse_where_clause()?;

        // Check for empty class (no body)
        let previous_collection_owner = self.collection_owner_push(&name);
        let outer_trait_aliases = std::mem::take(&mut self.class_trait_aliases);
        let (fields, methods, invariant, macro_invocations, mut mixins, doc_comment) =
            if self.check(&TokenKind::Newline) || self.is_at_end() {
                // Empty class - no fields, methods, invariant, etc.
                (Vec::new(), Vec::new(), None, Vec::new(), Vec::new(), None)
            } else {
                self.parse_class_body()?
            };
        for (trait_name, field_name) in std::mem::replace(&mut self.class_trait_aliases, outer_trait_aliases) {
            self.trait_alias_forwards.push((name.clone(), trait_name, field_name));
        }
        self.collection_owner = previous_collection_owner;

        // Prepend explicit mixins from `with` clause
        mixins.splice(0..0, explicit_mixins);

        Ok(Node::Class(ClassDef {
            span: self.make_span(start_span),
            name,
            generic_params: generic_params.clone(),
            where_clause,
            fields,
            methods,
            parent,
            visibility: Visibility::Private,
            effects: Vec::new(), // Effects are added via decorators during parsing
            attributes,
            doc_comment,
            invariant,
            macro_invocations,
            mixins,
            is_generic_template: !generic_params.is_empty(),
            specialization_of: None,
            type_bindings: HashMap::new(),
            is_value_type: false,
        }))
    }

    // === Mixin ===

    pub(crate) fn parse_mixin(&mut self) -> Result<Node, ParseError> {
        let start_span = self.current.span;
        self.expect(&TokenKind::Mixin)?;
        let name = self.expect_identifier()?;
        let generic_params = self.parse_generic_params_as_strings()?;

        // Parse optional requires clause: requires Trait1, Trait2
        let (required_traits, required_mixins) = if self.check(&TokenKind::Requires) {
            self.advance();
            self.parse_mixin_requirements()?
        } else {
            (Vec::new(), Vec::new())
        };

        let _where_clause = self.parse_where_clause()?;
        let (fields, methods, _invariant, _macro_invocations, inner_mixins, doc_comment) = self.parse_class_body()?;
        if let Some((trait_name, field_name)) = self.class_trait_aliases.drain(..).next() {
            return Err(ParseError::SyntaxError {
                message: format!(
                    "alias {trait_name} = {field_name}: trait-alias forwarding is not supported in a mixin body"
                ),
                line: start_span.line,
                column: start_span.column,
                span: Some(start_span),
                context: None,
            });
        }

        // Merge `use` declarations from mixin body into required_mixins
        let mut all_required_mixins = required_mixins;
        for mref in &inner_mixins {
            if !all_required_mixins.contains(&mref.name) {
                all_required_mixins.push(mref.name.clone());
            }
        }

        // Parse required methods (methods without bodies)
        let required_methods = methods
            .iter()
            .filter(|m| m.is_abstract)
            .map(|m| RequiredMethodSig {
                span: m.span,
                name: m.name.clone(),
                params: m.params.clone(),
                return_type: m.return_type.clone(),
            })
            .collect();

        let methods: Vec<_> = methods.into_iter().filter(|m| !m.is_abstract).collect();

        Ok(Node::Mixin(MixinDef {
            span: self.make_span(start_span),
            name,
            generic_params,
            required_traits,
            required_mixins: all_required_mixins,
            fields,
            methods,
            required_methods,
            visibility: Visibility::Private,
            doc_comment,
        }))
    }

    fn parse_mixin_requirements(&mut self) -> Result<(Vec<String>, Vec<String>), ParseError> {
        let mut required_traits = Vec::new();
        let mut required_mixins = Vec::new();

        loop {
            let req = self.expect_identifier()?;
            // Simple heuristic: if it starts with uppercase, it's a trait; otherwise, mixin
            // This is a simplification; real implementation might need type resolution
            if req.chars().next().unwrap().is_uppercase() {
                required_traits.push(req);
            } else {
                required_mixins.push(req);
            }

            if !self.check(&TokenKind::Comma) {
                break;
            }
            self.advance();
        }

        Ok((required_traits, required_mixins))
    }

    fn parse_generic_args(&mut self) -> Result<Vec<Type>, ParseError> {
        self.expect(&TokenKind::Lt)?;
        let mut args = Vec::new();
        loop {
            args.push(self.parse_type()?);
            if !self.check(&TokenKind::Comma) {
                break;
            }
            self.advance();
        }
        self.expect(&TokenKind::Gt)?;
        Ok(args)
    }

    // === Actor ===

    pub(crate) fn parse_actor(&mut self) -> Result<Node, ParseError> {
        let start_span = self.current.span;
        self.expect(&TokenKind::Actor)?;
        let name = self.expect_identifier()?;

        let (fields, methods, _invariant, _doc_comment) = self.parse_indented_fields_and_methods()?;

        Ok(Node::Actor(ActorDef {
            span: self.make_span(start_span),
            name,
            fields,
            methods,
            visibility: Visibility::Private,
        }))
    }

    // === Field (shared by struct, class, actor) ===

    pub(crate) fn parse_field(&mut self) -> Result<Field, ParseError> {
        let start_span = self.current.span;
        let mut collection_algorithm = None;
        while self.check(&TokenKind::At) {
            let attribute = self.parse_at_as_attribute()?;
            if matches!(
                attribute.name.as_str(),
                "attr_storage" | "allow" | "warn" | "deny"
            ) {
                // Node-attribute storage and lint suppression tags: accepted and ignored by the seed.
                self.skip_newlines();
                continue;
            }
            if attribute.name != "collection_algorithm" {
                return Err(ParseError::contextual_error(
                    "field attribute",
                    "unsupported attribute before field",
                    attribute.span,
                ));
            }
            collection_algorithm = self.collection_algorithm_attribute(&[attribute])?;
            self.skip_newlines();
        }
        let visibility = self.parse_optional_visibility()?;
        // The site hash covers the declaration after its visibility, matching
        // the pure-Simple parser's field span.
        let declaration_start = self.current.span.start;

        // Optional `var`/`val` mutability keyword prefix: class-field syntax
        // (`var name: Type` / `val name: Type`, optionally after `pub`).
        //
        // ROOT FIX (StructInit header-slot defect, seed-only Cranelift JIT):
        // this prefix keyword was never consumed here, and
        // `expect_identifier()` (a few lines below) treats `var`/`val` as a
        // valid bare identifier -- needed for other legitimate contexts like
        // `var.field` -- so without consuming it here the whole keyword got
        // silently parsed as a complete extra field named "var"/"val"
        // (untyped, defaulting to `any`) immediately BEFORE the real field.
        // Every `var`/`val`-prefixed class field thus registered TWO declared
        // fields instead of one in the type registry, and the seed's MIR
        // StructInit lowering (deriving field_offsets/field_types 1:1 from
        // that declared list) emitted an extra unfilled 8-byte struct slot --
        // see bug native_class_array_field_mutation_segfault_2026-07-17.md
        // ("field_offsets: [0, 8], field_types: [TypeId(14)/ANY, TypeId(17)]"
        // for what should have been a single-field class).
        let var_val_mutability = if self.check(&TokenKind::Var) {
            self.advance();
            Some(Mutability::Mutable)
        } else if self.check(&TokenKind::Val) {
            self.advance();
            Some(Mutability::Immutable)
        } else {
            None
        };

        let mutability = if self.check(&TokenKind::Mut) {
            self.advance();
            Mutability::Mutable
        } else {
            var_val_mutability.unwrap_or(Mutability::Immutable)
        };

        let name = self.expect_identifier()?;
        // Type annotation is optional — bare fields (no `: Type`) default to `any`
        let ty = if self.check(&TokenKind::Colon) {
            self.advance();
            self.parse_type()?
        } else {
            crate::ast::Type::Simple("any".to_string())
        };

        // Parse optional bit-width annotation: `field: Type:N` or
        // `field: Type @bits(N)`.
        let bit_width = if self.check(&TokenKind::Colon) {
            self.advance();
            match &self.current.kind {
                TokenKind::Integer(n) => {
                    let bits = *n as u8;
                    self.advance();
                    Some(bits)
                }
                _ => {
                    return Err(ParseError::unexpected_token(
                        "integer bit width after `:`",
                        format!("{:?}", self.current.kind),
                        self.current.span,
                    ));
                }
            }
        } else if self.check(&TokenKind::At) {
            self.advance();
            let attribute = self.expect_identifier()?;
            if attribute != "bits" {
                return Err(ParseError::unexpected_token(
                    "`bits` after `@`",
                    attribute,
                    self.previous.span,
                ));
            }
            self.expect(&TokenKind::LParen)?;
            let bits = match &self.current.kind {
                TokenKind::Integer(n) => *n as u8,
                _ => {
                    return Err(ParseError::unexpected_token(
                        "integer bit width in `@bits(N)`",
                        format!("{:?}", self.current.kind),
                        self.current.span,
                    ));
                }
            };
            self.advance();
            self.expect(&TokenKind::RParen)?;
            Some(bits)
        } else {
            None
        };

        // Bit-width fields may not have default values (ambiguous parse, not useful)
        let mut default = if bit_width.is_none() && self.check(&TokenKind::Assign) {
            self.advance();
            Some(self.parse_expression()?)
        } else if bit_width.is_some() && self.check(&TokenKind::Assign) {
            return Err(ParseError::contextual_error_with_help(
                "bitfield default value",
                "default values are not supported on bitfield fields",
                self.current.span,
                Some("remove the `= expr` part; initialize bitfield structs at call sites instead".to_string()),
                "bit-width annotated fields (`field: Type:N`) do not support `= default` syntax",
            ));
        } else {
            None
        };

        if let Some((algorithm, label)) = collection_algorithm {
            let value = default.take().ok_or_else(|| {
                ParseError::contextual_error(
                    "collection algorithm",
                    "@collection_algorithm requires an initialized field",
                    start_span,
                )
            })?;
            let declaration = Span::new(
                declaration_start, self.previous.span.end,
                start_span.line, start_span.column,
            );
            let site_id = match &label {
                Some(label) => self.collection_label_site_id(label, start_span)?,
                None => self.collection_site_id(&name, declaration, true),
            };
            default = Some(self.collection_attributed_value(
                value, &algorithm, &site_id, start_span, Some(&ty)
            )?);
        }

        if self.check(&TokenKind::Newline) {
            self.advance();
        }

        Ok(Field {
            span: self.make_span(start_span),
            name,
            ty,
            default,
            mutability,
            visibility,
            bit_width,
        })
    }

    // === Helper methods to reduce duplication ===

    /// Create a span from start_span to the current position
    fn make_span(&self, start_span: Span) -> Span {
        Span::new(
            start_span.start,
            self.previous.span.end,
            start_span.line,
            start_span.column,
        )
    }

    /// Skip newlines until we hit a non-newline token
    pub(crate) fn skip_newlines(&mut self) {
        while self.check(&TokenKind::Newline) {
            self.advance();
        }
    }

    /// Consume dedent if present
    fn consume_dedent(&mut self) {
        if self.check(&TokenKind::Dedent) {
            self.advance();
        }
    }

    /// Parse a colon-newline-indent sequence
    fn expect_block_start(&mut self) -> Result<(), ParseError> {
        self.expect(&TokenKind::Colon)?;
        self.expect(&TokenKind::Newline)?;
        self.expect(&TokenKind::Indent)?;
        Ok(())
    }

    /// Parse indented items with a custom parser function
    fn parse_indented_items<T, F>(&mut self, mut parse_item: F) -> Result<Vec<T>, ParseError>
    where
        F: FnMut(&mut Self) -> Result<T, ParseError>,
    {
        let mut items = Vec::new();
        let mut iterations = 0usize;
        while !self.check(&TokenKind::Dedent) && !self.is_at_end() {
            self.check_loop_limit(iterations, "parse_indented_items")?;
            iterations += 1;

            self.skip_newlines();
            if self.check(&TokenKind::Dedent) {
                break;
            }
            items.push(parse_item(self)?);
        }
        self.consume_dedent();
        Ok(items)
    }

    /// Parse fields and methods in an indented block (class, actor, struct)
    /// True when the `val`/`var` token under the cursor starts a FIELD
    /// declaration (`val name: Type`) rather than a desugared type-variable
    /// BINDING (`val _tv_0 = [[text], [text]]`).
    ///
    /// `parse_field` has supported the `val`/`var` field prefix since the
    /// StructInit header-slot fix, and `parse_class_body` routes such lines to
    /// it — but `parse_indented_fields_and_methods` (used by `struct` and
    /// `actor`) intercepted every `val`/`var` line first and skipped it to the
    /// end of the line, so `actor Counter: / val count: i64` reached HIR with
    /// ZERO fields and `Counter { count: 0 }` failed with
    /// `CannotInferFieldType { struct_name: "Counter", available_fields: [] }`.
    /// The distinguishing token is the `:` right after the name.
    fn val_var_prefix_is_a_field(&mut self) -> bool {
        matches!(self.peek_nth(1).kind, TokenKind::Identifier { .. }) && self.peek_nth(2).kind == TokenKind::Colon
    }

    fn parse_indented_fields_and_methods(&mut self) -> Result<FieldsAndMethods, ParseError> {
        self.debug_enter("parse_indented_fields_and_methods");
        self.expect_block_start()?;
        let mut fields = Vec::new();
        let mut methods = Vec::new();
        let mut method_aliases = Vec::new();
        let mut invariant = None;
        let mut doc_comment = None;

        // Capture docstring if present (first item after indent)
        // Accept both plain strings and FStrings (double-quoted strings become FStrings)
        self.skip_newlines();
        match &self.current.kind {
            TokenKind::String(content) => {
                doc_comment = Some(DocComment {
                    content: content.clone(),
                });
                self.advance();
                self.skip_newlines();
            }
            TokenKind::FString(parts) => {
                // Extract text from FStringToken parts for doc comment
                use crate::token::FStringToken;
                let content: String = parts
                    .iter()
                    .filter_map(|p| match p {
                        FStringToken::Literal(s) => Some(s.clone()),
                        FStringToken::Expr(_) | FStringToken::ExprWithFormat(_, _) => None, // Skip interpolated expressions
                    })
                    .collect();
                doc_comment = Some(DocComment { content });
                self.advance();
                self.skip_newlines();
            }
            _ => {}
        }

        let mut iterations = 0usize;
        while !self.check(&TokenKind::Dedent) && !self.is_at_end() {
            self.check_loop_limit(iterations, "parse_indented_fields_and_methods")?;
            iterations += 1;

            self.skip_newlines();
            if self.check(&TokenKind::Dedent) {
                break;
            }

            if self.check(&TokenKind::Invariant) {
                // Parse invariant block (only one allowed)
                if invariant.is_some() {
                    return Err(ParseError::syntax_error_with_span(
                        "Multiple invariant blocks not allowed",
                        self.current.span,
                    ));
                }
                invariant = self.parse_invariant_block()?;
            } else if self.check(&TokenKind::Var) && self.peek_is(&TokenKind::Fn) {
                // Deprecated `var fn` syntax - emit warning and parse as mutable method
                use crate::error_recovery::{ErrorHint, ErrorHintLevel};
                let warning = ErrorHint {
                    level: ErrorHintLevel::Warning,
                    message: "Deprecated: `var fn` syntax".to_string(),
                    span: self.current.span,
                    suggestion: Some("Replace `var fn method()` with `me method()`".to_string()),
                    help: None,
                };
                self.error_hints.push(warning);
                self.advance(); // consume 'var'
                                // Now parse as mutable method (fn will be parsed next)
                let item = self.parse_item()?;
                if let Node::Function(mut f) = item {
                    f.is_me_method = true;
                    // Auto-inject 'self' parameter for instance methods if not present
                    if f.params.is_empty() || f.params[0].name != "self" {
                        let self_param = Parameter {
                            span: f.span,
                            name: "self".to_string(),
                            ty: None,
                            default: None,
                            mutability: Mutability::Immutable,
                            inject: false,
                            variadic: false,
                            call_site_label: None,
                        };
                        f.params.insert(0, self_param);
                    }
                    methods.push(f);
                }
            } else if self.check(&TokenKind::Fn)
                || self.check(&TokenKind::Me)  // Mutable method keyword
                || self.check(&TokenKind::Async)
                || (self.check(&TokenKind::At) && !self.is_at_field_annotation())
                || self.check(&TokenKind::Hash)
                || self.check(&TokenKind::Static)
                || self.peek_visibility_target_is(&[TokenKind::Fn, TokenKind::Async, TokenKind::Me])
            {
                // Method (optionally async/decorated/attributed/pub/static).
                let start_span = self.current.span;

                // Parse decorators first (@inject, @effect, etc.)
                let mut decorators = Vec::new();
                while self.check(&TokenKind::At) {
                    let decorator = self.parse_decorator()?;
                    decorators.push(decorator);
                    // Skip newlines after decorator
                    while self.check(&TokenKind::Newline) {
                        self.advance();
                    }
                }

                // Handle optional `pub` keyword after decorators
                let method_visibility = self.parse_optional_visibility()?;

                // Handle optional `static` keyword for static methods
                let is_static = if self.check(&TokenKind::Static) {
                    self.advance();
                    true
                } else {
                    false
                };

                // Handle static var/val as field declarations in struct body
                if is_static && (self.check(&TokenKind::Var) || self.check(&TokenKind::Val)) {
                    self.advance(); // consume var/val
                                    // Skip the entire static field declaration until newline
                    while !self.check(&TokenKind::Newline) && !self.check(&TokenKind::Dedent) && !self.is_at_end() {
                        self.advance();
                    }
                    self.skip_newlines();
                    continue;
                }

                // Parse the function (with decorators already parsed)
                let item = if decorators.is_empty() && method_visibility == Visibility::Private {
                    self.parse_item()?
                } else {
                    // Parse function directly with decorators
                    self.parse_function_with_decorators(decorators)?
                };
                if let Node::Function(mut f) = item {
                    f.visibility = method_visibility;
                    // Set the is_static flag on the function
                    f.is_static = is_static;

                    // Auto-inject 'self' parameter for instance methods (non-static) if not present.
                    // A constructor `fn new(...)` without self/me is static like any other
                    // factory. It used to be skipped here, which left it non-static, so
                    // HIR injected an implicit `self`: the definition took (self, args)
                    // while `Type.new(args)` passed (args) and every argument arrived one
                    // register late (FlatPoolReader.new(blob) -> 0xC0000005 on every
                    // frontend-cache hit in the stage-2 CLI, bootstrap42, 2026-09-25).
                    // Methods whose first param is not `self` or `me` are implicitly static
                    // (factory methods like `fn wrap(v: T) -> Foo<T>` don't need `self`).
                    if !is_static {
                        let has_self_param =
                            !f.params.is_empty() && (f.params[0].name == "self" || f.params[0].name == "me");
                        if has_self_param {
                            // Instance method with explicit self/me — no injection needed
                        } else if f.is_me_method {
                            // `me method()` syntax — inject self for mutable methods
                            let self_param = Parameter {
                                span: f.span,
                                name: "self".to_string(),
                                ty: None,
                                default: None,
                                mutability: Mutability::Immutable,
                                inject: false,
                                variadic: false,
                                call_site_label: None,
                            };
                            f.params.insert(0, self_param);
                        } else {
                            // No self/me param and not a `me` method — treat as static
                            f.is_static = true;
                        }
                    }
                    methods.push(f);
                } else if let Node::FunctionAlias(mut fa) = item {
                    fa.visibility = method_visibility;
                    method_aliases.push(fa);
                } else {
                    return Err(ParseError::syntax_error_with_span(
                        "Expected method definition in class body",
                        start_span,
                    ));
                }
            } else if (self.check(&TokenKind::Val) || self.check(&TokenKind::Var)) && !self.val_var_prefix_is_a_field()
            {
                // Skip val/var bindings inside struct bodies.
                // These are desugared type variables: `val _tv_0 = [[text], [text]]`
                // They define local type aliases used by subsequent fields.
                self.advance(); // consume val/var
                                // Skip everything until the next newline (consume the whole binding)
                while !self.check(&TokenKind::Newline) && !self.check(&TokenKind::Dedent) && !self.is_at_end() {
                    self.advance();
                }
            } else if self.check(&TokenKind::Pass) {
                // pass/pass_dn/pass_do_nothing in struct body: skip as no-op
                self.advance();
                self.skip_newlines();
            } else if matches!(&self.current.kind, TokenKind::Identifier { name, .. } if name == "pass_dn" || name == "pass_do_nothing" || name == "pass_todo")
            {
                // pass_dn / pass_do_nothing / pass_todo as identifiers in struct body: skip
                self.advance();
                self.skip_newlines();
            } else {
                // Field (may be public: pub field_name: Type)
                fields.push(self.parse_field()?);
            }
        }
        self.consume_dedent();
        let owner_name = (!self.collection_owner.is_empty())
            .then(|| self.collection_owner.rsplit('.').next().unwrap_or(self.collection_owner.as_str()));
        trait_impl_parsing::resolve_method_aliases(&mut methods, method_aliases, owner_name)?;
        self.debug_exit("parse_indented_fields_and_methods");
        Ok((fields, methods, invariant, doc_comment))
    }

    /// Parse fields, methods, and macro invocations in a class body
    fn parse_class_body(&mut self) -> Result<ClassBodyResult, ParseError> {
        self.debug_enter("parse_class_body");
        self.expect_block_start()?;
        let mut fields = Vec::new();
        let mut methods = Vec::new();
        let mut method_aliases = Vec::new();
        let mut invariant = None;
        let mut macro_invocations = Vec::new();
        let mut mixins = Vec::new();
        let mut doc_comment = None;

        // Capture docstring if present (first item after indent)
        // Accept both plain strings and FStrings (double-quoted strings become FStrings)
        self.skip_newlines();
        match &self.current.kind {
            TokenKind::String(content) => {
                doc_comment = Some(DocComment {
                    content: content.clone(),
                });
                self.advance();
                self.skip_newlines();
            }
            TokenKind::FString(parts) => {
                // Extract text from FStringToken parts for doc comment
                use crate::token::FStringToken;
                let content: String = parts
                    .iter()
                    .filter_map(|p| match p {
                        FStringToken::Literal(s) => Some(s.clone()),
                        FStringToken::Expr(_) | FStringToken::ExprWithFormat(_, _) => None, // Skip interpolated expressions
                    })
                    .collect();
                doc_comment = Some(DocComment { content });
                self.advance();
                self.skip_newlines();
            }
            _ => {}
        }

        let mut iterations = 0usize;
        while !self.check(&TokenKind::Dedent) && !self.is_at_end() {
            self.check_loop_limit(iterations, "parse_class_body")?;
            iterations += 1;

            self.skip_newlines();
            if self.check(&TokenKind::Dedent) {
                break;
            }

            if self.check(&TokenKind::Invariant) {
                if invariant.is_some() {
                    return Err(ParseError::syntax_error_with_span(
                        "Multiple invariant blocks not allowed",
                        self.current.span,
                    ));
                }
                invariant = self.parse_invariant_block()?;
            } else if self.check(&TokenKind::Use) {
                // Mixin application: use MixinName, MixinName2
                self.advance();
                loop {
                    let start_span = self.current.span;
                    let name = self.expect_identifier()?;
                    let type_args = if self.check(&TokenKind::Lt) {
                        self.parse_generic_args()?
                    } else {
                        Vec::new()
                    };
                    mixins.push(MixinRef {
                        span: self.make_span(start_span),
                        name,
                        type_args,
                        overrides: Vec::new(),
                    });
                    if !self.check(&TokenKind::Comma) {
                        break;
                    }
                    self.advance();
                }
                self.skip_newlines();
            } else if self.check(&TokenKind::Fn)
                || self.check(&TokenKind::Me)  // Mutable method keyword
                || self.check(&TokenKind::Async)
                || (self.check(&TokenKind::At) && !self.is_at_field_annotation())
                || self.check(&TokenKind::Hash)
                || self.check(&TokenKind::Static)
                || self.peek_visibility_target_is(&[TokenKind::Fn, TokenKind::Async, TokenKind::Me, TokenKind::Static])
            {
                let start_span = self.current.span;

                // Parse decorators first (@inject, @effect, etc.)
                let mut decorators = Vec::new();
                while self.check(&TokenKind::At) {
                    let decorator = self.parse_decorator()?;
                    decorators.push(decorator);
                    // Skip newlines after decorator
                    while self.check(&TokenKind::Newline) {
                        self.advance();
                    }
                }

                // Handle optional `pub` keyword after decorators
                let method_visibility = self.parse_optional_visibility()?;

                // Handle optional `static` keyword for static methods
                let is_static = if self.check(&TokenKind::Static) {
                    self.advance();
                    true
                } else {
                    false
                };

                // Handle optional `async` keyword after static (for static async methods)
                let is_async_after_static = if is_static && self.check(&TokenKind::Async) {
                    self.advance();
                    true
                } else {
                    false
                };

                // Handle static var/val as field declarations in class body
                if is_static && (self.check(&TokenKind::Var) || self.check(&TokenKind::Val)) {
                    self.advance(); // consume var/val
                                    // Skip the entire static field declaration until newline
                    while !self.check(&TokenKind::Newline) && !self.check(&TokenKind::Dedent) && !self.is_at_end() {
                        self.advance();
                    }
                    self.skip_newlines();
                    continue;
                }

                // Parse the function (with decorators already parsed)
                // Only use parse_item() for non-static, non-decorated methods
                let mut item = if decorators.is_empty() && method_visibility == Visibility::Private && !is_static {
                    self.parse_item()?
                } else {
                    // Parse function directly with decorators or for static methods
                    self.parse_function_with_decorators(decorators)?
                };
                // Add async effect if method is async (either async fn or static async fn)
                if is_async_after_static {
                    if let Node::Function(ref mut f) = item {
                        f.effects.push(crate::ast::Effect::Async);
                    }
                }
                if let Node::Function(mut f) = item {
                    f.visibility = method_visibility;
                    // Set the is_static flag on the function
                    f.is_static = is_static;

                    // Auto-inject 'self' parameter for instance methods (non-static) if not present.
                    // A constructor `fn new(...)` without self/me is static like any other
                    // factory. It used to be skipped here, which left it non-static, so
                    // HIR injected an implicit `self`: the definition took (self, args)
                    // while `Type.new(args)` passed (args) and every argument arrived one
                    // register late (FlatPoolReader.new(blob) -> 0xC0000005 on every
                    // frontend-cache hit in the stage-2 CLI, bootstrap42, 2026-09-25).
                    if !is_static {
                        let has_self_param =
                            !f.params.is_empty() && (f.params[0].name == "self" || f.params[0].name == "me");
                        if has_self_param {
                            // Instance method with explicit self/me — no injection needed
                        } else if f.is_me_method {
                            // `me method()` syntax — inject self for mutable methods
                            let self_param = Parameter {
                                span: f.span,
                                name: "self".to_string(),
                                ty: None,
                                default: None,
                                mutability: Mutability::Immutable,
                                inject: false,
                                variadic: false,
                                call_site_label: None,
                            };
                            f.params.insert(0, self_param);
                        } else if trait_impl_parsing::is_constructor_name(&f.name) {
                            // Constructor-named factories (`new`/`create`/`default`/
                            // `from_*`) without an explicit receiver stay static — the
                            // pure-Simple frontend rule
                            // (parser_decls_use.spl `method_name_is_implicitly_static`)
                            // and the FlatPoolReader calling-convention fix above.
                            f.is_static = true;
                        } else {
                            // Plain `fn` method: an instance method with an implicit
                            // immutable receiver, exactly like the pure-Simple
                            // frontend (which synthesizes `self` for every
                            // non-constructor class-body method). The bare
                            // receiver-field read (`kind` for `self.kind`) needs
                            // this receiver to exist; without it the read lowers
                            // to an unresolved Global and every compiled lane
                            // fails. See doc/08_tracking/bug/
                            // implicit_self_field_read_unresolved_in_plain_fn_method_2026-09-03.md
                            let self_param = Parameter {
                                span: f.span,
                                name: "self".to_string(),
                                ty: None,
                                default: None,
                                mutability: Mutability::Immutable,
                                inject: false,
                                variadic: false,
                                call_site_label: None,
                            };
                            f.params.insert(0, self_param);
                        }
                    }
                    methods.push(f);
                } else if let Node::FunctionAlias(mut fa) = item {
                    fa.visibility = method_visibility;
                    method_aliases.push(fa);
                } else {
                    return Err(ParseError::syntax_error_with_span(
                        "Expected method definition in class body",
                        start_span,
                    ));
                }
            } else if self.is_macro_invocation_start() {
                // Macro invocation: macro_name!(args)
                macro_invocations.push(self.parse_class_body_macro_invocation()?);
            } else if self.check(&TokenKind::Var) && self.peek_is(&TokenKind::Fn) {
                // Deprecated `var fn` syntax - emit warning and parse as mutable method
                use crate::error_recovery::{ErrorHint, ErrorHintLevel};
                let warning = ErrorHint {
                    level: ErrorHintLevel::Warning,
                    message: "Deprecated: `var fn` syntax".to_string(),
                    span: self.current.span,
                    suggestion: Some("Replace `var fn method()` with `me method()`".to_string()),
                    help: None,
                };
                self.error_hints.push(warning);
                self.advance(); // consume 'var'
                let item = self.parse_item()?;
                if let Node::Function(mut f) = item {
                    f.is_me_method = true;
                    if f.params.is_empty() || f.params[0].name != "self" {
                        let self_param = Parameter {
                            span: f.span,
                            name: "self".to_string(),
                            ty: None,
                            default: None,
                            mutability: Mutability::Immutable,
                            inject: false,
                            variadic: false,
                            call_site_label: None,
                        };
                        f.params.insert(0, self_param);
                    }
                    methods.push(f);
                }
            } else if self.check(&TokenKind::Impl) {
                // `impl TraitName` inside class body: declares trait implementation
                // Parse and record as a mixin reference (trait implementation marker)
                self.advance(); // consume 'impl'
                let start_span = self.previous.span;
                let name = self.expect_identifier()?;
                let type_args = if self.check(&TokenKind::Lt) {
                    self.parse_generic_args()?
                } else {
                    Vec::new()
                };
                mixins.push(MixinRef {
                    span: self.make_span(start_span),
                    name,
                    type_args,
                    overrides: Vec::new(),
                });
                self.skip_newlines();
            } else if self.check(&TokenKind::Pass) {
                // pass/pass_dn/pass_do_nothing in class body: skip as no-op
                self.advance();
                self.skip_newlines();
            } else if matches!(&self.current.kind, TokenKind::Identifier { name, .. } if name == "pass_dn" || name == "pass_do_nothing" || name == "pass_todo")
            {
                // pass_dn / pass_do_nothing / pass_todo as identifiers in class body: skip
                self.advance();
                self.skip_newlines();
            } else if self.check(&TokenKind::Alias)
                && matches!(&self.peek_next().kind, TokenKind::Identifier { name, .. }
                    if name.starts_with(|c: char| c.is_ascii_uppercase()))
                && self.peek_nth(2).kind == TokenKind::Assign
            {
                // `alias TraitName = field`: forward the trait's abstract methods to
                // `self.field` (same contract as src/app/desugar/forwarding.spl Phase 3).
                // Expanded in Parser::parse once the trait definitions are known.
                self.advance();
                let trait_name = self.expect_identifier()?;
                self.expect(&TokenKind::Assign)?;
                let field_name = self.expect_identifier()?;
                self.class_trait_aliases.push((trait_name, field_name));
                self.skip_newlines();
            } else {
                fields.push(self.parse_field()?);
            }
        }
        self.consume_dedent();
        let owner_name = (!self.collection_owner.is_empty())
            .then(|| self.collection_owner.rsplit('.').next().unwrap_or(self.collection_owner.as_str()));
        trait_impl_parsing::resolve_method_aliases(&mut methods, method_aliases, owner_name)?;
        self.debug_exit("parse_class_body");
        Ok((fields, methods, invariant, macro_invocations, mixins, doc_comment))
    }

    /// Check if current position is at a macro invocation (identifier followed by !)
    fn is_macro_invocation_start(&mut self) -> bool {
        if let TokenKind::Identifier { .. } = &self.current.kind {
            self.peek_is(&TokenKind::Bang)
        } else {
            false
        }
    }

    /// Parse a macro invocation in a class body: name!(args)
    fn parse_class_body_macro_invocation(&mut self) -> Result<MacroInvocation, ParseError> {
        let start_span = self.current.span;
        let name = self.expect_identifier()?;
        self.expect(&TokenKind::Bang)?;
        let args = self.parse_macro_args()?;

        // Consume optional newline after macro invocation
        if self.check(&TokenKind::Newline) {
            self.advance();
        }

        Ok(MacroInvocation {
            span: self.make_span(start_span),
            name,
            args,
        })
    }

    /// Parse extend block: `extend TypeName: methods`
    /// Adds methods to an existing type (like Rust's impl blocks without traits).
    pub(crate) fn parse_extend(&mut self) -> Result<Node, ParseError> {
        let start_span = self.current.span;
        self.expect(&TokenKind::Extend)?;

        let target_type = self.expect_identifier()?;
        let generic_params = self.parse_generic_params_as_strings()?;

        self.expect(&TokenKind::Colon)?;

        // Parse body with methods
        self.expect(&TokenKind::Newline)?;
        self.expect(&TokenKind::Indent)?;

        let mut methods = Vec::new();

        while !self.check(&TokenKind::Dedent) && !self.is_at_end() {
            // Skip empty lines
            while self.check(&TokenKind::Newline) {
                self.advance();
            }
            if self.check(&TokenKind::Dedent) || self.is_at_end() {
                break;
            }

            // Parse doc comment
            let doc_comment = self.try_parse_doc_comment();

            // Parse function definition
            if self.check(&TokenKind::Fn) || self.check(&TokenKind::Me) || self.check(&TokenKind::Static) {
                let is_static = if self.check(&TokenKind::Static) {
                    self.advance();
                    true
                } else {
                    false
                };

                let func_node = self.parse_function_with_doc(doc_comment)?;
                if let Node::Function(mut func_def) = func_node {
                    func_def.is_static = is_static;
                    methods.push(func_def);
                }
            } else {
                // Skip anything that isn't a function
                self.advance();
            }

            if self.check(&TokenKind::Newline) {
                self.advance();
            }
        }

        if self.check(&TokenKind::Dedent) {
            self.advance();
        }

        Ok(Node::Extend(ExtendBlock {
            span: Span::new(
                start_span.start,
                self.previous.span.end,
                start_span.line,
                start_span.column,
            ),
            target_type,
            generic_params,
            methods,
        }))
    }
}
